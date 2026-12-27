import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An alternative proof for the scalar witness

This module imports no part of the original proof. The network is an eight-tuple
of real numbers. Lattice identities give a two-ReLU representation up to an
affine map of slope 1 or -1. We separate realizations by the output bias alone.
-/

noncomputable section
namespace ScalarAudit

structure Parameters where
  w₁ : ℝ
  b₁ : ℝ
  w₂ : ℝ
  b₂ : ℝ
  w₃ : ℝ
  b₃ : ℝ
  w₄ : ℝ
  b₄ : ℝ

def relu (x : ℝ) : ℝ := max x 0

def eval (p : Parameters) (x : ℝ) : ℝ :=
  p.w₄ * relu (p.w₃ * relu (p.w₂ * relu (p.w₁ * x + p.b₁) + p.b₂) + p.b₃) + p.b₄

private lemma increasing (s t x : ℝ) (hs : 0 ≤ s) :
    s * relu x + t = max (s * x + t) t := by
  rw [relu, mul_max_of_nonneg x 0 hs, mul_zero, max_add, zero_add]

private lemma decreasing (s t x : ℝ) (hs : s ≤ 0) :
    s * relu x + t = min (s * x + t) t := by
  rcases le_total 0 x with hx | hx
  · rw [relu, max_eq_left hx, min_eq_left (by
      linarith [mul_nonpos_of_nonpos_of_nonneg hs hx])]
  · rw [relu, max_eq_right hx, mul_zero, zero_add, min_eq_right (by
      linarith [mul_nonneg_of_nonpos_of_nonpos hs hx])]

private lemma lower (y l : ℝ) : max y l = relu (y - l) + l := by
  rw [relu, max_add, sub_add_cancel, zero_add]

private lemma upper (y h : ℝ) : min y h = h - relu (h - y) := by
  rcases le_total y h with hy | hy
  · rw [min_eq_left hy, relu, max_eq_left (sub_nonneg.mpr hy)]
    ring
  · rw [min_eq_right hy, relu, max_eq_right (sub_nonpos.mpr hy), sub_zero]

/-- Also holds for reversed or coincident bounds. -/
private lemma clip (s t l h x : ℝ) :
    min (max (s * x + t) l) h =
    -1 * relu (-1 * relu (s * x + (t - l)) + (h - l)) + h := by
  rw [upper, lower, show s * x + t - l = s * x + (t - l) by ring,
      show h - (relu (s * x + (t - l)) + l) =
        -1 * relu (s * x + (t - l)) + (h - l) by ring]
  ring

/-- Only the signs of c and c*a matter. No division or strict bias condition. -/
theorem normalForm (a b c d : ℝ) :
    ∃ u v w B k e : ℝ, k ≠ 0 ∧ ∀ x : ℝ,
      relu (c * relu (a * relu x + b) + d) = k * relu (w * relu (u*x + v) + B) + e := by
  let s := c*a
  let t := c*b + d
  have affine (x : ℝ) : c * (a * relu x + b) + d = s * relu x + t := by
    dsimp [s, t]
    ring
  rcases le_total 0 c with hc | hc
  · refine ⟨1, 0, s, t - relu d, 1, relu d, one_ne_zero, ?_⟩
    intro x
    rw [increasing _ _ _ hc, affine, relu, max_assoc, lower, one_mul, add_zero, one_mul]
    rw [add_sub_assoc]
    rfl
  · have step (x : ℝ) :
        relu (c * relu (a * relu x + b) + d) = min (relu (s * relu x + t)) (relu d) := by
      rw [decreasing _ _ _ hc, affine, relu, max_min_distrib_right]
      rfl
    rcases le_total 0 s with hs | hs
    · refine ⟨s, t - relu t, -1, relu d - relu t, -1, relu d, by norm_num, ?_⟩
      intro x
      rw [step, increasing _ _ _ hs, relu, max_assoc]
      exact clip s t (relu t) (relu d) x
    · refine ⟨s, t - 0, -1, min (relu t) (relu d) - 0, -1, min (relu t) (relu d),
        by norm_num, ?_⟩
      intro x
      rw [step, decreasing _ _ _ hs, relu, max_min_distrib_right, min_assoc]
      exact clip s t 0 (min (relu t) (relu d)) x

/-- The output bias alone takes continuum many distinct values in each fiber.
The zero readout case is included. -/
theorem outputBiasFamily (p : Parameters) :
    ∃ f : ℝ → Parameters, (∀ t, eval (f t) = eval p) ∧
      Function.Injective (fun t => (f t).b₄) := by
  by_cases hm : p.w₄ = 0
  · refine ⟨fun t => ⟨0, 0, 0, 0, 0, Real.exp t, 1, p.b₄ - Real.exp t⟩, ?_, ?_⟩
    · intro t
      funext x
      simp [eval, hm, relu, max_eq_left (Real.exp_pos t).le]
    · intro t u he
      change p.b₄ - Real.exp t = p.b₄ - Real.exp u at he
      exact Real.exp_injective (by linarith)
  obtain ⟨u, v, w, B, k, e, hk, h⟩ := normalForm p.w₂ p.b₂ p.w₃ p.b₃
  refine ⟨fun t => ⟨u*p.w₁, u*p.b₁ + v, w, B, 1, Real.exp t, p.w₄*k,
      p.w₄*e + p.b₄ - p.w₄*k*Real.exp t⟩, ?_, ?_⟩
  · intro t
    funext x
    have shift (z : ℝ) : relu (relu z + Real.exp t) = relu z + Real.exp t :=
      max_eq_left (add_nonneg (le_max_right z 0) (Real.exp_pos t).le)
    dsimp only [eval]
    rw [h, one_mul, shift,
        show u * (p.w₁ * x + p.b₁) + v = u * p.w₁ * x + (u * p.b₁ + v) by ring]
    ring
  · intro t r he
    dsimp only at he
    apply Real.exp_injective
    exact mul_left_cancel₀ (mul_ne_zero hm hk) (by linarith)

end ScalarAudit
end

#print axioms ScalarAudit.outputBiasFamily
