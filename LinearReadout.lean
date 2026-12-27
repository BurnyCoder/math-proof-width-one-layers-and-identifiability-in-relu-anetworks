import WidthOne

/-!
# Checking a different output convention in the literature

Grigsby, Lindsey and Rolnick (ICML 2023), equation (2), use a linear
readout without a bias. For four width-one hidden layers, applying the
original theorem's construction *before* the fourth ReLU leaves the
fourth preactivation exactly fixed. The output weight never changes.
This module is a corollary of WidthOne, separate from the independent proof.
-/

noncomputable section
namespace LinearReadout
open WidthOne

/-- The first four affine layers, with three intervening ReLUs, followed
by one more ReLU and a single free output weight. -/
abbrev Model := Net 1 [1, 1, 1] 1 × ℝ

def eval (p : Model) (x : Vec 1) : ℝ := p.2 * R (realize p.1 x 0)

/-- Include into the affine model only to use its symmetry relation.
Every hidden permutation and positive rescaling preserves output bias zero. -/
def embed (p : Model) : Net 1 [1, 1, 1, 1] 1 :=
  (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, scalar p.2 0)

theorem agrees (p : Model) (x : Vec 1) : realize (embed p) x 0 = eval p x := by
  simp only [embed, realize, Layer.act, Layer.aff, Fintype.sum_unique, scalar, eval, add_zero]
  rfl

/-- Every realization has continuum many distinct orbits even when we
insist on a fixed readout weight and omit the output bias. -/
theorem family (p : Model) :
    ∃ f : ℝ → Model, (∀ t, (f t).2 = p.2 ∧ eval (f t) = eval p) ∧
      Function.Injective (fun t => orbit (embed (f t))) := by
  choose q he hr using
    (fun t : ℝ => prescribe_ratio [] [] p.1 (Real.exp t) (Real.exp_pos t).le)
  refine ⟨fun t => (q t, p.2), ?_, ?_⟩
  · intro t
    refine ⟨rfl, ?_⟩
    funext x
    dsimp only [eval]
    rw [he]
  · intro t u hu
    have h := ratio_eq_of_orbit_eq [] [1] (embed (q t, p.2)) (embed (q u, p.2)) hu
    change ratio [] [] (q t) = ratio [] [] (q u) at h
    rw [hr, hr] at h
    exact Real.exp_injective h

/-- Orbit transitivity in the sense of Definition F.4 fails at every parameter. -/
theorem no_transitive_fiber (p : Model) :
    ¬ (∀ q r : Model, eval q = eval p → eval r = eval p → orbit (embed q) = orbit (embed r)) := by
  intro h
  obtain ⟨f, same, distinct⟩ := family p
  exact zero_ne_one (distinct (h (f 0) (f 1) (same 0).2 (same 1).2))

end LinearReadout
end

#print axioms LinearReadout.agrees
#print axioms LinearReadout.family
#print axioms LinearReadout.no_transitive_fiber
