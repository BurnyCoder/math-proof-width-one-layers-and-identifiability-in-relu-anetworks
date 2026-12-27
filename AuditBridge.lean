import ScalarAudit
import WidthOne

/-!
# Relating the alternative proof to the original quotient

We read every scalar weight and bias directly. The only facts needed about
the orbit relation and evaluation are proved below from their definitions.
-/

noncomputable section
namespace AuditBridge
open WidthOne ScalarAudit

abbrev Witness := Net 1 [1, 1, 1] 1

def read (p : Witness) : Parameters :=
  ⟨p.1.W 0 0, p.1.b 0, p.2.1.W 0 0, p.2.1.b 0, p.2.2.1.W 0 0, p.2.2.1.b 0,
    (p.2.2.2 : Layer 1 1).W 0 0, (p.2.2.2 : Layer 1 1).b 0⟩

private def layer (w b : ℝ) : Layer 1 1 := ⟨fun _ _ => w, fun _ => b⟩

def write (p : Parameters) : Witness :=
  (layer p.w₁ p.b₁, layer p.w₂ p.b₂, layer p.w₃ p.b₃, layer p.w₄ p.b₄)

theorem read_write (p : Parameters) : read (write p) = p := rfl

theorem scalar_eval (p : Witness) (x : Vec 1) (i : Fin 1) :
    realize p x i = eval (read p) (x 0) := by
  rw [Fin.eq_zero i]
  simp only [realize, Layer.act, Layer.aff, Fintype.sum_unique]
  rfl

/-- Prove invariance along the entire equivalence closure from the last bias equation. -/
theorem fixed_bias (p q : Witness) (he : orbit p = orbit q) :
    (read p).b₄ = (read q).b₄ := by
  have h : Relation.EqvGen (@Related 1 [1, 1, 1] 1 (unchanged 1)) p q := Quotient.exact he
  clear he
  induction h with
  | rel x y hs =>
    simp only [Related] at hs
    obtain ⟨_, _, _, _, _, _, _, hb⟩ := hs
    simpa only [read, unchanged, Equiv.refl_apply, one_mul] using (hb 0).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem family (p : Witness) :
    ∃ F : ℝ → ↥(fiber p), Function.Injective F := by
  obtain ⟨f, same, distinct⟩ := outputBiasFamily (read p)
  have h (t : ℝ) : realize (write (f t)) = realize p := by
    funext x i
    rw [scalar_eval, scalar_eval, read_write, same]
  refine ⟨fun t => ⟨orbit (write (f t)), h t⟩, ?_⟩
  intro t u he
  apply distinct
  exact fixed_bias (write (f t)) (write (f u)) (congrArg Subtype.val he)

/-- Both answers with the same quantifiers as in the main file. -/
theorem answers :
    (∃ (m : ℕ) (h : List ℕ) (n : ℕ), Valid m h n ∧ 1 ∈ m :: h ∧
      ∀ p : Net m h n, ¬ Identifiable p) ∧
    ¬ (∀ (m : ℕ) (h : List ℕ) (n : ℕ), Valid m h n →
      ∃ p : Net m h n, FinitelyIdentifiable p) := by
  constructor
  · refine ⟨1, [1, 1, 1], 1, by simp [Valid], by simp, ?_⟩
    intro p hp
    obtain ⟨f, same, distinct⟩ := outputBiasFamily (read p)
    have h (t : ℝ) : orbit (write (f t)) = orbit p := by
      apply hp
      funext x i
      rw [scalar_eval, scalar_eval, read_write, same]
    have eq := fixed_bias _ _ ((h 0).trans (h 1).symm)
    exact zero_ne_one (distinct eq)
  · intro every
    obtain ⟨p, hp⟩ := every 1 [1, 1, 1] 1 (by simp [Valid])
    obtain ⟨F, hinj⟩ := family p
    exact Set.infinite_coe_iff.mp (Infinite.of_injective F hinj) hp

end AuditBridge
end

#print axioms AuditBridge.family
#print axioms AuditBridge.answers
