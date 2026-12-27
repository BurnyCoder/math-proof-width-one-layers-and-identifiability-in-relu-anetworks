import WidthOne

/-! Inspect the model and the precise mathematical statements after building. -/
open WidthOne

#print Layer.Rel
#print symmetry
#print fiber
#print Identifiable
#print FinitelyIdentifiable
#print Valid

set_option pp.explicit true in
#check @WidthOne.real_family_in_fiber
#check @WidthOne.conjecture_one_part_one
#check @WidthOne.neg_conjecture_one_part_two
#check @WidthOne.pair_no_identifiable
#check @WidthOne.Ramp.exactly_two
#check @WidthOne.Ramp.two_can_be_finite

-- Fully specified witness. This also fixes the domain and codomain of F.
example (p : Net 1 [1, 1, 1] 1) :
    ∃ F : ℝ → ↥(fiber p), Function.Injective F :=
  real_family_in_fiber [] [] p

-- In fact the same obstruction applies with nontrivial surrounding layers.
example (p : Net 4 [7, 1, 1, 1, 5] 2) : ¬ FinitelyIdentifiable p :=
  no_finite_fiber [7] [5] p
