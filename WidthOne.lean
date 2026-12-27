import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three consecutive width-one layers obstruct finite identifiability

Grillo and Montúfar, "Most ReLU Networks Admit Identifiable Parameters",
arXiv:2605.03601v2, §2 and Conjecture 1 on p. 26.

The main theorem `real_family_in_fiber` constructs an injection from the reals
into each quotient fiber for every architecture containing the hidden widths
1,1,1 consecutively. See `conjecture_one_part_one` and
`neg_conjecture_one_part_two` for the two statements with architectures quantified.

The last two sections sharpen the result. See `pair_no_identifiable`
for arbitrary consecutive pairs and `Ramp.exactly_two` for the sharp
finite example. This file is self-contained relative to Mathlib 4.19.0.
-/

noncomputable section
namespace WidthOne

def R (x : ℝ) : ℝ := max x 0

lemma R_nn (x : ℝ) : 0 ≤ R x := le_max_right _ _
lemma R_of_nonneg {x : ℝ} (h : 0 ≤ x) : R x = x := max_eq_left h
lemma R_of_nonpos {x : ℝ} (h : x ≤ 0) : R x = 0 := max_eq_right h

lemma R_scale {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : R (c * x) = c * R x := by
  unfold R
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-! ## Compressing the scalar block -/

/-- A nonpositive outer bias allows a pair of ReLUs to be fused. -/
lemma fuse (a b x : ℝ) (hb : b ≤ 0) :
    R (a * R x + b) = R (R a * x + b) := by
  rcases le_total 0 a with ha | ha
  · rw [R_of_nonneg ha]
    rcases le_total 0 x with hx | hx
    · rw [R_of_nonneg hx]
    · rw [R_of_nonpos hx, mul_zero, zero_add, R_of_nonpos hb,
          R_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) hb)]
  · rw [R_of_nonpos ha, zero_mul, zero_add, R_of_nonpos hb,
        R_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (R_nn x)) hb)]

/-- Reflect a clipped affine function about half its upper plateau. -/
lemma reflect_clip (c d y : ℝ) (hc : c ≤ 0) (hd : 0 ≤ d) :
    R (c * R y + d) = d - R (-1 * R (c * y + d) + d) := by
  rcases le_total 0 y with hy | hy
  · have hcy := mul_nonpos_of_nonpos_of_nonneg hc hy
    rw [R_of_nonneg hy]
    have h : R (c * y + d) ≤ d := max_le (by linarith) hd
    rw [R_of_nonneg (show 0 ≤ -1 * R (c * y + d) + d by linarith)]
    ring
  · have hcy := mul_nonneg_of_nonpos_of_nonpos hc hy
    rw [R_of_nonpos hy, mul_zero, zero_add, R_of_nonneg hd,
        R_of_nonneg (add_nonneg hcy hd),
        R_of_nonpos (show -1 * (c * y + d) + d ≤ 0 by linarith), sub_zero]

/-- Two scalar hidden units in series followed by an affine map. Requiring
a positive second bias makes the later quotient invariant informative. -/
def Two (f : ℝ → ℝ) : Prop :=
  ∃ u v w b k e : ℝ, 0 < b ∧ ∀ x : ℝ, f x = k * R (w * R (u * x + v) + b) + e

lemma two_basic (a b k e : ℝ) :
    Two (fun x => k * R (a * R x + b) + e) := by
  rcases lt_or_ge 0 b with hb | hb
  · exact ⟨1, 0, a, b, k, e, hb, by intro x; simp⟩
  · refine ⟨R a, b, 1, 1, k, e - k, one_pos, ?_⟩
    intro x
    dsimp only
    rw [fuse a b x hb, one_mul, R_of_nonneg (add_nonneg (R_nn _) zero_le_one)]
    ring

/-- Every three-unit block reduces to two, including zero weights, constant
functions and exact coincidences between thresholds. -/
theorem compress (a b c d : ℝ) :
    Two (fun x => R (c * R (a * R x + b) + d)) := by
  rcases le_or_gt d 0 with hd | hd
  · have h : (fun x => R (c * R (a * R x + b) + d)) =
        (fun x => 1 * R (R c * a * R x + (R c * b + d)) + 0) := by
      funext x
      rw [fuse c d _ hd, mul_add, mul_assoc, add_assoc, one_mul, add_zero]
    rw [h]
    exact two_basic _ _ _ _
  rcases le_or_gt 0 c with hc | hc
  · have h : (fun x => R (c * R (a * R x + b) + d)) =
        (fun x => c * R (a * R x + b) + d) := by
      funext x
      exact R_of_nonneg (add_nonneg (mul_nonneg hc (R_nn _)) hd.le)
    rw [h]
    exact two_basic _ _ _ _
  rcases le_or_gt b 0 with hb | hb
  · refine ⟨R a, b, c, d, 1, 0, hd, ?_⟩
    intro x
    dsimp only
    rw [fuse a b x hb, one_mul, add_zero]
  rcases le_or_gt 0 a with ha | ha
  · have h : (fun x => R (c * R (a * R x + b) + d)) =
        (fun x => 1 * R (c * a * R x + (c * b + d)) + 0) := by
      funext x
      rw [R_of_nonneg (add_nonneg (mul_nonneg ha (R_nn x)) hb.le),
          mul_add, mul_assoc, add_assoc, one_mul, add_zero]
    rw [h]
    exact two_basic _ _ _ _
  rcases le_or_gt 0 (c * b + d) with ht | ht
  · have h : (fun x => R (c * R (a * R x + b) + d)) =
        (fun x => c * R (a * R x + b) + d) := by
      funext x
      have hmax : R (a * R x + b) ≤ b :=
        max_le (by linarith [mul_nonpos_of_nonpos_of_nonneg ha.le (R_nn x)]) hb.le
      exact R_of_nonneg (by linarith [mul_le_mul_of_nonpos_left hmax hc.le])
    rw [h]
    exact two_basic _ _ _ _
  · refine ⟨R (c * a), c * b + d, -1, d, -1, d, hd, ?_⟩
    intro x
    dsimp only
    rw [reflect_clip c d _ hc.le hd.le, mul_add c, ← mul_assoc c, add_assoc,
        fuse (c * a) (c * b + d) x ht.le]
    ring

/-! ## Parameter spaces and the realization map

The list contains only the hidden widths. All weights and biases are free
real parameters, including the bias of the affine output layer. -/

abbrev Vec (n : ℕ) := Fin n → ℝ

structure Layer (m n : ℕ) where
  W : Fin n → Fin m → ℝ
  b : Vec n

variable {m n k : ℕ} {h : List ℕ}

def Layer.aff (A : Layer m n) (x : Vec m) : Vec n :=
  fun i => (∑ j, A.W i j * x j) + A.b i

def Layer.act (A : Layer m n) (x : Vec m) : Vec n :=
  fun i => R (A.aff x i)

def Net : ℕ → List ℕ → ℕ → Type
  | m, [], n => Layer m n
  | m, k :: ks, n => Layer m k × Net k ks n

def realize : {m : ℕ} → {h : List ℕ} → {n : ℕ} → Net m h n → Vec m → Vec n
  | _, [], _, A, x => Layer.aff A x
  | _, k :: ks, n, p, x => @realize k ks n p.2 (Layer.act p.1 x)

/-- A reindexing together with one strictly positive scale per neuron.
The new coordinate i uses the old coordinate perm(i). -/
structure Change (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  s : Vec n
  pos : ∀ i, 0 < s i

def unchanged (n : ℕ) : Change n :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => one_pos⟩

def Change.apply (g : Change n) (x : Vec n) : Vec n :=
  fun i => g.s i * x (g.perm i)

@[simp] lemma unchanged_apply (x : Vec n) : (unchanged n).apply x = x := by
  funext i
  simp [Change.apply, unchanged]

/-- Row permutation and scaling, with compensating column operations for
the incoming change. Multiplying through avoids division. -/
def Layer.Rel (g : Change m) (t : Change n) (A B : Layer m n) : Prop :=
  (∀ i j, B.W i j * g.s j = t.s i * A.W (t.perm i) (g.perm j)) ∧
  (∀ i, B.b i = t.s i * A.b (t.perm i))

lemma Layer.Rel.aff {g : Change m} {t : Change n} {A B : Layer m n}
    (hAB : Layer.Rel g t A B) (x : Vec m) :
    B.aff (g.apply x) = t.apply (A.aff x) := by
  funext i
  unfold Layer.aff Change.apply
  rw [hAB.2 i, mul_add, Finset.mul_sum]
  congr 1
  calc
    _ = ∑ j, t.s i * (A.W (t.perm i) (g.perm j) * x (g.perm j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, hAB.1 i j, mul_assoc]
    _ = _ := Equiv.sum_comp g.perm (fun j => t.s i * (A.W (t.perm i) j * x j))

lemma Layer.Rel.act {g : Change m} {t : Change n} {A B : Layer m n}
    (hAB : Layer.Rel g t A B) (x : Vec m) :
    B.act (g.apply x) = t.apply (A.act x) := by
  funext i
  unfold Layer.act
  rw [hAB.aff]
  exact R_scale (t.pos i).le _

/-- Apply the hidden changes simultaneously. The input change is an
induction parameter, fixed to identity in the actual quotient. -/
def Related : {m : ℕ} → {h : List ℕ} → {n : ℕ} → Change m → Net m h n → Net m h n → Prop
  | _, [], n, g, A, B => Layer.Rel g (unchanged n) A B
  | _, k :: ks, n, g, p, q =>
      ∃ t : Change k, Layer.Rel g t p.1 q.1 ∧ @Related k ks n t p.2 q.2

lemma related_realize (g : Change m) (p q : Net m h n)
    (hpq : Related g p q) (x : Vec m) :
    realize q (g.apply x) = realize p x := by
  induction h generalizing m with
  | nil =>
    rw [Related] at hpq
    simpa only [realize, unchanged_apply] using hpq.aff x
  | cons k ks ih =>
    rw [Related] at hpq
    obtain ⟨t, hAB, htail⟩ := hpq
    rw [realize, realize, hAB.act]
    exact ih t p.2 q.2 htail _

/-- The equivalence relation generated by hidden permutations and positive
rescalings. Both external coordinate systems stay fixed. -/
def symmetry (m : ℕ) (h : List ℕ) (n : ℕ) : Setoid (Net m h n) where
  r := Relation.EqvGen (@Related m h n (unchanged m))
  iseqv := Relation.EqvGen.is_equivalence _

abbrev Orbit (m : ℕ) (h : List ℕ) (n : ℕ) := Quotient (symmetry m h n)

def orbit (p : Net m h n) : Orbit m h n := Quotient.mk _ p

lemma invariant {α : Type} (F : Net m h n → α)
    (step : ∀ p q : Net m h n, Related (unchanged m) p q → F p = F q)
    (p q : Net m h n) (hpq : (symmetry m h n).r p q) : F p = F q := by
  change Relation.EqvGen _ p q at hpq
  induction hpq with
  | rel a b h' => exact step a b h'
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The realization map on the quotient. -/
def qRealize : Orbit m h n → Vec m → Vec n :=
  Quotient.lift (@realize m h n) (invariant (@realize m h n) (by
    intro p q hpq
    funext x
    simpa only [unchanged_apply] using (related_realize (unchanged m) p q hpq x).symm))

def fiber (p : Net m h n) : Set (Orbit m h n) := {q | qRealize q = realize p}

def Identifiable (p : Net m h n) : Prop :=
  ∀ q : Net m h n, realize q = realize p → orbit q = orbit p

def FinitelyIdentifiable (p : Net m h n) : Prop := (fiber p).Finite

lemma identifiable_finite (p : Net m h n) (hp : Identifiable p) :
    FinitelyIdentifiable p := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  have aux : ∀ q ∈ fiber p, q = orbit p := by
    intro q
    refine Quotient.inductionOn q ?_
    intro z hz
    exact hp z hz
  exact (aux a ha).trans (aux b hb).symm

/-! ## An invariant at a fixed triple of singleton hidden layers -/

/-- Skip the designated prefix. At the triple return b₃ / (W₃ b₂),
using Lean's total division. Our constructed representatives all have
strictly positive denominators. -/
def ratio (front back : List ℕ) {m n : ℕ}
    (p : Net m (front ++ 1 :: 1 :: 1 :: back) n) : ℝ :=
  match front with
  | [] => (p.2.2.1 : Layer 1 1).b 0 /
      ((p.2.2.1 : Layer 1 1).W 0 0 * (p.2.1 : Layer 1 1).b 0)
  | j :: js => @ratio js back j n p.2

lemma ratio_related (front back : List ℕ) (g : Change m)
    (p q : Net m (front ++ 1 :: 1 :: 1 :: back) n)
    (hpq : Related g p q) : ratio front back p = ratio front back q := by
  induction front generalizing m with
  | cons j js ih =>
    simp only [List.cons_append, Related] at hpq
    obtain ⟨t, _, ht⟩ := hpq
    exact ih t p.2 q.2 ht
  | nil =>
    simp only [List.nil_append, Related] at hpq
    obtain ⟨s₁, _, s₂, h₂, s₃, h₃, _⟩ := hpq
    have b₂ := h₂.2 0
    have b₃ := h₃.2 0
    have w₃ := h₃.1 0 0
    rw [Fin.eq_zero (s₂.perm 0)] at b₂ w₃
    rw [Fin.eq_zero (s₃.perm 0)] at b₃ w₃
    rw [ratio, ratio, b₂, b₃, ← mul_assoc, w₃, mul_assoc]
    exact (mul_div_mul_left _ _ (s₃.pos 0).ne').symm

lemma ratio_eq_of_orbit_eq (front back : List ℕ)
    (p q : Net m (front ++ 1 :: 1 :: 1 :: back) n)
    (heq : orbit p = orbit q) : ratio front back p = ratio front back q :=
  invariant (@ratio front back m n) (ratio_related front back (unchanged m))
    p q (Quotient.exact heq)

/-! ## Propagating the scalar identity through a network -/

def scalar (w b : ℝ) : Layer 1 1 := ⟨fun _ _ => w, fun _ => b⟩

lemma aff_one (A : Layer 1 n) (x : Vec 1) (i : Fin n) :
    A.aff x i = A.W i 0 * x 0 + A.b i := by
  unfold Layer.aff
  rw [Fintype.sum_unique]
  rfl

lemma act_one (A : Layer 1 1) (x : Vec 1) :
    A.act x 0 = R (A.W 0 0 * x 0 + A.b 0) := by
  unfold Layer.act
  rw [aff_one]

/-- Postcompose a scalar preactivation by z ↦ u z + v before the ReLU. -/
def post (A : Layer m 1) (u v : ℝ) : Layer m 1 :=
  ⟨fun i j => u * A.W i j, fun i => u * A.b i + v⟩

lemma post_act (A : Layer m 1) (u v : ℝ) (x : Vec m) :
    (post A u v).act x 0 = R (u * A.aff x 0 + v) := by
  simp only [Layer.act, Layer.aff, post, mul_add, Finset.mul_sum, mul_assoc, add_assoc]

/-- Absorb z ↦ k z + e into the affine part of the next layer. -/
def pre (A : Layer 1 n) (k e : ℝ) : Layer 1 n :=
  ⟨fun i j => A.W i j * k, fun i => A.W i 0 * e + A.b i⟩

lemma pre_aff (A : Layer 1 n) (k e : ℝ) (x y : Vec 1)
    (hy : y 0 = k * x 0 + e) : (pre A k e).aff x = A.aff y := by
  funext i
  rw [aff_one, aff_one, hy]
  simp only [pre]
  ring

def preNet (k e : ℝ) : {h : List ℕ} → {n : ℕ} → Net 1 h n → Net 1 h n
  | [], _, A => pre A k e
  | _ :: _, _, p => (pre p.1 k e, p.2)

lemma preNet_realize (p : Net 1 h n) (k e : ℝ) (x y : Vec 1)
    (hy : y 0 = k * x 0 + e) : realize (preNet k e p) x = realize p y := by
  cases h with
  | nil => exact pre_aff p k e x y hy
  | cons j js =>
    have hact : (pre p.1 k e).act x = (p.1 : Layer 1 j).act y := by
      unfold Layer.act
      rw [pre_aff p.1 k e x y hy]
    simp only [preNet, realize, hact]

/-- First replace the three units by the compressed pair. Reinsert
the third as an always nonnegative shift. Undo the shift by changing
only the next affine map. Its output width can be arbitrary. -/
lemma at_front (back : List ℕ) (p : Net m (1 :: 1 :: 1 :: back) n)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ q : Net m (1 :: 1 :: 1 :: back) n, realize q = realize p ∧ ratio [] back q = t := by
  let A : Layer m 1 := p.1
  let B : Layer 1 1 := p.2.1
  let C : Layer 1 1 := p.2.2.1
  let tail : Net 1 back n := p.2.2.2
  obtain ⟨u, v, w, b, k, e, hb, H⟩ := compress (B.W 0 0) (B.b 0) (C.W 0 0) (C.b 0)
  let A' := post A u v
  let B' := scalar w b
  let C' := scalar 1 (t * b)
  refine ⟨(A', B', C', preNet k (e - k * (t * b)) tail), ?_, ?_⟩
  · funext x
    change realize (preNet k (e - k * (t * b)) tail)
      (C'.act (B'.act (A'.act x))) = realize tail (C.act (B.act (A.act x)))
    apply preNet_realize
    rw [act_one C, act_one B, act_one C', act_one B']
    change R (C.W 0 0 * R (B.W 0 0 * R (A.aff x 0) + B.b 0) + C.b 0) =
      k * R (1 * R (w * (post A u v).act x 0 + b) + t * b) + (e - k * (t * b))
    specialize H (A.aff x 0)
    dsimp only at H
    rw [post_act, one_mul, R_of_nonneg (add_nonneg (R_nn _) (mul_nonneg ht hb.le)), H]
    ring
  · change t * b / (1 * b) = t
    rw [one_mul, mul_div_cancel_right₀ _ hb.ne']

/-- Every nonnegative value of the invariant occurs in every nonempty
fiber, regardless of the widths on either side of the block. -/
theorem prescribe_ratio (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: 1 :: back) n) (t : ℝ) (ht : 0 ≤ t) :
    ∃ q : Net m (front ++ 1 :: 1 :: 1 :: back) n,
      realize q = realize p ∧ ratio front back q = t := by
  induction front generalizing m with
  | nil => exact at_front back p t ht
  | cons j js ih =>
    obtain ⟨q, hq, hr⟩ := ih (m := j) p.2
    refine ⟨(p.1, q), ?_, hr⟩
    funext x
    exact congrFun hq (Layer.act p.1 x)

/-! ## The quotient fiber and the two conjectures -/

/-- Each quotient fiber in the image contains an injective copy of ℝ. -/
theorem real_family_in_fiber (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: 1 :: back) n) :
    ∃ F : ℝ → ↥(fiber p), Function.Injective F := by
  choose q hq hratio using
    (fun s : ℝ => prescribe_ratio front back p (Real.exp s) (Real.exp_pos s).le)
  refine ⟨fun s => ⟨orbit (q s), hq s⟩, ?_⟩
  intro s t heq
  have he : orbit (q s) = orbit (q t) := congrArg Subtype.val heq
  apply Real.exp_injective
  rw [← hratio s, ← hratio t]
  exact ratio_eq_of_orbit_eq front back _ _ he

theorem no_finite_fiber (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: 1 :: back) n) :
    ¬ FinitelyIdentifiable p := by
  obtain ⟨F, hF⟩ := real_family_in_fiber front back p
  exact Set.infinite_coe_iff.mp (Infinite.of_injective F hF)

theorem no_identifiable (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: 1 :: back) n) :
    ¬ Identifiable p :=
  fun hp => no_finite_fiber front back p (identifiable_finite p hp)

/-- Input and output widths, and every hidden width, must be positive. -/
def Valid (m : ℕ) (h : List ℕ) (n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ ∀ j ∈ h, 0 < j

/-- Grillo–Montúfar Conjecture 1(1). The list m :: h contains exactly
the non-output widths. -/
theorem conjecture_one_part_one :
    ∃ (m : ℕ) (h : List ℕ) (n : ℕ), Valid m h n ∧ 1 ∈ m :: h ∧
      ∀ p : Net m h n, ¬ Identifiable p := by
  refine ⟨1, [1, 1, 1], 1, by simp [Valid], by simp, ?_⟩
  exact fun p => no_identifiable [] [] p

/-- Negation of Grillo–Montúfar Conjecture 1(2). -/
theorem neg_conjecture_one_part_two :
    ¬ (∀ (m : ℕ) (h : List ℕ) (n : ℕ), Valid m h n →
        ∃ p : Net m h n, FinitelyIdentifiable p) := by
  intro all
  obtain ⟨p, hp⟩ := all 1 [1, 1, 1] 1 (by simp [Valid])
  exact no_finite_fiber [] [] p hp

/-!
# Two consecutive scalar hidden layers obstruct uniqueness

The argument uses a scalar activation of the complete network as a
function of its original input. It applies even when the preceding
layers have a restricted image or the following layers are constant.
-/

/-- The output of the second unit in the designated consecutive pair. -/
def signal (front back : List ℕ) {m n : ℕ}
    (p : Net m (front ++ 1 :: 1 :: back) n) (x : Vec m) : ℝ :=
  match front with
  | [] => (p.2.1 : Layer 1 1).act (Layer.act p.1 x) 0
  | j :: js => @signal js back j n p.2 (Layer.act p.1 x)

lemma signal_related (front back : List ℕ) (g : Change m)
    (p q : Net m (front ++ 1 :: 1 :: back) n) (hpq : Related g p q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, signal front back q (g.apply x) = c * signal front back p x := by
  induction front generalizing m with
  | nil =>
    simp only [List.nil_append, Related] at hpq
    obtain ⟨s₁, h₁, s₂, h₂, _⟩ := hpq
    refine ⟨s₂.s 0, s₂.pos 0, ?_⟩
    intro x
    rw [signal, signal, h₁.act, h₂.act]
    unfold Change.apply
    rw [Fin.eq_zero (s₂.perm 0)]
  | cons j js ih =>
    simp only [List.cons_append, Related] at hpq
    obtain ⟨t, h₁, ht⟩ := hpq
    obtain ⟨c, hc, hh⟩ := ih t p.2 q.2 ht
    refine ⟨c, hc, ?_⟩
    intro x
    rw [signal, signal, h₁.act, hh]

lemma signal_orbit (front back : List ℕ)
    (p q : Net m (front ++ 1 :: 1 :: back) n) (hpq : orbit p = orbit q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, signal front back q x = c * signal front back p x := by
  have H := Quotient.exact hpq
  change Relation.EqvGen (@Related m (front ++ 1 :: 1 :: back) n (unchanged m)) p q at H
  clear hpq
  induction H with
  | rel a b h' =>
    simpa only [unchanged_apply] using signal_related front back (unchanged m) a b h'
  | refl _ => exact ⟨1, one_pos, fun _ => (one_mul _).symm⟩
  | symm _ _ _ ih =>
    obtain ⟨c, hc, hh⟩ := ih
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    intro x
    rw [hh, inv_mul_cancel_left₀ hc.ne']
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨c, hc, h₁⟩ := ih1
    obtain ⟨d, hd, h₂⟩ := ih2
    exact ⟨d * c, mul_pos hd hc, fun x => by rw [h₂, h₁, mul_assoc]⟩

/-- Either raise the second activation by one or reflect it in a
horizontal line. The old activation is affine in the new one with
nonzero intercept in both constructions. -/
lemma move_pair (A : Layer m 1) (B : Layer 1 1) :
    ∃ (C : Layer m 1) (D : Layer 1 1) (k e : ℝ), e ≠ 0 ∧
      ∀ x, B.act (A.act x) 0 = k * D.act (C.act x) 0 + e := by
  let w := B.W 0 0
  let b := B.b 0
  rcases le_or_gt b 0 with hb | hb
  · refine ⟨post A (R w) b, scalar 1 1, 1, -1, by norm_num, ?_⟩
    intro x
    rw [act_one, act_one, post_act]
    change R (w * R (A.aff x 0) + b) = 1 * R (1 * R (R w * A.aff x 0 + b) + 1) + -1
    rw [fuse w b _ hb, one_mul, one_mul, R_of_nonneg (add_nonneg (R_nn _) zero_le_one)]
    ring
  rcases le_or_gt 0 w with hw | hw
  · refine ⟨A, scalar w (b + 1), 1, -1, by norm_num, ?_⟩
    intro x
    rw [act_one, act_one]
    change R (w * R (A.aff x 0) + b) = 1 * R (w * R (A.aff x 0) + (b + 1)) + -1
    have hu := mul_nonneg hw (R_nn (A.aff x 0))
    rw [R_of_nonneg (add_nonneg hu hb.le),
        R_of_nonneg (add_nonneg hu (add_nonneg hb.le zero_le_one))]
    ring
  · refine ⟨post A w b, scalar (-1) b, -1, b, hb.ne', ?_⟩
    intro x
    rw [act_one, act_one, post_act]
    change R (w * R (A.aff x 0) + b) = -1 * R (-1 * R (w * A.aff x 0 + b) + b) + b
    rw [reflect_clip w b _ hw.le hb.le]
    ring

lemma move_signal (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: back) n) :
    ∃ (q : Net m (front ++ 1 :: 1 :: back) n) (k e : ℝ),
      e ≠ 0 ∧ realize q = realize p ∧
      ∀ x, signal front back p x = k * signal front back q x + e := by
  induction front generalizing m with
  | nil =>
    obtain ⟨C, D, k, e, he, hs⟩ := move_pair p.1 p.2.1
    refine ⟨(C, D, @preNet k e back n p.2.2), k, e, he, ?_, hs⟩
    funext x
    exact preNet_realize (h := back) p.2.2 k e (D.act (C.act x)) _ (hs x)
  | cons j js ih =>
    obtain ⟨q, k, e, he, hq, hs⟩ := ih (m := j) p.2
    exact ⟨(p.1, q), k, e, he, funext fun x => congrFun hq (Layer.act p.1 x),
      fun x => hs (Layer.act p.1 x)⟩

/-- Replace a constant signal by any nonnegative constant. The conclusion
is pointwise so that the prefix need not be surjective. -/
lemma replace_constant (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: back) n) (a t : ℝ) (ht : 0 ≤ t) :
    ∃ q : Net m (front ++ 1 :: 1 :: back) n, (∀ x, signal front back q x = t) ∧
      ∀ x, signal front back p x = a → realize q x = realize p x := by
  induction front generalizing m with
  | nil =>
    refine ⟨(p.1, scalar 0 t, @preNet 0 a back n p.2.2), ?_, ?_⟩
    · intro x
      rw [signal, act_one]
      simp only [scalar, zero_mul, zero_add, R_of_nonneg ht]
    · intro x hx
      apply preNet_realize (h := back) p.2.2 0 a
        ((scalar 0 t).act (Layer.act p.1 x)) (Layer.act p.2.1 (Layer.act p.1 x))
      rw [zero_mul, zero_add]
      exact hx
  | cons j js ih =>
    obtain ⟨q, hq, hs⟩ := ih (m := j) p.2
    exact ⟨(p.1, q), fun x => hq (Layer.act p.1 x), fun x => hs (Layer.act p.1 x)⟩

/-- Two consecutive width-one hidden layers rule out identifiability
everywhere, with arbitrary layers on either side. -/
theorem pair_no_identifiable (front back : List ℕ)
    (p : Net m (front ++ 1 :: 1 :: back) n) : ¬ Identifiable p := by
  intro hi
  obtain ⟨q, k, e, he, hq, hs⟩ := move_signal front back p
  obtain ⟨c, _, hc⟩ := signal_orbit front back p q (hi q hq).symm
  have eqn (x : Vec m) : (1 - k * c) * signal front back p x = e := by
    have H := hs x
    rw [hc, ← mul_assoc] at H
    rw [sub_mul, one_mul]
    exact sub_eq_of_eq_add' H
  have hn : 1 - k * c ≠ 0 := by
    intro hz
    have h := eqn 0
    rw [hz, zero_mul] at h
    exact he h.symm
  have fixed (x : Vec m) : signal front back p x = signal front back p 0 :=
    mul_left_cancel₀ hn ((eqn x).trans (eqn 0).symm)
  obtain ⟨r, hr, h⟩ := replace_constant front back p (signal front back p 0) 0 le_rfl
  have same := hi r (funext fun x => h x (fixed x))
  obtain ⟨s, _, hsig⟩ := signal_orbit front back r p same
  have hz := hsig 0
  rw [hr, mul_zero] at hz
  have bad := eqn 0
  rw [hz, mul_zero] at bad
  exact he bad.symm

/-!
# Sharpness for two hidden layers

For architecture (1,1,1,1), the clipped ramp R(3 − R(x)) has exactly
two symmetry orbits in its full fiber. No genericity assumptions are used.
-/

namespace Ramp

abbrev PairNet := Net 1 [1, 1] 1

def pack (u a w b v d : ℝ) : PairNet :=
  (scalar u a, scalar w b, scalar v d)

def score (u a w b v d x : ℝ) := v * R (w * R (u * x + a) + b) + d

def ramp (x : ℝ) := R (-1 * R x + 3)

def left : PairNet := pack 1 0 (-1) 3 1 0
def right : PairNet := pack (-1) 3 (-1) 3 (-1) 3

lemma pack_realize (u a w b v d : ℝ) (x : Vec 1) :
    realize (pack u a w b v d) x 0 = score u a w b v d (x 0) := by
  change (scalar v d).aff ((scalar w b).act ((scalar u a).act x)) 0 = _
  rw [aff_one, act_one, act_one]
  rfl

lemma left_realize (x : Vec 1) : realize left x 0 = ramp (x 0) := by
  simp only [left, pack_realize, score, ramp, one_mul, add_zero]

lemma right_realize : realize right = realize left := by
  funext x i
  rw [Fin.eq_zero i, left_realize, right, pack_realize]
  unfold score ramp
  rw [reflect_clip (-1) 3 (x 0) (by norm_num) (by norm_num)]
  ring

lemma zero_on_equal {x y : ℝ} (hne : x ≠ y) (h : R x = R y) : R x = 0 := by
  by_contra hn
  have hx : 0 ≤ x := le_of_not_gt (fun hl => hn (R_of_nonpos hl.le))
  have hy : 0 ≤ y := le_of_not_gt (fun hl => hn (h.trans (R_of_nonpos hl.le)))
  rw [R_of_nonneg hx, R_of_nonneg hy] at h
  exact hne h

lemma remove_R {v x d c : ℝ} (hne : c ≠ d) (heq : v * R x + d = c) :
    v * x + d = c := by
  rcases le_total 0 x with hx | hx
  · rwa [R_of_nonneg hx] at heq
  · rw [R_of_nonpos hx, mul_zero, zero_add] at heq
    exact (hne heq.symm).elim

/-- Only six evaluations are needed to pin down the positive orientation. -/
lemma positive_form (u a w b v d : ℝ) (hu : 0 < u)
    (h : ∀ x, score u a w b v d x = ramp x) :
    a = 0 ∧ 0 < b ∧ w * u = -(b / 3) ∧ v * b = 3 ∧ d = 0 := by
  have hm := (h (-1)).trans (show ramp (-1) = 3 by norm_num [ramp, R])
  have h0 := (h 0).trans (show ramp 0 = 3 by norm_num [ramp, R])
  have h1 := (h 1).trans (show ramp 1 = 2 by norm_num [ramp, R])
  have h2 := (h 2).trans (show ramp 2 = 1 by norm_num [ramp, R])
  have h3 := (h 3).trans (show ramp 3 = 0 by norm_num [ramp, R])
  have h4 := (h 4).trans (show ramp 4 = 0 by norm_num [ramp, R])
  simp only [score, mul_zero, zero_add, mul_one, mul_neg_one] at hm h0 h1 h2 h3 h4
  have hv : v ≠ 0 := by
    intro he
    rw [he, zero_mul] at h0 h1
    linarith
  have hw : w ≠ 0 := by
    intro he
    rw [he, zero_mul] at h0 h1
    linarith
  have hpos : 0 < u + a := by
    by_contra! hneg
    rw [R_of_nonpos (by linarith : a ≤ 0)] at h0
    rw [R_of_nonpos hneg] at h1
    linarith
  rw [R_of_nonneg hpos.le] at h1
  rw [R_of_nonneg (by linarith : 0 ≤ u * 2 + a)] at h2
  rw [R_of_nonneg (by linarith : 0 ≤ u * 3 + a)] at h3
  rw [R_of_nonneg (by linarith : 0 ≤ u * 4 + a)] at h4
  have hdiff : w * (u * 3 + a) + b ≠ w * (u * 4 + a) + b := by
    intro he
    have := mul_left_cancel₀ hw (add_right_cancel he)
    linarith
  have hz := zero_on_equal hdiff (mul_left_cancel₀ hv (add_right_cancel (h3.trans h4.symm)))
  rw [hz, mul_zero, zero_add] at h3
  have l0 := remove_R (by linarith) h0
  have lm := remove_R (by linarith) hm
  have l1 := remove_R (by linarith) h1
  have l2 := remove_R (by linarith) h2
  have hplateau := mul_left_cancel₀ hw (add_right_cancel
    (mul_left_cancel₀ hv (add_right_cancel (l0.trans lm.symm))))
  have hz0 := zero_on_equal (by linarith : a ≠ -u + a) hplateau
  rw [hz0, mul_zero, zero_add] at l0 h0
  have hb : 0 < b := by
    by_contra! hn
    rw [R_of_nonpos hn, mul_zero] at h0
    linarith
  have hvb : v * b = 3 := by linarith
  ring_nf at l1 l2
  have ha : a = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hv hw)
    rw [mul_zero]
    linarith only [l1, l2, hvb, h3]
  have hwu : w * u = -(b / 3) := by
    apply mul_left_cancel₀ hv
    rw [mul_neg, ← mul_div_assoc]
    linarith only [l1, l2, hvb]
  exact ⟨ha, hb, hwu, hvb, h3⟩

def scale (s : ℝ) (hs : 0 < s) : Change 1 :=
  ⟨Equiv.refl _, fun _ => s, fun _ => hs⟩

lemma pack_cases (u a w b v d : ℝ) (h : ∀ x, score u a w b v d x = ramp x) :
    orbit (pack u a w b v d) = orbit left ∨ orbit (pack u a w b v d) = orbit right := by
  rcases lt_trichotomy 0 u with hu | hu | hu
  · obtain ⟨ha, hb, hw, hv, hd⟩ := positive_form u a w b v d hu h
    left
    symm
    apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨scale u hu, ?_, scale (b / 3) (by linarith), ?_, ?_⟩
    · simp [Layer.Rel, scale, unchanged, pack, left, scalar, ha]
    · simp [Layer.Rel, scale, pack, left, scalar, hw]
    · simp [Related, Layer.Rel, scale, unchanged, pack, left, scalar, hd]
      linarith
  · have h0 := (h 0).trans (show ramp 0 = 3 by norm_num [ramp, R])
    have h3 := (h 3).trans (show ramp 3 = 0 by norm_num [ramp, R])
    rw [← hu] at h0 h3
    simp only [score, zero_mul] at h0 h3
    linarith
  · have hrev : ∀ x, score (-u) (u * 3 + a) w b (-v) (3 - d) x = ramp x := by
      intro x
      calc
        _ = 3 - score u a w b v d (-1 * x + 3) := by
          unfold score
          rw [show -u * x + (u * 3 + a) = u * (-1 * x + 3) + a by ring]
          ring
        _ = ramp x := by
          rw [h]
          exact (reflect_clip (-1) 3 x (by norm_num) (by norm_num)).symm
    obtain ⟨ha, hb, hw, hv, hd⟩ := positive_form _ _ _ _ _ _ (by linarith) hrev
    right
    symm
    apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨scale (-u) (by linarith), ?_, scale (b / 3) (by linarith), ?_, ?_⟩
    · simp [Layer.Rel, scale, unchanged, pack, right, scalar]
      linarith
    · simp [Layer.Rel, scale, pack, right, scalar]
      linarith
    · simp [Related, Layer.Rel, scale, unchanged, pack, right, scalar]
      constructor <;> linarith

/-- No parameters are omitted by the scalar notation. -/
lemma unpack (p : PairNet) : ∃ u a w b v d, p = pack u a w b v d := by
  have one (A : Layer 1 1) : A = scalar (A.W 0 0) (A.b 0) := by
    cases A with
    | mk W b =>
      have hw : W = fun _ _ => W 0 0 := by
        funext i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
      have hb : b = fun _ => b 0 := by
        funext i
        rw [Fin.eq_zero i]
      exact congrArg₂ Layer.mk hw hb
  obtain ⟨A, B, D⟩ := p
  refine ⟨A.W 0 0, A.b 0, B.W 0 0, B.b 0, (D : Layer 1 1).W 0 0, (D : Layer 1 1).b 0, ?_⟩
  exact congrArg₂ Prod.mk (one A) (congrArg₂ Prod.mk (one B) (one D))

/-- The output bias is unchanged by all hidden-layer operations. -/
def outBias (p : PairNet) : ℝ := (p.2.2 : Layer 1 1).b 0

lemma outBias_eq (p q : PairNet) (h : orbit p = orbit q) : outBias p = outBias q := by
  refine invariant outBias ?_ p q (Quotient.exact h)
  intro x y he
  simp only [Related] at he
  obtain ⟨_, _, _, _, _, hb⟩ := he
  simpa only [outBias, unchanged, Equiv.refl_apply, one_mul] using (hb 0).symm

theorem distinct : orbit left ≠ orbit right := by
  intro he
  have h : (0 : ℝ) = 3 := outBias_eq _ _ he
  norm_num at h

theorem exactly_two : fiber left = {orbit left, orbit right} ∧ orbit left ≠ orbit right := by
  refine ⟨?_, distinct⟩
  ext q
  refine Quotient.inductionOn q ?_
  intro p
  change realize p = realize left ↔ orbit p ∈ ({orbit left, orbit right} : Set _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨u, a, w, b, v, d, rfl⟩ := unpack p
    apply pack_cases
    intro x
    have H := congrFun (congrFun h (fun _ => x)) 0
    rw [pack_realize, left_realize] at H
    exact H
  · rintro (he | he)
    · exact congrArg (@qRealize 1 1 [1, 1]) he
    · exact (congrArg (@qRealize 1 1 [1, 1]) he).trans right_realize

theorem two_can_be_finite : FinitelyIdentifiable left := by
  unfold FinitelyIdentifiable
  rw [exactly_two.1]
  exact (Set.finite_singleton _).insert _

end Ramp
end WidthOne
end

#print axioms WidthOne.real_family_in_fiber
#print axioms WidthOne.conjecture_one_part_one
#print axioms WidthOne.neg_conjecture_one_part_two
#print axioms WidthOne.pair_no_identifiable
#print axioms WidthOne.Ramp.exactly_two
#print axioms WidthOne.Ramp.two_can_be_finite
