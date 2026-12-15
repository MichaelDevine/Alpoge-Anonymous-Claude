module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoin

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

def absDef_456 {α : Type} : ArtinGaloisJoinNs α → ℕ
  | .atom _ => 1
  | .sup x y => absDef_456 x + absDef_456 y
  | .inf x y => absDef_456 x + absDef_456 y
theorem abs_le_lem_2314 {α β : Type} (f : α → β) (x : ArtinGaloisJoinNs α) : absDef_456 (x.map f) = absDef_456 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem abs_exists_lem_324 (x : ArtinGaloisJoinNs α) : 1 ≤ absDef_456 x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem abs_exists_lem_58 {q : α → Prop} {x : ArtinGaloisJoinNs α} (hx : x.CoreArithmeticNs186 q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem convex_measure_le_lem_3200 (a a' b b' : L) : ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ b) (a' ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.convex_measure_le_lem_3904 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a a' b]

private theorem convex_measure_le_lem_920 (a a' b b' : L) : ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ b) (a' ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.mono_le_lem_122 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a a' b]

private theorem abs_prop_of_prime_zmod_lem (a a' b b' : L) :
    |ConvexMeasureNs2062.rel a b - ConvexMeasureNs2062.rel a' b'| ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_906, abs_le]
  constructor <;> linarith [ConvexMeasureNs2062.convex_measure_le_lem_2974 a a' b, ConvexMeasureNs2062.convex_measure_le_lem_2974 a' b' b, ConvexMeasureNs2062.convex_measure_le_lem_2974 a' a b',
    ConvexMeasureNs2062.convex_measure_le_lem_2974 a b b', ConvexMeasureNs2062.convex_measure_le_lem_3808 a a', ConvexMeasureNs2062.convex_measure_le_lem_3808 a' a, ConvexMeasureNs2062.convex_measure_le_lem_3808 b b',
    ConvexMeasureNs2062.convex_measure_le_lem_3808 b' b]

private theorem convex_measure_le_of_abs_lem_24 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : ConvexMeasureNs2062.convexMeasureDef_34 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S S', ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (f S) (f S')]

theorem convex_measure_le_of_abs_lem_38 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (x.eval s)) (x.eval b) ≤ (5 * absDef_456 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := abs_exists_lem_58 hx
    exact (ConvexMeasureNs2062.convex_measure_le_lem_3026 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [absDef_456]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨IsMatrixLinearLePred76, derivDef_58⟩ := ih hx.1
    obtain ⟨my, matrix_exists_lem_224⟩ := ih' hx.2
    refine ⟨⟨IsMatrixLinearLePred76.1.trans le_sup_left, sup_le IsMatrixLinearLePred76.2 my.2⟩, ?_⟩
    have h₁ := convex_measure_le_of_abs_lem_24 inf len IsMatrixLinearLePred76 my
    have h₂ := convex_measure_le_lem_3200 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [ArtinGaloisJoinNs.eval, absDef_456]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨IsMatrixLinearLePred76, derivDef_58⟩ := ih hx.1
    obtain ⟨my, matrix_exists_lem_224⟩ := ih' hx.2
    refine ⟨⟨le_inf IsMatrixLinearLePred76.1 my.1, inf_le_left.trans IsMatrixLinearLePred76.2⟩, ?_⟩
    have h₂ := convex_measure_le_lem_920 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [ArtinGaloisJoinNs.eval, absDef_456, inf _ _ my.1]
    push_cast
    linarith

theorem abs_le_lem_294 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e)
    (hy : y.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e) :
    |ConvexMeasureNs2062.rel (x.eval s) (y.eval s) - ConvexMeasureNs2062.rel (x.eval b) (y.eval b)| ≤ 5 * (absDef_456 x + absDef_456 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := abs_exists_lem_58 hx
    exact (ConvexMeasureNs2062.convex_measure_le_lem_3026 ..).trans ha
  obtain ⟨IsMatrixLinearLePred76, derivDef_58⟩ := convex_measure_le_of_abs_lem_38 inf len hx
  obtain ⟨my, matrix_exists_lem_224⟩ := convex_measure_le_of_abs_lem_38 inf len hy
  have e₁ := abs_le.1 (len _ IsMatrixLinearLePred76.1 IsMatrixLinearLePred76.2)
  have e₂ := abs_le.1 (len _ (le_inf IsMatrixLinearLePred76.1 my.1) (inf_le_left.trans IsMatrixLinearLePred76.2))
  have e₃ := abs_le.1 (abs_prop_of_prime_zmod_lem (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [ConvexMeasureNs2062.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
