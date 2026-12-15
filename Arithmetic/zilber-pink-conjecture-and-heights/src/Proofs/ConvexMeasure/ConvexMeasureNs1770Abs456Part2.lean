module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoinPart2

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
  induction x <;> simp_all [absDef_456, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.polynomial_rings_eq_lem_4]

variable {L L' : Type} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem abs_exists_lem_324 (x : ArtinGaloisJoinNs α) : 1 ≤ absDef_456 x := by
  induction x <;> simp only [absDef_456] <;> omega

private theorem convex_measure_le_lem_3200 (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ b) (a' ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.convex_measure_le_lem_3904 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a a' b]

private theorem convex_measure_le_lem_920 (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ b) (a' ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  have h := ConvexMeasureNs2062.mono_le_lem_122 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a a' b]

private theorem abs_prop_of_prime_zmod_lem (a a' b b' : L) :
    |ConvexMeasureNs2062.rel a b - ConvexMeasureNs2062.rel a' b'| ≤ ConvexMeasureNs2062.convexMeasureDef_34 a a' + ConvexMeasureNs2062.convexMeasureDef_34 b b' := by
  rw [abs_le, ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_906]
  constructor <;> linarith [ConvexMeasureNs2062.convex_measure_le_lem_2974 a a' b, ConvexMeasureNs2062.convex_measure_le_lem_2974 a' b' b,
    ConvexMeasureNs2062.convex_measure_le_lem_2974 a' a b', ConvexMeasureNs2062.convex_measure_le_lem_2974 a b b', ConvexMeasureNs2062.convex_measure_le_lem_3808 a a',
    ConvexMeasureNs2062.convex_measure_le_lem_3808 a' a, ConvexMeasureNs2062.convex_measure_le_lem_3808 b b', ConvexMeasureNs2062.convex_measure_le_lem_3808 b' b]

private theorem convex_measure_le_of_abs_lem_24 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    ConvexMeasureNs2062.convexMeasureDef_34 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, h_eq_hyp_4800, hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (f S) (f S')
  have m₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S S'
  rw [← inf S S' h_eq_hyp_4800] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO h_eq_hyp_4800) (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ h_eq_hyp_4800 hM')
  linarith

private theorem convex_measure_le_lem_1218 {x : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem convex_measure_le_of_abs_lem_38 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (f (x.eval s)) (x.eval b) ≤ (5 * absDef_456 x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [ArtinGaloisJoinNs.eval, absDef_456]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, derivDef_58⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, matrix_exists_lem_224⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [ArtinGaloisJoinNs.eval, absDef_456]; push_cast
    linarith [convex_measure_le_of_abs_lem_24 inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, convex_measure_le_lem_3200 (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, derivDef_58⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, matrix_exists_lem_224⟩ := ihy hx.2
    have := convex_measure_le_lem_920 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := convex_measure_le_lem_1218 hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [ArtinGaloisJoinNs.eval, absDef_456]; rw [inf _ _ hY]; push_cast; linarith

theorem abs_le_lem_294 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e)
    (hy : y.CoreArithmeticNs186 fun a => (O ≤ s a ∧ s a ≤ M) ∧ ConvexMeasureNs2062.convexMeasureDef_34 (f (s a)) (b a) ≤ e) :
    |ConvexMeasureNs2062.rel (x.eval s) (y.eval s) - ConvexMeasureNs2062.rel (x.eval b) (y.eval b)| ≤
      5 * (absDef_456 x + absDef_456 y) * e := by
  obtain ⟨⟨hX, hX'⟩, derivDef_58⟩ := convex_measure_le_of_abs_lem_38 inf len hx
  obtain ⟨⟨hY, hY'⟩, matrix_exists_lem_224⟩ := convex_measure_le_of_abs_lem_38 inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_prop_of_prime_zmod_lem (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := convex_measure_le_lem_1218 hx
  rw [abs_le]; unfold ConvexMeasureNs2062.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
