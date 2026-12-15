module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureCoprimePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2
public import Proofs.TensorLiouville.MatrixLinearNs370UltraPolynomialRingsLe
import Proofs.CoreArithmetic.CoreArithmeticNs298CoreArithmeticNePart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem ConvexMeasureNs906.core_arithmetic_eq_lem_10490 (S : ConvexMeasureNs906 M) {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → CoreArithmeticNs2402 M) (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((y (linear_recurrence_le_lem p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v)
    (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) =
      zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) :=
  CoreArithmeticNs298.core_arithmetic_eq_lem_10490 p hS C hy hw s

theorem ConvexMeasureNs906.convex_measure_eq_of_prime_lem_8 (S : ConvexMeasureNs906 M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → CoreArithmeticNs2402 M) (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((y (linear_recurrence_le_lem p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v)
    (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) =
      zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) := by
  set N : Finset (OnePoint K) := C.map (linear_recurrence_le_lem p) with hN
  set D := zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) with hD
  set X := convexMeasureDef_844 p N (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s)
  set H := convexMeasureDef_844 p N y (linear_recurrence_le_lem p s)
  choose O n artin_galois_exists_of_submodule_lem short IsSumExistsPred28 hlt using fun k : ℕ => S.convex_measure_exists_lem_116 (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd h_step_hyp_4234 st' using fun k => S.convex_measure_eq_lem_2444 (artin_galois_exists_of_submodule_lem k) (IsSumExistsPred28 k) (hlt k)
  have lim : Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => ConvexMeasureNs826.matrix_le_lem_220 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : AbelianHeightsNs22 M → Prop}, (∃ δ > 0, ∀ O, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (tensor_liouville_le_lem_140 X (D ⊞₂ H) hη) |>.and <|
      ev (tensor_liouville_le_lem_218 p N (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) hη) |>.and <|
      ev (tensor_liouville_le_lem_218 p N y (linear_recurrence_le_lem p s) hη) |>.and <| ev (tensor_liouville_le_lem_146 D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (tensor_liouville_le_lem_146 (w v • S.mvpoly_poly_weighted_homog_le_lem_2 v) (y v) hη)).exists
    have exact := (S' k).core_arithmetic_eq_lem_10490 p (bdd k) C (fun v => poly_coeff_mem_lem_8 ⊤ (O k) le_top (y v))
      (fun v core_arithmetic_eq_lem_15176 a => st' k _ (hy v core_arithmetic_eq_lem_15176 a)) ω w hw s
    simp only [h_step_hyp_4234, ← tensor_liouville_exists_lem_72, ← hN, ← hD] at exact
    have h₆ := (sum_eq_zero_lem_60 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O k) le_top (w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v)) _ (linear_recurrence_le_lem p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (CoreArithmeticNs298.core_arithmetic_ne_zero_lem_660 (poly_coeff_mem_lem_8 ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end PlacedTensorLiouville.MatrixLinearNs370
