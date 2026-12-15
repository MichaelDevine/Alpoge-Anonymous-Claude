module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ConvexMeasureNs1626ConvexMeasure134
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem sqrt_le_lem_62 (τ h : ℝ) : 0 ≤ artinGaloisDef_72 τ h := Real.sqrt_nonneg _

private theorem sqrt_le_lem_182 {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : artinGaloisDef_72 τ h ≤ artinGaloisDef_72 τ h' := by
  unfold artinGaloisDef_72
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem convex_measure_prop_lem_278 {y : ConvexMeasureNs1988 w Γ} {S Λ Λ' e e' : ℝ} (h : TensorLiouvilleNs16 y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    TensorLiouvilleNs16 y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := sqrt_le_lem_62 τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem convex_measure_prop_lem_1650 {f : Γ' → Γ} (hf : CoreArithmeticNs118 f) {y : ConvexMeasureNs1988 w Γ} {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e) :
    TensorLiouvilleNs16 (tensorLiouvilleDef_10 f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (convex_measure_eq_lem_5558 hf X hX) (convex_measure_eq_lem_5558 hf X' hX') τ h0 h1 ?_
  refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem convex_measure_prop_lem_1346 {y y' : ConvexMeasureNs1988 w Γ} {S Λ Λ' e e' : ℝ} (h : TensorLiouvilleNs16 y S Λ e) (h' : TensorLiouvilleNs16 y' S Λ' e') :
    TensorLiouvilleNs16 (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  linarith

theorem convex_measure_prop_lem_350 (c : ℝ≥0) {y : ConvexMeasureNs1988 w Γ} {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e) :
    TensorLiouvilleNs16 (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem convex_measure_prop_of_log_card_lem_44 (ρ : ℝ≥0) (φ : Γ → Θ) {y : ConvexMeasureNs1988 w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : TensorLiouvilleNs16 y S Λ e) : TensorLiouvilleNs16 (convex_measure_prop_lem_130 ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X' o)) ≤ _
  have hp : (card_abs_prod_le_lem fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : towerBound → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X' o)) ≤
      2 * artinGaloisDef_72 τ (Real.log (Fintype.card Θ)) := log_le_of_ncard_lem w.A.toConvexMeasureNs210 (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := sqrt_le_lem_182 (h := Real.log (Fintype.card Θ)) h0 hS
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem convex_measure_eq_lem_5460 (θ : ℝ≥0) {y : ConvexMeasureNs1988 w Γ} {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e) : TensorLiouvilleNs16 (card_prop_lem_8 θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (convex_measure_le_lem_2350 ((y.fix X hX).convex_measure_eq_lem_7594 hX.1) ((y.fix X' hX').convex_measure_eq_lem_7594 hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem convex_measure_prop_lem_1212 {Γ₁ Γ₂ : Type} {Z₁ : towerBound → Γ₁} {Z₂ : towerBound → Γ₂} {u : w.A.M.F}
    (h : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z₁ Z₂) u) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem convex_measure_eq_lem_7058 [Nonempty Φ] {y : ConvexMeasureNs1988 w (Γ × Φ)} {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e) : TensorLiouvilleNs16 (push y) S Λ e := by
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  obtain ⟨U, hU, hind⟩ := sum_eq_zero_of_submodule_card_lem Φ (hX.1.mvpoly_poly_eq_lem_28 hX'.1)
  have hiX : Indep X U := (hind.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 U) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X X')).symm
  have h_step_hyp_56970 : Indep X' U := (hind.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 U) (CombinatoricsGraphNs104.inj_eq_lem_156 X X')).symm
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hiX⟩
  have h_step_hyp_9404 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X' U) := convex_measure_iff_lem_102.2 ⟨hX', hU, h_step_hyp_56970⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * artinGaloisDef_72 τ S
  rw [matrix_linear_eq_lem_12342 y X U h_le_hyp_10292, matrix_linear_eq_lem_12342 y X' U h_step_hyp_9404]
  have hf : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U X) (y.Y (mvpoly_poly_eq_lem_28 X U)) := convex_measure_prop_lem_1212 (y.fix _ h_le_hyp_10292)
  have hf' : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U X') (y.Y (mvpoly_poly_eq_lem_28 X' U)) := convex_measure_prop_lem_1212 (y.fix _ h_step_hyp_9404)
  rw [← ConvexMeasureNs1908.convex_measure_eq_lem_3882 (W := w.A.toConvexMeasureNs210) hind (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X X') hf,
    ← ConvexMeasureNs1908.convex_measure_eq_lem_3882 (W := w.A.toConvexMeasureNs210) hind (CombinatoricsGraphNs104.inj_eq_lem_156 X X') hf']
  refine (ConvexMeasureNs1908.convex_measure_le_lem_992 _ _ _).trans (h _ _ h_le_hyp_10292 h_step_hyp_9404 τ h_le_hyp_8702 hτ1 ?_)
  refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [mvpoly_poly_eq_lem_28, hx]

private theorem convex_measure_le_lem_4260 {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have r1 : dist ((t • u).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • u).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u')) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • u').convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem] at c
  have h4 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u)) ((t • u).convex_measure_le_lem_8 (R : ℝ≥0)) ((t • u').convex_measure_le_lem_8 (R : ℝ≥0))
    (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u'))
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • u)) ((t • u).convex_measure_le_lem_8 (R : ℝ≥0))]

theorem convex_measure_prop_of_inj_lem_20 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → ConvexMeasureNs1988 w Γ} {S Λ e : ℝ} (h : ∀ v, TensorLiouvilleNs16 (z v) S Λ e) :
    TensorLiouvilleNs16 (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := matrix_linear_exists_lem_288.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * artinGaloisDef_72 τ S with hE
  have hip : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := convex_measure_le_lem_4260 (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ h_le_hyp_8702 hτ1 hpr) t.2
    linarith
  have h_step_hyp_26934 := PlacedTensorLiouville.ConvexMeasureNs2026.sum_le_lem_754 (injDef_34 hν t R z X) (injDef_34 hν t R z X') rfl _ polynomial_rings_eq_lem_1442
  have hsum : ∑ v, dist ((injDef_34 hν t R z X).z v) ((injDef_34 hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (injDef_54 hν pt t R z X) (injDef_54 hν pt t R z X') ≤ e + 2 / t + Λ * artinGaloisDef_72 τ S
  unfold injDef_54
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hc := FilteredRingGrading.abs_le_lem_1176 hm ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((injDef_34 hν t R z X').matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254
        ((injDef_34 hν t R z X').matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (h_step_hyp_26934.trans hsum)) core_arithmetic_eq_lem_17526
    _ = e + 2 / t + Λ * artinGaloisDef_72 τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section MatrixLinearNs726

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem convex_measure_prop_of_log_prod_lem_10 (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : TensorLiouvilleNs16 (core_arithmetic_prop_of_inj_lem ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) (hX.1.mvpoly_poly_eq_lem_28 hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : towerBound → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : MatrixLinearNs1134 B ∧ Indep B (mvpoly_poly_eq_lem_28 X X') :=
    Indep.wittSubspaceDef_454 hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : towerBound → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : MatrixLinearNs1134 A₂ ∧ Indep A₂ (mvpoly_poly_eq_lem_28 X X') :=
    Indep.wittSubspaceDef_454 hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₁) :=
    convex_measure_iff_lem_102.2 ⟨hX, hA, (hind.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X X')).symm⟩
  have h_step_hyp_7520 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X' A₂) :=
    convex_measure_iff_lem_102.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 X X')).symm⟩
  show dist ((push (IsZmodZmodPropPred32 ρ q' y)).Y X) ((push (IsZmodZmodPropPred32 ρ q' y)).Y X') ≤ 0 + 2 * ρ * artinGaloisDef_72 τ S
  rw [matrix_linear_eq_lem_12342 _ X A₁ h_step_hyp_31534, matrix_linear_eq_lem_12342 _ X' A₂ h_step_hyp_7520]
  have hf := convex_measure_prop_lem_1212 ((IsZmodZmodPropPred32 ρ q' y).fix _ h_step_hyp_31534)
  have hf' := convex_measure_prop_lem_1212 ((IsZmodZmodPropPred32 ρ q' y).fix _ h_step_hyp_7520)
  rw [← ConvexMeasureNs1908.convex_measure_eq_lem_3882 (W := w.A.toConvexMeasureNs210) hind (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X X') hf,
    ← ConvexMeasureNs1908.convex_measure_eq_lem_3882 (W := w.A.toConvexMeasureNs210) hA₂.2 (CombinatoricsGraphNs104.inj_eq_lem_156 X X') hf']
  refine (ConvexMeasureNs1908.convex_measure_le_lem_992 _ _ _).trans ?_
  have h_step_hyp_48096 : (fun o => IsZmodZmodEqPred20 (A₂ o) (X' o)) = fun o => IsZmodZmodEqPred20 (A₁ o) (X o) := by
    funext o α
    simp only [IsZmodZmodEqPred20, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => IsZmodZmodEqPred20 (A₁ o) (X o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A₁ o)
      (y.Y (fun o => IsZmodZmodEqPred20 (A₂ o) (X' o)) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A₂ o) ≤ _
  rw [h_step_hyp_48096]
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : towerBound → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have h_ne_hyp_448 : (card_abs_prod_le_lem fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := AnalyticZeroFree.log_le_of_ncard_lem w.A.toConvexMeasureNs210 hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) h_le_hyp_8702 hτ1 h_ne_hyp_448
  rw [hcard] at hF
  have hk := sqrt_le_lem_182 (h := Real.log (∏ α, (q α : ℝ))) h_le_hyp_8702 hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A₁ o) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A₂ o)
      ≤ ρ * (2 * artinGaloisDef_72 τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * artinGaloisDef_72 τ S) := by gcongr
    _ = 0 + 2 * ρ * artinGaloisDef_72 τ S := by ring

theorem sum_zmod_eq_of_log_lem (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => IsZmodZmodEqPred20 a d) (core_arithmetic_prop_of_inj_lem ρ q' y)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ : ConvexMeasureNs1988 w (ZMod (q'' α))))
      (2 * ρ * artinGaloisDef_72 (∑ α, (q'' α : ℝ) / q' α) S) :=
  ConvexMeasureNs1626.sum_zmod_eq_of_log_prod_lem ρ y hS

end MatrixLinearNs726

end PolynomialRingsNs52

end ArtinDedekindLSeries
