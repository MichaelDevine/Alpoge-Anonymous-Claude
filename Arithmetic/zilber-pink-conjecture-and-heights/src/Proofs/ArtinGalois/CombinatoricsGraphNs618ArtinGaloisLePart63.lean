module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart35
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart64
import Proofs.ArtinGalois.CombinatoricsGraphNs618Abs476
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart22
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart26
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs712

theorem artin_galois_le_lem_1506 {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have core_arithmetic_eq_lem_23628 : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have h_dvd_hyp_98 : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem matrix_linear_prop_of_poly_inj_lem {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ val_fld_5822
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ val_fld_5822 hk))

end ArtinGaloisNs712

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2016

theorem artin_galois_eq_lem_1640 [NeZero w.m0] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : CoreArithmeticNs3364}
    (hT : s.T = D.val_fld_3164.T) (J : ∀ α, w.PolynomialRingsNs1196 s (D.M α) (fun τ' => (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594))
    (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) (hX : MatrixLinearNs1134 (fun o i => X i o)) :
    ConvexMeasureConeNs14 (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => D.artinGaloisDef_352 X i o)) ∧ (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => D.artinGaloisDef_352 X i o)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun o i => X i o) (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => D.artinGaloisDef_352 X i o)) ∧
      norm_integral_eq_of_measurable_lem (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X)) ^ 2 + H (fun o i => D.artinGaloisDef_352 X i o) ≤ D.val_fld_3164.T ^ 9 - D.val_fld_3164.T ^ 8 := by
  classical
  have h_step_hyp_38152 : ∀ i, MatrixLinearNs1134 (X i) := (convex_measure_iff_lem_316.mp hX).1
  have h_mem_hyp_18 : ∀ α, sumDef_204 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.prop_fld_952 α]
    simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, MatrixLinearNs1134 (artinGaloisDef_1618 D X i) := fun i =>
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (core_arithmetic_eq_lem_24992 (h_mem_hyp_18 i.1) (D.prop_fld_516 i.1) (h_step_hyp_38152 i))
  have h_step_hyp_57714 : ∀ i : κ × Fin D.N, IsConvexMeasureEqPred184 (artinGaloisDef_1618 D X i) (fun o i => X i o) := fun i o o' h => by
    show zmodDef_256 w.m0 (D.M i.1) (X i o) = zmodDef_256 w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_step_hyp_1778 : IsConvexMeasureEqPred184 (fun o i => D.artinGaloisDef_352 X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_step_hyp_52088 : Loc (fun o i => D.artinGaloisDef_352 X i o) := hX.1.convex_measure_eq_lem_7476 h_step_hyp_1778
  have hk' : ∀ i : κ × Fin D.N, ConvexMeasureConeNs2 (artinGaloisDef_1618 D X i) (w.mvpoly_poly_matrix_eq_lem_62 (J i.1) (artinGaloisDef_1618 D X i)) ∧ ConvexMeasureConeNs14 (w.mvpoly_poly_matrix_eq_lem_62 (J i.1) (artinGaloisDef_1618 D X i)) :=
    fun i => (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs (artinGaloisDef_1618 D X i)).core_arithmetic_prop_lem_1546 fun τ' _ =>
      ⟨(CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_eq_lem_1910 w (J i.1 τ').toArtinGaloisNs814).eqv.polynomial_rings_exists_lem (hmid i),
        (CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_eq_lem_1910 w (J i.1 τ').toArtinGaloisNs814).coreArithmeticDef_824 _ (hmid i)⟩
  have hY : w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X) ∈ absDef_476 w.toConvexMeasureReductionNs (fun o i => X i o) :=
    (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs (fun o i => X i o)).core_arithmetic_prop_lem_1546 fun i _ => ⟨(hk' i).1.mono (h_step_hyp_57714 i), (hk' i).2⟩
  have hR : IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => D.artinGaloisDef_352 X i o) ∈ absDef_476 w.toConvexMeasureReductionNs (fun o i => X i o) :=
    ⟨(convex_measure_eq_lem_6708 h_step_hyp_52088).mono h_step_hyp_1778, convex_measure_eq_lem_3042 h_step_hyp_52088⟩
  have hS := (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.integrable_integral_eq_of_tendsto_lem, hS.1, ?_⟩
  set T : ℝ := D.sc.T with h_step_hyp_60652
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := D.sc.artin_galois_le_lem_1846
  have h_mem_hyp_2734 : D.val_fld_3164.T = T ^ k := D.val_fld_4912.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have h_le_hyp_12744 : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.finrank_card_le_lem_2]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.finrank_card_le_lem_2]; exact Module.finrank_pos
    exact_mod_cast this
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := hD1.trans w.finrank_card_le_lem_22
  have h_step_hyp_60940 : d ≤ T := by
    rw [h_le_hyp_12744]
    exact w.finrank_card_le_lem_22.trans ((le_self_pow₀ h_ne_hyp_148 (by norm_num)).trans D.exp_eventually_lem_18.2.2.2)
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by rw [h_le_hyp_12744]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := Nat.cast_nonneg _
  have h_eq_hyp_76 : A ≤ T ^ k := by
    refine ArtinGaloisNs712.matrix_linear_prop_of_poly_inj_lem (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.exp_le_lem_612
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have h_le_hyp_1732 : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.val_fld_3164.T with hx
  have h_le_hyp_1736 : (100 : ℝ) ≤ x := D.val_fld_3164.artin_galois_le_lem_1846
  have h_sum_hyp_338 : s.T = x := hT
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X)) ≤ A * (d * (2 * √x)) := by
    unfold CombinatoricsGraphNs232.artinGaloisDef_958
    refine (ArtinGaloisNs3054.sum_le_lem_1500 w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ArtinGaloisNs848.card_le_lem_200 w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_sum_hyp_338]
  have hsq : norm_integral_eq_of_measurable_lem (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := convex_measure_eq_zero_lem_728 (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X))
    have h1 : norm_integral_eq_of_measurable_lem (w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 h_le_hyp_15186 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [h_mem_hyp_2734]; exact h_eq_hyp_76
    have hdx : d ≤ x := by rw [h_mem_hyp_2734]; exact h_step_hyp_60940.trans h_le_hyp_1732
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ h_ne_zero_hyp_1368 hAx 2) (pow_le_pow_left₀ core_arithmetic_exists_lem_828 hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.CoreArithmeticNs706 α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.CoreArithmeticNs706 α) ≤ matrix_linear_exists_lem_1364 ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.CoreArithmeticNs706 α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [ArtinGaloisNs2172.CoreArithmeticNs706, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have h_step_hyp_45578 : matrix_linear_exists_lem_1364 = w.m0 * D.M α * D.v₁ * D.v' α := (D.prop_fld_516 α).trans (by rw [h_mem_hyp_18 α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = matrix_linear_exists_lem_1364 := h_step_hyp_45578.symm
    have hpos : (0 : ℝ) < Fintype.card (D.CoreArithmeticNs706 α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.CoreArithmeticNs706 α)) ≤ Real.log ((matrix_linear_exists_lem_1364 : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 := by rw [Real.log_pow]
      _ ≤ D.z := D.val_fld_4556
  have hH : H (fun o i => D.artinGaloisDef_352 X i o) ≤ A * T := by
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 h_step_hyp_52088).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.CoreArithmeticNs706 i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.core_arithmetic_le_lem_4808
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_hyp_49376 : H (fun o i => D.artinGaloisDef_352 X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [h_mem_hyp_2734]; exact h_eq_hyp_76
    have h_step_hyp_20156 : T ≤ x := by rw [h_mem_hyp_2734]; exact h_le_hyp_1732
    rw [pow_two]
    exact mul_le_mul hAx h_step_hyp_20156 (by linarith) (by linarith)
  exact ArtinGaloisNs712.artin_galois_le_lem_1506 h_le_hyp_1736 hsq h_step_hyp_49376

end ArtinGaloisNs2016
end AnalyticZeroFree.Field.Quantitative
