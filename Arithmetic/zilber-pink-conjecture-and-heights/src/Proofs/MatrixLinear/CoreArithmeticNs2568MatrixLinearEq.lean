import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLe50
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section h_step_hyp_17638
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end h_step_hyp_17638
section h_step_hyp_10662
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end h_step_hyp_10662
section h_step_hyp_26606
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {x : IsPolynomialRingsEqPred490 n K} {π : ℤ → CoreArithmeticNs1920 n K}
end h_step_hyp_26606
section h_step_hyp_56940
variable {l : ℕ} [Fact l.Prime]
end h_step_hyp_56940
section h_step_hyp_1322
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {π : ℤ → CoreArithmeticNs1920 n ℚ_[l]}
end h_step_hyp_1322
section h_step_hyp_37760
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]
end h_step_hyp_37760
section h_step_hyp_18640
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {π : ℤ → CoreArithmeticNs1920 n ℚ_[l]}
end h_step_hyp_18640
section h_step_hyp_34640
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]
end h_step_hyp_34640
section h_step_hyp_5662
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {π : ℤ → CoreArithmeticNs1920 n ℚ_[l]}
end h_step_hyp_5662
section h_step_hyp_32028
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]
variable [CharZero K]
end h_step_hyp_32028
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1)))) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs)) i := artin_galois_eq_lem_7634 (b := (polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1))) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 ((IsLogSumLePred8 + (polynomialRingsDef_1176 + 1)) * MatrixLinearFramesNs + (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1)))) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i := artin_galois_eq_lem_7634 (b := (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1)) * MatrixLinearFramesNs + (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs + (matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + 1))) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i := artin_galois_eq_lem_7634 (b := matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs + (matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + 1)) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * MatrixLinearFramesNs + matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i := artin_galois_eq_lem_7634 (b := matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * MatrixLinearFramesNs + matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * MatrixLinearFramesNs + matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i := artin_galois_eq_lem_7634 (b := matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * MatrixLinearFramesNs + matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) le_rfl
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.CoreArithmeticNs2664} {i : ℕ} (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) [PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs)) i] :
    PureShimuraBounds.T.AbelianHeightsNs314 S (PureShimuraBounds.T.CoreArithmeticNs3798 (matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs)) i := artin_galois_eq_lem_7634 (b := matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs) le_rfl
theorem matrix_linear_eq_lem_7594 [PureShimuraBounds.T.Sc] (convexMeasureDef_422 : T.IsFinrankEqPred26) (fb : PureShimura.CoreArithmeticNs2568.T.IsFinrankExistsPred178) (zmodDef_266 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred586) (core_arithmetic_exists_lem_338 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisMemPred62 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := convexMeasureDef_422 c
  obtain ⟨polynomialRingsDef_1176, hCF⟩ := fb c
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_49010⟩ := zmodDef_266 c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨0, fun C _ => ⟨4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8 + matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg IsSumExistsPred28 hκ
  obtain ⟨T, h_step_hyp_26526⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, h_step_hyp_26526] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← h_step_hyp_26526]; exact d.tt.2.2
  have h_le_hyp_7066 : T ∈ G L ℚ_[l] := by rw [← h_step_hyp_26526, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, supp_coeff_le_of_mvpoly_poly_lem_80⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have h_step_hyp_7150 : ConvexMeasureSitesNs2 L (polynomialRingsDef_1212 l) c b := by rw [← supp_coeff_le_of_mvpoly_poly_lem_80]; exact d.ok.1
  have hb1 : 1 ≤ b := matrix_linear_le_lem_2060 L (polynomialRingsDef_1212 l) h_step_hyp_7150
  have polynomial_rings_eq_lem_496 : 0 ≤ b := zero_le_one.trans hb1
  have val_fld_1682 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.ideal_mem_of_mvpoly_poly_lem_26.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.sum_prop_of_coeff_lem
  have norm_le_lem_26 : 2 ≤ c := by have := h_step_hyp_7150.1; omega
  have hZc : MatrixLinearNs2588 L c d.x := matrix_linear_eq_lem_2788 hZ2 norm_le_lem_26
  have hxb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) b d.x := by rw [← supp_coeff_le_of_mvpoly_poly_lem_80]; exact d.IsMvpolyPolyCardExistsPred10.1 d.x (by simp)
  have h_step_hyp_20838 : ∀ j : ℤ, ∃ π : CoreArithmeticNs1920 n ℚ_[l], MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ IsLogSumLePred8) π ∧
      ∀ i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, h_step_hyp_9362, hπ⟩ := h_step_hyp_55322 n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150 d.x hZc hxb {j}
    refine ⟨π, h_step_hyp_9362, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π h_dvd_hyp_116 hπ using h_step_hyp_20838
  have hB0 : 0 ≤ b ^ IsLogSumLePred8 := pow_nonneg polynomial_rings_eq_lem_496 IsLogSumLePred8
  have hx0 : d.x ∈ wt L d.x 0 := by rw [matrix_linear_iff_lem_282, PureShimura.L.matrix_linear_eq_zero_lem_986]; simp
  have h_step_hyp_20156 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have h_eq_hyp_3174 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← h_step_hyp_20156]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h_step_hyp_54674 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.ideal_mem_of_mvpoly_poly_lem_26.2.2 d.x hex).1
  have h_step_hyp_45116 : d.e * T.1 = T.1 * d.e := matrix_linear_eq_lem_7420 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (matrix_linear_mem_lem_810 h_step_hyp_54674 hy)]
  have h_step_hyp_6908 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right h_step_hyp_45116).eq
  have h_mem_hyp_1408 : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have h_step_hyp_642 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_mem_hyp_1408).1
  obtain ⟨⟨schemes_curves_mem_lem_272, h_le_hyp_5810⟩, ⟨h_le_hyp_3308, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 h_mem_hyp_1408).2
  have h_cont_hyp_248 : (k : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have polynomial_rings_eq_lem_5740 : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 h_cont_hyp_248 _ (by simp)
  have h_step_hyp_60938 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right polynomial_rings_eq_lem_5740).eq
  have h_le_hyp_1824 : PureShimura.L.MatrixLinearNs2814 L k.1 := h_step_hyp_642.1.1
  have h_step_hyp_38764 : PureShimura.L.MatrixLinearNs2814 L (k⁻¹).1 := h_step_hyp_642.1.2
  have h_abs_hyp_2 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ prime_le_lem_74)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, IsSumExistsPred28]
  have h_step_hyp_13486 : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (matrix_linear_eq_lem_9780 polynomial_rings_eq_lem_5740 (matrix_linear_eq_lem_9780 h_step_hyp_45116 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨h_le_hyp_2576, -⟩, ⟨h_le_hyp_2326, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, h_mem_hyp_744⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have h_mem_hyp_500 : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← h_mem_hyp_744]; exact submodule_matrix_iff_lem_22 he
  have hVs : Lie.Sub L V := by rw [← h_mem_hyp_744]; exact matrix_linear_prop_lem_596 he fun a ha => (ty.ideal_mem_of_mvpoly_poly_lem_26.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← h_mem_hyp_744]; exact matrix_linear_eq_zero_lem_940 he fun a ha => (ty.ideal_mem_of_mvpoly_poly_lem_26.2.2 a ha).2
  have hxV : d.x ∈ V := (h_mem_hyp_500 _).2 hex
  by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : a ≤ (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β
  · have hs := matrix_linear_prop_lem_1280 hZ2 hπ hB0 h_dvd_hyp_116 hT schemes_curves_mem_lem_272 h_le_hyp_3308
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8) ≤
        (l : ℝ) ^ ((4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8 + matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) * β) := by
      rw [hz, ← supp_coeff_le_of_mvpoly_poly_lem_80, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ prime_le_lem_74 (by nlinarith [polynomial_rings_eq_of_mvpoly_poly_lem_560, Nat.zero_le (matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * β)])
    exact ⟨matrix_linear_eq_of_matrix_lem_192 hs.1 hle, matrix_linear_eq_of_matrix_lem_192 hs.2 hle⟩
  have hlg : (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β < a := not_le.1 polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ IsLogSumLePred8 * b ^ IsLogSumLePred8) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have h_ne_zero_hyp_1932 : b ^ polynomialRingsDef_1176 * (b ^ IsLogSumLePred8 * b ^ IsLogSumLePred8) = (l : ℝ) ^ ((polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β) := by
    rw [← supp_coeff_le_of_mvpoly_poly_lem_80, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ polynomialRingsDef_1176 * r < 1 := by
    have e1 : b ^ polynomialRingsDef_1176 * r = (l : ℝ) ^ ((polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← h_ne_zero_hyp_1932, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ val_fld_1682 hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have h_mem_hyp_844 : k.1 *ᵥ d.x ∈ V := (h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 polynomial_rings_eq_lem_5740 hex)
  have h_lt_hyp_1880 : MatrixLinearNs2588 L c (k.1 *ᵥ d.x) := matrix_linear_prop_lem_1656 h_le_hyp_1824 hZc
  have h_step_hyp_38366 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := h_le_hyp_5810.suppCoeffDef hxb (abs_nonneg _) polynomial_rings_eq_lem_496
    rw [sub_mulVec, one_mulVec] at h1
    exact matrix_le_lem_50 h1 (mul_le_of_le_one_left polynomial_rings_eq_lem_496 h_abs_hyp_2)
  have h_le_hyp_916 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [h_step_hyp_13486 _ (matrix_linear_eq_lem_9780 h_step_hyp_6908 ((h_mem_hyp_500 z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_le_hyp_12146 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 h_step_hyp_60938 ((h_mem_hyp_500 z).1 hz))
  have h_eq_hyp_40 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := matrix_linear_mem_lem_1878 h_step_hyp_38764 hz; rwa [h_eq_hyp_40] at this
  have h_step_hyp_47996 : ∀ i, MatrixLinearExpansionNs (polynomialRingsDef_1212 l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrank_le_of_submodule_lem_4 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 polynomial_rings_eq_lem_5740 ((h_mem_hyp_500 y).1 (Submodule.mem_inf.1 hy).1)), matrix_linear_mem_lem_1878 h_le_hyp_1824 (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := matrix_linear_prop_of_submodule_lem_114 hZ2 hπ hB0 h_dvd_hyp_116 hT h_le_hyp_2576 h_le_hyp_916 h_le_hyp_3308 h_le_hyp_12146 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150 V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc h_lt_hyp_1880 h_mem_hyp_844 h_step_hyp_38366 hρ h_step_hyp_47996
  have h_le_hyp_7696 : b ≤ b ^ (polynomialRingsDef_1176 + 1) := le_self_pow₀ hb1 (by omega)
  have h_lt_hyp_894 : 0 ≤ b ^ polynomialRingsDef_1176 * r := mul_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) hr0
  have h_step_hyp_53074 : b ^ polynomialRingsDef_1176 * r ≤ b ^ (polynomialRingsDef_1176 + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have h_le_hyp_1566 : MatrixLinearNs2588 L c (-d.x) := matrix_linear_eq_lem_694 hZc
  have h_step_hyp_36136 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) b (-d.x) := matrix_linear_eq_lem_11274 hxb
  have h_mem_hyp_4084 : -d.x ∈ V := V.neg_mem hxV
  have val_fld_4958 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ (polynomialRingsDef_1176 + 1)) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_le_hyp_7696) V d.x (b ^ polynomialRingsDef_1176 * r) hZc
    (matrix_le_lem_50 hxb h_le_hyp_7696) hVs hxV h_lt_hyp_894 h_step_hyp_53074).2
  obtain ⟨h_step_hyp_59390, combinatoricsGraphDef_132, h_step_hyp_29152, huV, h_step_hyp_57802, -⟩ := val_fld_4958 u hu
  obtain ⟨-, h_eventually_hyp_30, -, -, -, -⟩ := val_fld_4958 u⁻¹ h_step_hyp_29152
  rw [← pow_succ] at hu'
  have h_eq_hyp_5116 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ (polynomialRingsDef_1176 + 1)) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_le_hyp_7696) V (-d.x) (b ^ (polynomialRingsDef_1176 + 1)) h_le_hyp_1566
    (matrix_le_lem_50 h_step_hyp_36136 h_le_hyp_7696) hVs h_mem_hyp_4084 (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl).2
  obtain ⟨h_step_hyp_17828, h_step_hyp_38362, h_step_hyp_980, h_step_hyp_31034, -, -⟩ := h_eq_hyp_5116 u' hu'
  obtain ⟨-, h_step_hyp_14388, -, -, -, -⟩ := h_eq_hyp_5116 u'⁻¹ h_step_hyp_980
  have hu1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs)) u.1 := matrix_linear_eq_lem_5592 (matrix_linear_eq_of_matrix_lem_192 combinatoricsGraphDef_132 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_lt_hyp_1928 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs)) (u⁻¹).1 := matrix_linear_eq_lem_5592 (matrix_linear_eq_of_matrix_lem_192 h_eventually_hyp_30 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_step_hyp_16400 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1))) u'.1 :=
    matrix_linear_eq_lem_5592 (by rw [← matrix_linear_eq_lem_13984 b (polynomialRingsDef_1176 + 1) MatrixLinearFramesNs]; exact h_step_hyp_38362) (one_le_pow₀ hb1)
  have h_step_hyp_42146 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1))) (u'⁻¹).1 :=
    matrix_linear_eq_lem_5592 (by rw [← matrix_linear_eq_lem_13984 b (polynomialRingsDef_1176 + 1) MatrixLinearFramesNs]; exact h_step_hyp_14388) (one_le_pow₀ hb1)
  have core_arithmetic_exists_lem_758 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ 0) k.1 := by rw [pow_zero]; exact schemes_curves_mem_lem_272
  have h_le_hyp_568 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact h_le_hyp_3308
  obtain ⟨m, h_finrank_le_hyp_74⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have h_det_hyp_70 := (hCE n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150).1
  have h_le_hyp_11988 : m ∈ G L ℚ_[l] := by rw [h_finrank_le_hyp_74]; exact mul_mem (inv_mem (mul_mem (h_det_hyp_70 h_step_hyp_59390) (h_det_hyp_70 h_step_hyp_17828))) h_step_hyp_642
  have h_log_height_le_hyp_20 : PureShimura.L.MatrixLinearNs2814 L m.1 := h_le_hyp_11988.1.1
  have h_step_hyp_62116 : m.1 *ᵥ d.x = d.x := by
    rw [h_finrank_le_hyp_74, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (matrix_linear_eq_lem_7420 hZ2 fun i _ y hy => by
    have h_step_hyp_32508 : m.1 *ᵥ y ∈ wt L d.x i := by have := matrix_linear_mem_lem_488 h_log_height_le_hyp_20 hy; rwa [h_step_hyp_62116] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ h_step_hyp_32508, mulVec_smul])
  have hk' : k = u * u' * m := by rw [h_finrank_le_hyp_74, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [h_finrank_le_hyp_74]; group
  have hm1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs) m.1 := by
    rw [h_finrank_le_hyp_74, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_1226 hb1 (le_of_eq (by unfold matrixLinearDef_80; ring))
      (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_step_hyp_42146 h_lt_hyp_1928) core_arithmetic_exists_lem_758)
  have h_step_hyp_50500 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_1226 hb1 (le_of_eq (by unfold matrixLinearDef_80; ring))
      (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_le_hyp_568 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 hu1 h_step_hyp_16400))
  have h_mem_hyp_2946 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h_le_hyp_12146 _ (matrix_linear_mem_of_submodule_lem_28 huV (matrix_linear_mem_of_submodule_lem_28 h_step_hyp_31034 hy))
  have h_step_hyp_41356 := (hCE n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150).2.1
  have h_step_hyp_46658 : PureShimura.L.MatrixLinearNs2814 L (T⁻¹).1 := h_le_hyp_7066.1.2
  have h_step_hyp_63402 : ∀ (h : IsPolynomialRingsEqPred490 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 h_step_hyp_6908 ((h_mem_hyp_500 y).1 (Submodule.mem_inf.1 hy).1)),
      by have := matrix_linear_mem_lem_1878 h_step_hyp_46658 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have h_eq_hyp_516 : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, h_eq_hyp_3174]
  have hU' : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c V (-d.x) (b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) (T⁻¹ * u' * T) := by
    have := matrix_linear_prop_of_submodule_lem_110 (P := T⁻¹) (r' := b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) h_step_hyp_41356 h_step_hyp_46658 (by rw [neg_neg]; exact h_step_hyp_63402 d.x (-1) h_eq_hyp_3174)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact matrix_linear_prop_lem_260 hZ2 hπ hB0 h_dvd_hyp_116 hT
          (matrix_linear_le_lem_1916 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg polynomial_rings_eq_lem_496 _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have val_prod_le_lem_4 := matrix_linear_prop_lem_1950 hZ2 hπ hB0 h_dvd_hyp_116 hT
  have hU : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8 * (b ^ polynomialRingsDef_1176 * r)) (T⁻¹ * u * T) := by
    have := matrix_linear_prop_of_submodule_lem_110 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8 * (b ^ polynomialRingsDef_1176 * r)) h_step_hyp_41356 h_step_hyp_46658 (h_step_hyp_63402 (-d.x) (-1) h_eq_hyp_516)
      (fun y _ hyr => val_prod_le_lem_4.2.suppCoeffDef hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) h_lt_hyp_894) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1)) := le_self_pow₀ hb1 (by omega)
  have polynomial_rings_le_lem_644 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) (matrix_linear_le_lem_2136 h_step_hyp_7150 hb2) V (-d.x) (b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) h_le_hyp_1566
    (matrix_le_lem_50 h_step_hyp_36136 hb2) hVs h_mem_hyp_4084 (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl).2
  obtain ⟨-, h_mem_hyp_2702, h_step_hyp_52256, -, -, -⟩ := polynomial_rings_le_lem_644 _ hU'
  obtain ⟨-, h_step_hyp_39786, -, h_step_hyp_55564, -, -⟩ := polynomial_rings_le_lem_644 _ h_step_hyp_52256
  have hV1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u' * T).1 :=
    matrix_linear_eq_lem_5592 (by rw [matrixLinearDef_1154, ← matrix_linear_eq_lem_13984]; exact h_mem_hyp_2702) (one_le_pow₀ hb1)
  have hV1' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u' * T)⁻¹.1 :=
    matrix_linear_eq_lem_5592 (by rw [matrixLinearDef_1154, ← matrix_linear_eq_lem_13984]; exact h_step_hyp_39786) (one_le_pow₀ hb1)
  obtain ⟨IsMvpolyPolyLtPred22, h_deriv_hyp_20⟩ : ∃ IsMvpolyPolyLtPred22, IsMvpolyPolyLtPred22 = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) IsMvpolyPolyLtPred22 := by
    rw [h_deriv_hyp_20]; exact matrix_linear_prop_lem_968 polynomial_rings_eq_lem_496 h_step_hyp_50500 (matrix_linear_prop_lem_968 polynomial_rings_eq_lem_496 hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ IsMvpolyPolyLtPred22 = IsMvpolyPolyLtPred22 := (h_mem_hyp_500 _).1 (by rw [h_deriv_hyp_20]; exact h_mem_hyp_2946 _ (matrix_linear_mem_of_submodule_lem_28 h_step_hyp_55564 hxV))
  have h_mem_hyp_2146 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ IsMvpolyPolyLtPred22 := by
    rw [h_step_hyp_13486 IsMvpolyPolyLtPred22 hwV, h_deriv_hyp_20]
    conv_lhs => rw [h_mem_hyp_2146]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_step_hyp_29220 : b ≤ b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs := le_self_pow₀ hb1 (by unfold matrixLinearDef_192; positivity)
  have h_step_hyp_1764 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := h_le_hyp_2576.suppCoeffDef hwb zero_le_one (pow_nonneg polynomial_rings_eq_lem_496 _); rwa [one_mul] at this
  have h_ne_hyp_382 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    matrix_eq_lem_884 h_step_hyp_1764 (matrix_le_lem_50 hxb h_step_hyp_29220)
  have h_mem_hyp_120 : d.x ∈ lo L (-d.x) 0 := prime_norm_le_lem le_rfl (by simpa using matrix_linear_mem_lem_326 hx0)
  have h_eq_hyp_2634 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, h_eq_hyp_3174]; simp only [Units.val_mul, ← mulVec_mulVec, h_step_hyp_20156]
  have h_mem_hyp_1812 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [h_eq_hyp_2634]
    refine h_step_hyp_63402 (-d.x) (-1) h_eq_hyp_516 _ (Submodule.mem_inf.2 ⟨V.sub_mem (matrix_linear_mem_of_submodule_lem_28 huV hxV) hxV, ?_⟩)
    have := h_step_hyp_57802 0 d.x h_mem_hyp_120; rwa [zero_sub] at this
  have h_lt_hyp_20 := h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_step_hyp_29220) V d.x (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) hZc
    (matrix_le_lem_50 hxb h_step_hyp_29220) hVs hxV (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl
  obtain ⟨ũ, h_step_hyp_18730, h_step_hyp_8256⟩ := h_lt_hyp_20.1 _ h_mem_hyp_1812 h_ne_hyp_382
  rw [matrix_linear_eq_lem_13984] at h_step_hyp_18730
  have h_step_hyp_38566 : b ≤ b ^ matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs :=
    h_step_hyp_29220.trans (pow_le_pow_right₀ hb1 (by unfold matrixLinearDef_1442; exact Nat.le_add_left _ _))
  have h_le_hyp_8378 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_step_hyp_38566) V d.x (b ^ matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) hZc
    (matrix_le_lem_50 hxb h_step_hyp_38566) hVs hxV (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl).2
  obtain ⟨-, h_step_hyp_18940, h_step_hyp_30792, -, -, h_step_hyp_61942⟩ := h_le_hyp_8378 ũ h_step_hyp_18730
  obtain ⟨-, h_step_hyp_16100, -, -, -, -⟩ := h_le_hyp_8378 ũ⁻¹ h_step_hyp_30792
  have h_step_hyp_37652 : ũ = T⁻¹ * u * T := h_step_hyp_61942 _ _ hU (by rw [h_step_hyp_8256, add_sub_cancel])
  have h_step_hyp_31472 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u * T).1 :=
    matrix_linear_eq_lem_5592 (by rw [← h_step_hyp_37652, matrixLinearDef_520, ← matrix_linear_eq_lem_13984]; exact h_step_hyp_18940) (one_le_pow₀ hb1)
  have hUU' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u * T)⁻¹.1 :=
    matrix_linear_eq_lem_5592 (by rw [← h_step_hyp_37652, matrixLinearDef_520, ← matrix_linear_eq_lem_13984]; exact h_step_hyp_16100) (one_le_pow₀ hb1)
  have hfin : b ^ matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs ≤ (l : ℝ) ^ ((4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8 + matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) * β) := by
    rw [← supp_coeff_le_of_mvpoly_poly_lem_80, ← pow_mul]
    exact pow_le_pow_right₀ prime_le_lem_74 (by nlinarith [Nat.zero_le ((4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8) * β)])
  rw [heq]
  refine ⟨matrix_linear_eq_of_matrix_lem_192 ?_ hfin, matrix_linear_eq_of_matrix_lem_192 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_step_hyp_31472 hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_1226 hb1 (le_of_eq (by unfold matrixLinearDef_1278; ring)) (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_step_hyp_50500 hV1') hUU')
end PureShimura.CoreArithmeticNs2568
