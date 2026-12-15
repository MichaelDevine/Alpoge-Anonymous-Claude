import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs2522
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex Filter Topology
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 polynomial_rings_mem_lem_578 schemesCurvesDef_654 matrix_eq_lem_372 det_norm_ne_zero_lem mvpoly_poly_coeff_le_lem_62 matrix_linear_le_lem_14 core_arithmetic_eq_lem_248)
open Z.CoreArithmeticNs3500 (polynomial_rings_eq_lem_90)
section h_step_hyp_310
variable {D : PolynomialRingsNs280} {x y z : IsPolynomialRingsEqPred490 D.n ℝ} {c k : ℕ} {γ : matrixLinearDef_768 D.n} {ι : Type}
theorem core_arithmetic_eq_lem_21454 (h : MatrixLinearNs2906) : IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 17)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) SumStruct108 := fun n => (h n).core_arithmetic_eq_lem_240 fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred sep log_eventually_lem_8 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, matrix_linear_eq_zero_lem_398]))]
  refine a.2 D l δ R k _ x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred fun y m => ?_
  obtain ⟨i, polynomial_rings_eq_lem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, log_eventually_lem_8 i polynomial_rings_eq_lem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
attribute [local irreducible] rho derivDef_10 CombinatoricsGraphNs1064.matrixMatrixDef_4 PolynomialRingsNs280.detDef_26
variable (cn : IsDiffAbsExistsPred) (norm_le_lem_256 : ArtinGaloisStruct496)
include cn
include norm_le_lem_256
end h_step_hyp_310
set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_13446 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsMatrixLinearEqPred1070 := fun norm_le_lem_256 nu ta core_arithmetic_eq_lem_10620 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := core_arithmetic_eq_lem_21454 ta n
  obtain ⟨cont_deriv_norm_eq_lem_4, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hK
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hA
  refine ⟨4 * cont_deriv_norm_eq_lem_4 + A + K, fun D X hn hs hX Z k y b ℓ mvpolyPolyDef_720 hk hb hl => ?_⟩
  have hy : y ∈ D.X := mvpolyPolyDef_720.1
  have N : MatrixLinearNs2522 c₀ D := fun x a y b => let ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, _⟩ := nu D hn x a y b
    ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ((norm_le_lem_256 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ cont_deriv_norm_eq_lem_4 := ⟨_, rfl⟩
  rw [← hW] at hk
  have CoreArithmeticNs3740 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have MatrixLinearNs650 : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have matrix_linear_exists_lem_1216 : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have polynomial_rings_eq_lem_3802 : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * cont_deriv_norm_eq_lem_4) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left CoreArithmeticNs3740 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * cont_deriv_norm_eq_lem_4) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * cont_deriv_norm_eq_lem_4 + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have h_le_hyp_7062 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_hyp_10126 : c₂ ≤ k := by omega
  have h_le_hyp_3714 : c₀ * c₂ * 2 ≤ k := by omega
  have h_le_hyp_13790 : c₀ ≤ k := by omega
  have linear_recurrence_eq_lem_486 : 1 ≤ k := by omega
  have matrix_exists_lem_38 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨SchemesCurvesNs116, h_le_hyp_5486⟩ : ∃ SchemesCurvesNs116 : ℝ, SchemesCurvesNs116 = ((X : ℝ) + Z + 2) ^ cont_deriv_norm_eq_lem_4 := ⟨_, rfl⟩
  have h_eq_hyp_5480 : (T : ℝ) = SchemesCurvesNs116 := by rw [h_le_hyp_5486, hT, hW]; push_cast; ring
  have MatrixLinearNs1262 : 0 < SchemesCurvesNs116 := h_eq_hyp_5480 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have h_le_hyp_8140 : 1 ≤ SchemesCurvesNs116 := h_eq_hyp_5480 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = SchemesCurvesNs116⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 MatrixLinearNs1262
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ h_le_hyp_8140
  have coeff_exists_lem_42 : (1 : ℝ) ≤ k := by exact_mod_cast linear_recurrence_eq_lem_486
  have det_le_lem_16 : 1 ≤ (k : ℝ) * δ := by
    have : SchemesCurvesNs116 ≤ k := h_eq_hyp_5480 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ MatrixLinearNs1262, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ det_le_lem_16 (by positivity)]) _
  have matrix_sum_eq_zero_lem_18 : ∀ γ : matrixLinearDef_768 D.n, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → γ ≠ 1 → δ ≤ derivDef_10 D y (arithmeticAction γ y) := fun γ m ne => by
    have := ((core_arithmetic_eq_lem_10620 D X hn hs hX 3 Z y mvpolyPolyDef_720).2 γ m ne (dvd_refl 3)).1
    rw [← h_le_hyp_5486] at this
    refine le_of_mul_le_mul_left ?_ MatrixLinearNs1262
    rw [hδ, mul_inv_cancel₀ MatrixLinearNs1262.ne']
    exact this
  have combinatorics_graph_eq_zero_of_sum_lem_20 : ∀ γ γ' : D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ γ' → δ ≤ derivDef_10 D (arithmeticAction γ.1⁻¹ y) (arithmeticAction γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← matrix_linear_eq_lem_6652 cn (polynomial_rings_eq_lem_90 γ.2), ← core_arithmetic_eq_lem_24950, ← core_arithmetic_eq_lem_24950, mul_inv_cancel, core_arithmetic_eq_lem_248]
    exact matrix_sum_eq_zero_lem_18 _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have MatrixLinearNs1090 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.core_arithmetic_eq_of_matrix_lem_476 3)) (x : IsPolynomialRingsEqPred490 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ derivDef_10 D x (arithmeticAction γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(rho D x (arithmeticAction γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx abelianHeightsDef_526 IsNormNormLePred log_eventually_lem_8 => ta D hn (D.core_arithmetic_eq_of_matrix_lem_476 3) (fun γ => arithmeticAction γ.1⁻¹ y) δ R k' s x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred
      (fun γ => ⟨polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (inv_mem γ.2)) hy, fun γ' ne => combinatorics_graph_eq_zero_of_sum_lem_20 γ γ' ne⟩) log_eventually_lem_8
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, core_arithmetic_eq_lem_23628, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (core_arithmetic_eq_lem_23628.trans ?_))
    calc (c₀ : ℝ) * min 1 (derivDef_10 D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have h_norm_le_hyp_52 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.IsNormAbsExistsPred8 := ⟨((norm_le_lem_256 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact h_norm_le_hyp_52 x hx⟩
  have matrix_linear_le_lem_2338 : Summable fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => √(rho D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      MatrixLinearNs1090 0 (c₂ * 2) s _ mvpoly_poly_coeff_le_lem_62 le_rfl (by omega) fun _ _ => matrix_linear_le_lem_446 mvpoly_poly_coeff_le_lem_62
  have convexMeasureDef_464 : ∀ x ∈ D.X, 0 < √(matrixMatrixDef_4 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have mkPlacedTensor : ∀ x ∈ D.X, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ‖ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x‖ * √(matrixMatrixDef_4 D x ^ k) ≤
      (1 + c₀) * √(rho D x (arithmeticAction γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (norm_ne_zero_lem_10 cn norm_le_lem_256 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (h_norm_le_hyp_52 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 γ.2) hx)) (Real.sqrt_nonneg _)
  have matrixLinearDef_1608 : ∀ x ∈ D.X, Summable fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      MatrixLinearNs1090 0 k s x hx le_rfl h_le_hyp_10126 fun _ _ => matrix_linear_le_lem_446 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(matrixMatrixDef_4 D x ^ k)))
      fun γ => (le_div_iff₀ (convexMeasureDef_464 x hx)).2 (mkPlacedTensor x hx γ)
  refine ⟨fun x => ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x,
    matrix_linear_prop_of_norm_sum_lem_2 cn norm_le_lem_256 matrix_linear_le_lem_368 N p0 le_rfl hy (e := c₂) h_le_hyp_3714 matrix_linear_le_lem_2338 hψ h_norm_le_hyp_52, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (matrixLinearDef_1608 x hx).hasSum.mul_right (√(matrixMatrixDef_4 D x ^ k) : ℂ)
    have := norm_le_of_has_sum_lem_8 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact mkPlacedTensor x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (MatrixLinearNs1090 0 k s x hx le_rfl h_le_hyp_10126 fun _ _ => matrix_linear_le_lem_446 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * cont_deriv_norm_eq_lem_4 + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * cont_deriv_norm_eq_lem_4 + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_le_hyp_12924 : derivDef_10 D y x ≤ 1 / k ^ 2 := matrix_linear_le_lem_482.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have IsCoreArithmeticLePred110 : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have linear_recurrence_eq_lem_844 : 4 * SchemesCurvesNs116 ≤ (k : ℝ) := by rw [← h_eq_hyp_5480]; exact_mod_cast matrix_exists_lem_38
      rw [hδ, show SchemesCurvesNs116⁻¹ / 4 = 1 / (4 * SchemesCurvesNs116) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_le_hyp_13900 : derivDef_10 D y x ≤ 1 := h_le_hyp_12924.trans (IsCoreArithmeticLePred110.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have MatrixLinearNs1918 : 0 ≤ R := hR ▸ by positivity
    have log_eventually_lem_8 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ 1 → R ≤ derivDef_10 D x (arithmeticAction γ.1⁻¹ y) := fun γ ne => by
      have a := matrix_sum_eq_zero_lem_18 _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : derivDef_10 D y (arithmeticAction γ.1⁻¹ y) ≤ 2 * derivDef_10 D y x + 2 * (2 ^ c₀ * derivDef_10 D x (arithmeticAction γ.1⁻¹ y)) := N.artin_galois_mem_lem_968 hy hx h_le_hyp_13900
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.detDef_26 (tensorKronecker D y) x ^ k / (√(matrixMatrixDef_4 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have ConvexMeasureNs1902 := ((norm_le_lem_256 D y hy).2.2.1 x hx).2.1
    have s0 : (√(matrixMatrixDef_4 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (convexMeasureDef_464 y hy).ne'
    have h1 : normDef_22 k y 1 x * G = 1 := by
      rw [hG, normDef_22, show IsAbsPropPred2 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have mvpolyPolySuppDef_90 : ‖G‖ * √(rho D x y ^ k) = √(matrixMatrixDef_4 D x ^ k) := by
      have t1 := (norm_ne_zero_lem_10 (k := k) cn norm_le_lem_256 (one_mem (D.core_arithmetic_eq_of_matrix_lem_476 3)) hx hy).2
      rw [inv_one, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ rho D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have witt_subspace_eq_lem_336 : 0 ≤ derivDef_10 D y x := matrix_linear_le_lem_446 hy
      have core_arithmetic_exists_lem_182 : (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have matrix_linear_ne_zero_lem_334 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_13790) (by positivity)
      have e1 : (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ 3 := core_arithmetic_exists_lem_182.trans (exp_le_lem_532 (by positivity) matrix_linear_ne_zero_lem_334)
      have abelianHeightsDef_526 : 0 ≤ rho D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ rho D x y ^ k * (1 + derivDef_10 D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have matrix_linear_eq_lem_9940 : rho D x y ^ k * (1 + derivDef_10 D y x) ^ (c₀ * k) ≤ rho D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 abelianHeightsDef_526
      linarith
    have sr : 1 / 2 ≤ √(rho D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ‖ψ (arithmeticAction γ.1 x) * normDef_22 k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(rho D x (arithmeticAction γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact matrix_linear_le_lem_1072 (norm_nonneg _) (norm_nonneg _) sr (by rw [mvpolyPolySuppDef_90]; exact mkPlacedTensor x hx γ)
    have h := (matrixLinearDef_1608 x hx).hasSum.mul_right G
    have t1 : ψ (arithmeticAction (1 : D.core_arithmetic_eq_of_matrix_lem_476 3).1 x) * normDef_22 k y (1 : D.core_arithmetic_eq_of_matrix_lem_476 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, core_arithmetic_eq_lem_248, mul_assoc, h1, mul_one]
    have key := norm_le_of_has_sum_lem_8 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.core_arithmetic_eq_of_matrix_lem_476 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((MatrixLinearNs1090 R k (s.erase 1) x hx MatrixLinearNs1918 h_le_hyp_10126 fun γ m => log_eventually_lem_8 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have PolynomialRingsNs1990 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := matrix_linear_le_lem_766 K V k K1 PolynomialRingsNs1990 (le_of_eq_of_le (by rw [hA, hV]; ring) polynomial_rings_eq_lem_3802)
    have h_step_hyp_47184 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact matrix_linear_eq_lem_7158 SchemesCurvesNs116 T c₀ c₂ h_eq_hyp_5480 MatrixLinearNs1262 p2
    have IsMvpolyPolyTotDegEqZeroPred2 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact matrix_linear_le_lem_652 K V k c₀ c₂ R h_step_hyp_47184 IsMvpolyPolyTotDegEqZeroPred2 ar linear_recurrence_eq_lem_486
end PureShimura.CoreArithmeticNs3740
