import Proofs.WittSubspace.WittSubspaceNs66RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceNs38InputWittMvpolyPred6

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Height
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : PolynomialRingsNs1488 g P) (hg : g ≤ g') : PolynomialRingsNs1488 g' P :=
  ⟨h.1.trans hg, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 j) hg⟩

private theorem witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : CombinatoricsGraphNs30 γ ι ζ φ} (h : PolynomialRingsNs1084 g 𝒜)
    (hg : g ≤ g') : PolynomialRingsNs1084 g' 𝒜 :=
  ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h.1 hg, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.1 hg, fun f i => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.1 f i) hg,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.2 f) hg⟩

section IsArtinGaloisLePred26
variable {M x y i j : ℕ}
private theorem convex_measure_le_lem_3190 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem witt_subspace_le_lem_1232 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end IsArtinGaloisLePred26

section WittSubspaceNs138
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem abelian_heights_le_lem_8 (hG : WittSubspaceNs1180 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_le_hyp_11280 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_le_hyp_11280)
    _ ≤ G b := hG.2 b

private theorem core_arithmetic_le_lem_6282 (hG : WittSubspaceNs1180 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact abelian_heights_le_lem_8 hG hE hx

private theorem polynomial_rings_prop_lem_456 (hG : WittSubspaceNs1180 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => core_arithmetic_le_lem_6282 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem core_arithmetic_le_lem_1820 (hG : WittSubspaceNs1180 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem witt_subspace_le_lem_906 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem core_arithmetic_le_lem_2978 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end WittSubspaceNs138

private theorem core_arithmetic_le_lem_6780 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G')
    {s n k d h_step_hyp_18350 polynomialRingsDef_692 matrix_linear_mem_lem_962 Hc g1 MatrixLinearNs1586 h_step_hyp_1028 km coreArithmeticDef_2204 : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_lt_hyp_1422 : h_step_hyp_18350 ≤ s)
    (hsa : polynomialRingsDef_692 = s + a) (h_step_hyp_2866 : matrix_linear_mem_lem_962 = s + n * k)
    (h_ne_zero_hyp_124 : Hc = Arithmetic2.WittSubspaceNs64.WittSubspaceNs38.IsMvpolyPolyLePred80 G polynomialRingsDef_692) (hg1 : g1 = Hc + polynomialRingsDef_692 + n * k)
    (h_eq_hyp_1912 : MatrixLinearNs1586 ≤ G g1) (h_exists_hyp_126 : h_step_hyp_1028 = G matrix_linear_mem_lem_962 + polynomialRingsDef_692)
    (artin_galois_eq_lem_8704 : km = G h_step_hyp_1028 + MatrixLinearNs1586 + 2 * d * polynomialRingsDef_692 * polynomialRingsDef_692 + d * polynomialRingsDef_692 + 2 * polynomialRingsDef_692 + k + 1)
    (hg3 : coreArithmeticDef_2204 = km + G matrix_linear_mem_lem_962 + 8 * (polynomialRingsDef_692 * polynomialRingsDef_692) + 8 * polynomialRingsDef_692 + 8) :
    G coreArithmeticDef_2204 + (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * s) ≤ G' s := by
  have hG : WittSubspaceNs1180 a G := hS.1
  have mono := polynomial_rings_prop_lem_456 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have core_arithmetic_exists_lem_758 : k ≤ G^[0] s := hk
  have h_le_hyp_9234 : polynomialRingsDef_692 ≤ G^[1] s := by
    rw [hsa]
    exact core_arithmetic_le_lem_6282 hG 0 (by norm_num)
      (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 hs0) (core_arithmetic_le_lem_2978 le_rfl))
  have h_le_hyp_2586 : matrix_linear_mem_lem_962 ≤ G^[1] s := by
    rw [h_step_hyp_2866]
    exact core_arithmetic_le_lem_6282 hG 0 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 hs0)
      (witt_subspace_le_lem_1232 (core_arithmetic_le_lem_2978 hn) (witt_subspace_le_lem_906 core_arithmetic_exists_lem_758)))
  have h_step_hyp_13678 : G matrix_linear_mem_lem_962 ≤ G^[2] s := core_arithmetic_le_lem_1820 hG h_le_hyp_2586
  have h_step_hyp_20396 : G polynomialRingsDef_692 ≤ G^[2] s := core_arithmetic_le_lem_1820 hG h_le_hyp_9234
  have h_le_hyp_11324 : polynomialRingsDef_692 ≤ G^[2] s := h_le_hyp_9234.trans (mono (by norm_num))
  have core_arithmetic_eq_lem_1694 : k ≤ G^[2] s := core_arithmetic_exists_lem_758.trans (mono (by norm_num))
  have SchemesCurvesNs650 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := witt_subspace_le_lem_906 (a := a) h_le_hyp_11324
  have mvpoly_poly_eq_lem_222 := witt_subspace_le_lem_906 (a := a) h_step_hyp_20396
  have core_arithmetic_exists_lem_182 := convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 p1 pS) (witt_subspace_le_lem_1232 pS pS)
  have matrix_linear_ne_zero_lem_334 := witt_subspace_le_lem_1232 mvpoly_poly_eq_lem_222 core_arithmetic_exists_lem_182
  have core_arithmetic_exists_lem_1208 := convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 p1 matrix_linear_ne_zero_lem_334) (witt_subspace_le_lem_1232 pS pS)
  have polynomial_rings_eq_lem_2634 := convex_measure_le_lem_3190 SchemesCurvesNs650 (witt_subspace_le_lem_1232 (convex_measure_le_lem_3190 SchemesCurvesNs650 pS p1) core_arithmetic_exists_lem_1208) matrix_linear_ne_zero_lem_334
  have h_step_hyp_54330 : Hc = (polynomialRingsDef_692 + 1) * (1 + G polynomialRingsDef_692 * (1 + polynomialRingsDef_692 + polynomialRingsDef_692 * polynomialRingsDef_692) + polynomialRingsDef_692 * polynomialRingsDef_692) +
      G polynomialRingsDef_692 * (1 + polynomialRingsDef_692 + polynomialRingsDef_692 * polynomialRingsDef_692) := by rw [h_ne_zero_hyp_124]; rfl
  have h_le_hyp_5682 : g1 ≤ G^[3] s := by
    rw [hg1, h_step_hyp_54330]
    exact core_arithmetic_le_lem_6282 hG 2 (by norm_num) (convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 polynomial_rings_eq_lem_2634 pS)
      (witt_subspace_le_lem_1232 (core_arithmetic_le_lem_2978 hn) (witt_subspace_le_lem_906 core_arithmetic_eq_lem_1694)))
  have h_step_hyp_37814 : h_step_hyp_1028 ≤ G^[3] s := by
    rw [h_exists_hyp_126]
    exact core_arithmetic_le_lem_6282 hG 2 (by norm_num) (convex_measure_le_lem_3190 SchemesCurvesNs650 (witt_subspace_le_lem_906 h_step_hyp_13678) pS)
  have h_le_hyp_9208 : MatrixLinearNs1586 ≤ G^[4] s := h_eq_hyp_1912.trans (core_arithmetic_le_lem_1820 hG h_le_hyp_5682)
  have h_step_hyp_31948 : G h_step_hyp_1028 ≤ G^[4] s := core_arithmetic_le_lem_1820 hG h_step_hyp_37814
  have h_le_hyp_294 : polynomialRingsDef_692 ≤ G^[4] s := h_le_hyp_9234.trans (mono (by norm_num))
  have h_le_hyp_14932 : k ≤ G^[4] s := core_arithmetic_exists_lem_758.trans (mono (by norm_num))
  have h_le_hyp_1842 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_le_hyp_4352 : h_step_hyp_18350 ≤ G^[4] s := h_lt_hyp_1422.trans (hs0.trans (mono (by norm_num)))
  have ArtinGaloisNs1758 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have matrix_linear_exists_lem_470 := core_arithmetic_le_lem_2978 (G := G) (s := s) (i := 4) hd
  have IsCoreArithmeticEqPred2478 := witt_subspace_le_lem_906 (a := a) h_le_hyp_294
  have h_le_hyp_8120 : km ≤ G^[5] s := by
    rw [artin_galois_eq_lem_8704]
    have t1 := convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_906 h_step_hyp_31948) (witt_subspace_le_lem_906 h_le_hyp_9208)
    have t2 := convex_measure_le_lem_3190 ArtinGaloisNs1758 t1 (witt_subspace_le_lem_1232 (witt_subspace_le_lem_1232 (witt_subspace_le_lem_1232 r2 matrix_linear_exists_lem_470) IsCoreArithmeticEqPred2478) IsCoreArithmeticEqPred2478)
    have matrix_linear_le_lem_2088 := convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 t2 (witt_subspace_le_lem_1232 matrix_linear_exists_lem_470 IsCoreArithmeticEqPred2478)) (witt_subspace_le_lem_1232 r2 IsCoreArithmeticEqPred2478)
    exact core_arithmetic_le_lem_6282 hG 4 (by norm_num) (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 matrix_linear_le_lem_2088 (witt_subspace_le_lem_906 h_le_hyp_14932)) r1)
  have x1 := convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_1232 (witt_subspace_le_lem_1232 r2 matrix_linear_exists_lem_470) (witt_subspace_le_lem_906 h_le_hyp_4352)) r1
  have core_arithmetic_le_lem_5742 := convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_1232 (witt_subspace_le_lem_1232 r2 (convex_measure_le_lem_3190 ArtinGaloisNs1758 matrix_linear_exists_lem_470 r1)) (witt_subspace_le_lem_906 h_le_hyp_9208)) r1
  have h_le_hyp_13834 : (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * s) ≤ G^[5] s :=
    core_arithmetic_le_lem_6282 hG 4 (by norm_num) (witt_subspace_le_lem_1232 x1 (witt_subspace_le_lem_1232 core_arithmetic_le_lem_5742 (witt_subspace_le_lem_906 h_le_hyp_1842)))
  have h_le_hyp_10322 : G matrix_linear_mem_lem_962 ≤ G^[5] s := h_step_hyp_13678.trans (mono (by norm_num))
  have h_le_hyp_10254 : polynomialRingsDef_692 ≤ G^[5] s := h_le_hyp_9234.trans (mono (by norm_num))
  have MatrixLinearNs1630 : 2 ≤ a + G^[5] s + 2 := by omega
  have prop_fld_2338 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left MatrixLinearNs1630 3
    norm_num at this
    exact this
  have coeffSumDef_6 := witt_subspace_le_lem_906 (a := a) h_le_hyp_10254
  have h_le_hyp_4086 : coreArithmeticDef_2204 ≤ G^[6] s := by
    rw [hg3]
    exact core_arithmetic_le_lem_6282 hG 5 (by norm_num) (convex_measure_le_lem_3190 MatrixLinearNs1630 (convex_measure_le_lem_3190 MatrixLinearNs1630 (convex_measure_le_lem_3190 MatrixLinearNs1630 (convex_measure_le_lem_3190 MatrixLinearNs1630
      (witt_subspace_le_lem_906 h_le_hyp_8120) (witt_subspace_le_lem_906 h_le_hyp_10322)) (witt_subspace_le_lem_1232 prop_fld_2338 (witt_subspace_le_lem_1232 coeffSumDef_6 coeffSumDef_6))) (witt_subspace_le_lem_1232 prop_fld_2338 coeffSumDef_6)) prop_fld_2338)
  have h_le_hyp_14036 : G coreArithmeticDef_2204 ≤ G^[7] s := core_arithmetic_le_lem_1820 hG h_le_hyp_4086
  have h_le_hyp_6192 : (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * s) ≤ G^[7] s :=
    h_le_hyp_13834.trans (mono (by norm_num))
  have h_dvd_hyp_98 : G coreArithmeticDef_2204 + (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * s) ≤ G^[8] s :=
    core_arithmetic_le_lem_6282 hG 7 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 h_le_hyp_14036) (witt_subspace_le_lem_906 h_le_hyp_6192))
  exact (h_dvd_hyp_98.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

private theorem witt_subspace_le_lem_1152 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

private theorem witt_subspace_le_lem_736 {P P' sz d h_step_hyp_18350 MatrixLinearNs1586 : ℕ} {δ h_step_hyp_35240 : ℝ} (hP : 1 ≤ P)
    (h_eq_zero_hyp_76 : 1 ≤ sz) (h_le_hyp_9148 : 1 ≤ (sz : ℝ) * δ) (h_le_hyp_6294 : 1 ≤ (P : ℝ) * h_step_hyp_35240)
    (h_le_hyp_7698 : P * (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * sz) ≤ P') :
    ∃ IsCoreArithmeticExistsPred468 : ℝ, 1 ≤ P' * IsCoreArithmeticExistsPred468 ∧ 0 < IsCoreArithmeticExistsPred468 ∧ IsCoreArithmeticExistsPred468 ≤ 1 ∧ IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 ∧ 2 * d * h_step_hyp_18350 * IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 ∧
      ((d : ℝ) + 1) * MatrixLinearNs1586 * IsCoreArithmeticExistsPred468 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * sz) := ⟨_, rfl⟩
  have h_lt_hyp_1470 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h_discr_finrank_eq_hyp_2 : (0 : ℝ) < B := by exact_mod_cast h_lt_hyp_1470
  have h_eq_hyp_9552 : (B : ℝ) = P * (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * sz) := by
    rw [hB]; push_cast; ring
  have h_le_hyp_9262 : 0 < h_step_hyp_35240 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have h_le_hyp_9068 : (1 : ℝ) ≤ sz := by exact_mod_cast h_eq_zero_hyp_76
  have val_fld_2938 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * MatrixLinearNs1586 + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h_le_hyp_9068
  have h_le_hyp_11368 : (1 : ℝ) ≤ P * (2 * d * h_step_hyp_18350 + 1) :=
    one_le_mul_of_one_le_of_one_le val_fld_2938 (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ h_step_hyp_35240 / (2 * d * h_step_hyp_18350 + 1) := by
    rw [div_le_div_iff₀ h_discr_finrank_eq_hyp_2 (by positivity), one_mul, h_eq_hyp_9552]
    have h1 : (1 : ℝ) * (2 * d * h_step_hyp_18350 + 1) * 1 ≤
        (P * h_step_hyp_35240) * (2 * d * h_step_hyp_18350 + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self h_le_hyp_9262.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ h_discr_finrank_eq_hyp_2, one_mul]
    exact_mod_cast hB ▸ h_le_hyp_7698
  · rw [div_le_one h_discr_finrank_eq_hyp_2]; exact_mod_cast h_lt_hyp_1470
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * MatrixLinearNs1586 + 1) := by
      rw [div_le_div_iff₀ h_discr_finrank_eq_hyp_2 (by positivity), one_mul, h_eq_hyp_9552]
      have h1 : (1 : ℝ) * (2 * (d + 1) * MatrixLinearNs1586 + 1) * 1 ≤
          (P * (2 * d * h_step_hyp_18350 + 1)) * (2 * (d + 1) * MatrixLinearNs1586 + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2

theorem nat_deg_eq_lem_114 : IsWittSubspaceEqPred180 := by
  intro a G G' hS computable_eq_lem_998 merge mvpolyPolyDef_368 input h_step_hyp_14644 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn h_step_hyp_6158 h_step_hyp_44322 h_step_hyp_44314 hsize hcover h_le_hyp_9148 h_mem_hyp_1704 h_ne_zero_hyp_1326
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4 := finrank_lt_lem_84
  obtain ⟨-, -, denominator⟩ := witt_subspace_eq_lem_604 finrank_lt_lem_84
  have h_eq_zero_hyp_76 : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at h_le_hyp_9148; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have h_le_hyp_9368 : card γ ≤ sz := by omega
  obtain ⟨polynomialRingsDef_692, hsa⟩ : ∃ polynomialRingsDef_692 : ℕ, polynomialRingsDef_692 = sz + a := ⟨_, rfl⟩
  have h_le_hyp_9032 : sz ≤ polynomialRingsDef_692 := by omega
  have h_le_hyp_684 : card γ ≤ polynomialRingsDef_692 := by omega
  have h_step_hyp_56060 : card (σ ⊕ ν) ≤ polynomialRingsDef_692 := by rw [Fintype.card_sum]; omega
  obtain ⟨matrix_linear_mem_lem_962, h_step_hyp_2866⟩ : ∃ matrix_linear_mem_lem_962 : ℕ, matrix_linear_mem_lem_962 = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, h_step_hyp_6708, h_eq_hyp_4600, hnum, hpres⟩ :=
    mvpolyPolyDef_368 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e matrix_linear_mem_lem_962 hW (by omega) (witt_subspace_prop_lem_346 hcover (by omega))
  obtain ⟨h_step_hyp_1028, h_exists_hyp_126⟩ : ∃ h_step_hyp_1028 : ℕ, h_step_hyp_1028 = G matrix_linear_mem_lem_962 + polynomialRingsDef_692 := ⟨_, rfl⟩
  obtain ⟨Hc, h_ne_zero_hyp_124⟩ : ∃ Hc : ℕ, Hc = Arithmetic2.WittSubspaceNs64.WittSubspaceNs38.IsMvpolyPolyLePred80 G polynomialRingsDef_692 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + polynomialRingsDef_692 + n * k := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1586, h_step_hyp_3968, h_eq_hyp_1912⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, artin_galois_eq_lem_8704⟩ : ∃ km : ℕ, km = G h_step_hyp_1028 + MatrixLinearNs1586 + 2 * d * polynomialRingsDef_692 * polynomialRingsDef_692 + d * polynomialRingsDef_692 + 2 * polynomialRingsDef_692 + k + 1 :=
    ⟨_, rfl⟩
  have h_step_hyp_642 : G h_step_hyp_1028 ≤ km := by omega
  have h_le_hyp_916 : k + 1 ≤ km := by omega
  have h_lt_hyp_722 : 0 < km := by omega
  have h_le_hyp_13218 : (MatrixLinearNs1586 : ℝ) ≤ km := by exact_mod_cast (show MatrixLinearNs1586 ≤ km by omega)
  have det_ne_zero_fld : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * polynomialRingsDef_692 * polynomialRingsDef_692 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h_step_hyp_56060) h_le_hyp_9032
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have h_card_le_hyp_420 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * polynomialRingsDef_692 := Nat.mul_le_mul_left _ h_le_hyp_684
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_lt_hyp_1962 : (0 : ℝ) < km := by exact_mod_cast h_lt_hyp_722
  have h_step_hyp_55174 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ h_lt_hyp_1962 two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨coreArithmeticDef_2204, hg3⟩ : ∃ coreArithmeticDef_2204 : ℕ, coreArithmeticDef_2204 = km + G matrix_linear_mem_lem_962 + 8 * (polynomialRingsDef_692 * polynomialRingsDef_692) + 8 * polynomialRingsDef_692 + 8 := ⟨_, rfl⟩
  have h_step_hyp_42050 : n + km + d + e + card (Option γ) + card (WittSubspaceNs64 (σ ⊕ ν) φ) + card (WittSubspaceStruct6 ζ φ) +
      card (Option σ) ≤ coreArithmeticDef_2204 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (polynomialRingsDef_692 * polynomialRingsDef_692) := by
      have := Nat.mul_le_mul (show card φ ≤ polynomialRingsDef_692 by omega) (show card ζ ≤ polynomialRingsDef_692 by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (polynomialRingsDef_692 * polynomialRingsDef_692) := by omega
    omega
  have h_step_hyp_17474 : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨h_step_hyp_35240, h_le_hyp_6294, h_step_hyp_3164⟩ := computable_eq_lem_998 (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) (WittSubspaceStruct6 ζ φ) (Option σ) den
    num WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) n km d e coreArithmeticDef_2204 Q r h_step_hyp_17474 hn h_lt_hyp_722 h_step_hyp_42050
    (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) (by omega)) h_ne_zero_hyp_1326
  have hE := core_arithmetic_le_lem_6780 hS (h_step_hyp_18350 := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) h_le_hyp_9368 hsa h_step_hyp_2866 h_ne_zero_hyp_124 hg1 h_step_hyp_3968 h_exists_hyp_126 artin_galois_eq_lem_8704 hg3
  have h_le_hyp_7698 : (Q + 2) ^ G coreArithmeticDef_2204 * (2 * d * card γ + 1) * ((2 * (d + 1) * MatrixLinearNs1586 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact witt_subspace_le_lem_1152 hE
  have h_le_hyp_9816 : 1 ≤ (((Q + 2) ^ G coreArithmeticDef_2204 : ℕ) : ℝ) * h_step_hyp_35240 := by push_cast; exact h_le_hyp_6294
  obtain ⟨IsCoreArithmeticExistsPred468, h_step_hyp_22830, h_lt_hyp_950, h_le_hyp_13988, h_le_hyp_316, h_card_le_hyp_18, h_le_hyp_186⟩ :=
    witt_subspace_le_lem_736 (Nat.one_le_pow _ _ (by omega)) h_eq_zero_hyp_76 h_le_hyp_9148 h_le_hyp_9816 h_le_hyp_7698
  refine ⟨IsCoreArithmeticExistsPred468, by push_cast at h_step_hyp_22830; exact h_step_hyp_22830, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc h_ne_hyp_304 val_fld_2606 hD witt_subspace_prop_of_mvpoly_poly_lem_138 hβ hfin hinf horder
  have h_le_hyp_5180 : discrLogAbsDef_6 F ≤ IsCoreArithmeticExistsPred468 * J := hdisc
  have h_le_hyp_2258 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_lt_hyp_1466 : 0 < J := pos_of_mul_pos_right (by linarith) h_lt_hyp_950.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988
    linarith
  have h_le_hyp_554 : discrLogAbsDef_6 F ≤ J := h_le_hyp_5180.trans (mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988)
  have h_step_hyp_46088 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x 0).2.2.2.1
  have h_step_hyp_32622 : ∀ m : ℤ, logHeightFinrankDef_2 (m : 𝓞 F) = artinGaloisDef m := fun m => ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_abs_le_hyp_124 : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right h_mem_hyp_1704 h_lt_hyp_1466.le
  have h_le_hyp_5500 : (sz : ℝ) * J ≤ polynomialRingsDef_692 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_9032) h_lt_hyp_1466.le
  have h_step_hyp_17692 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (h_ne_hyp_304 l).trans h_abs_le_hyp_124
  have h_le_hyp_8740 : ht ϑ ≤ sz * J := val_fld_2606.trans h_abs_le_hyp_124
  have hquot : ∀ P, PolynomialRingsNs1488 sz P → ht (mvpolyPolyDef_1352 c t ϑ P / abelianHeightsDef_36 c t 𝒜.D) ≤ Hc * J :=
    fun P hP => h_ne_zero_hyp_124 ▸ Arithmetic2.WittSubspaceNs64.WittSubspaceNs38.witt_subspace_le_of_mvpoly_poly_lem_14 quot (witt_subspace_prop_of_mvpoly_poly_lem_190 hcover.1 h_le_hyp_9032)
      (witt_subspace_prop_of_mvpoly_poly_lem_18 hP h_le_hyp_9032) h_le_hyp_684 h_step_hyp_56060 c t ϑ J hJ1 h_step_hyp_17692 (fun l => (htJ l).trans h_le_hyp_5500)
      (h_le_hyp_8740.trans h_le_hyp_5500)
  have hz : ∀ f i, ht (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have h_step_hyp_19736 : ∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨ArtinGaloisNs452, absDef_186, h_step_hyp_56140, h_step_hyp_24528, hyc⟩ := denominator F γ c
  obtain ⟨PolynomialRingsNs1072, convex_measure_eq_lem_4552, h_step_hyp_47576, h_step_hyp_15816, polynomial_rings_le_lem_1006⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (IsCoreArithmeticExistsPred468 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, IsCoreArithmeticExistsPred468 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (h_ne_hyp_304 l).trans h_abs_le_hyp_124
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_le_hyp_410 : Real.log ArtinGaloisNs452 ≤ d * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := by
    rw [← hdR]; exact h_step_hyp_24528.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_step_hyp_27478 : ∀ g, logHeightFinrankDef_2 (absDef_186 g) ≤ 2 * d * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_log_le_hyp_908 : Real.log PolynomialRingsNs1072 ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact h_step_hyp_15816.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_step_hyp_40762 : ∀ l, logHeightFinrankDef_2 (convex_measure_eq_lem_4552 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (polynomial_rings_le_lem_1006 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_step_hyp_16640 : logHeightFinrankDef_2 (ArtinGaloisNs452 : 𝓞 F) = Real.log ArtinGaloisNs452 := by
    rw [← log_abs_eq_lem_2 ArtinGaloisNs452 h_step_hyp_56140, ← h_step_hyp_32622]; norm_cast
  have h_step_hyp_54780 : logHeightFinrankDef_2 (PolynomialRingsNs1072 : 𝓞 F) = Real.log PolynomialRingsNs1072 := by
    rw [← log_abs_eq_lem_2 PolynomialRingsNs1072 h_step_hyp_47576, ← h_step_hyp_32622]; norm_cast
  have h_step_hyp_45688 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_fld h_lt_hyp_1466.le
    linarith
  obtain ⟨nn, ww, polynomialRingsDef_766, gg, U, M, μ, h_lt_hyp_1802, h_step_hyp_44584, h_step_hyp_41738, hyg, h_norm_lt_hyp_24, h_step_hyp_62558, h_le_hyp_6554, h_le_hyp_5316, prop_fld_1538, h_step_hyp_33772, h_step_hyp_31348, hS0, coreArithmeticDef_2274,
    hnorm⟩ :=
    h_eq_hyp_1912 F hd J (fun f i => mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D)
      (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) pa pb h_le_hyp_554 hz h_step_hyp_19736 hfin hinf
  obtain ⟨linear_recurrence_eq_lem_96, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_lt_hyp_468 : 0 ≤ h_lt_hyp_1802 := (h_step_hyp_46088 _).trans (h_step_hyp_41738 linear_recurrence_eq_lem_96 true).2.1
  have h_le_hyp_13360 : 0 ≤ h_step_hyp_44584 := (h_step_hyp_46088 _).trans (hyg linear_recurrence_eq_lem_96).1
  let x : WittSubspaceNs64 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PolynomialRingsNs1072 : 𝓞 F) convex_measure_eq_lem_4552)
    (Sum.elim
      (fun q => if q.2 = 2 then polynomialRingsDef_766 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : WittSubspaceStruct6 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let submoduleDef_176 : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (ArtinGaloisNs452 : 𝓞 F) absDef_186
  let τ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_hyp_44584 / J else if q.2 = 3 then (km : ℝ) else h_lt_hyp_1802 / J)
        (fun j => if j = 0 then (km : ℝ) else logHeightFinrankDef_2 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_lt_hyp_1802 / J)
  have hxd : ∀ f s, x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = polynomialRingsDef_766 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (absDef_186 g) = algebraMap (𝓞 F) F (ArtinGaloisNs452 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (convex_measure_eq_lem_4552 l) = algebraMap (𝓞 F) F (PolynomialRingsNs1072 : 𝓞 F) * t l
      rw [map_natCast]; exact (polynomial_rings_le_lem_1006 l).1) witt_subspace_prop_of_mvpoly_poly_lem_138
  dsimp only at hP
  obtain ⟨h_step_hyp_15726, -, h_step_hyp_18180⟩ := hP
  have h_step_hyp_20798 := fun j s => sum_prod_eq_lem_186 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (abelianHeightsDef_36 c t 𝒜.D)
    (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ (n * k) /
        (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (polynomialRingsDef_766 f : F) * nn f true ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have val_fld_3972 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)) ^ (n * k) /
        (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have coeff_ne_zero_of_val_lem : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_hyp_15726.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (Nat.cast_ne_zero.mpr h_step_hyp_56140.ne'))
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (Nat.cast_ne_zero.mpr h_step_hyp_47576.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (h_step_hyp_41738 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_le_hyp_6554)
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem prop_fld_1538)
    · rw [h_step_hyp_20798, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 hS0)
  have hden : algebraMap (𝓞 F) F (abelianHeightsDef_36 c' x den) =
      abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    abelian_heights_eq_of_mvpoly_poly_lem_82 _ _ _
  have hrel := (h_step_hyp_18180 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change abelianHeightsDef_36 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) := ((h_step_hyp_41738 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_hyp_20798, h_step_hyp_20798, hS, val_fld_3972]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) * coreArithmeticDef_2274⟩
  have h_le_hyp_380 : (MatrixLinearNs1586 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_le_hyp_13218 h_lt_hyp_1466.le
  have h_step_hyp_17692 : 2 * ((d : ℝ) * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J))) ≤ h_step_hyp_35240 * J := by
    have := mul_le_mul_of_nonneg_right h_card_le_hyp_18 h_lt_hyp_1466.le
    linear_combination this
  have h_le_hyp_9090 : 0 ≤ (d : ℝ) * (Fintype.card γ * (IsCoreArithmeticExistsPred468 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have matrix_linear_exists_lem_288 : PolynomialRingsNs2298 den num km h_step_hyp_35240 J c' submoduleDef_176 τ (ArtinGaloisNs452 : ℤ) := by
    refine ⟨h_le_hyp_5180.trans (mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact h_le_hyp_316
    · intro o
      cases o with
      | none =>
        change logHeightFinrankDef_2 (ArtinGaloisNs452 : 𝓞 F) ≤ h_step_hyp_35240 * J
        rw [h_step_hyp_16640]
        linear_combination h_log_le_hyp_410 + h_le_hyp_9090 + h_step_hyp_17692
      | some g =>
        change logHeightFinrankDef_2 (absDef_186 g) ≤ h_step_hyp_35240 * J
        linear_combination h_step_hyp_27478 g + h_step_hyp_17692
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 (PolynomialRingsNs1072 : 𝓞 F) ≤ km * J
          rw [h_step_hyp_54780]
          linear_combination h_log_le_hyp_908 + hpost + h_step_hyp_45688
        | some l =>
          exact ⟨(h_step_hyp_40762 l).trans h_step_hyp_45688, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (nn f false) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f false).2.1
          · change h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (nn f true) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f true).2.1
          · change h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (polynomialRingsDef_766 f) ≤ h_step_hyp_44584 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (hyg f).1
          · change h_step_hyp_44584 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_step_hyp_62558.trans h_le_hyp_380
        · refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 (gg f) ≤ km * J
          exact (hyg f).2.trans h_le_hyp_380
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 U ≤ km * J
          exact h_le_hyp_5316.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 M ≤ logHeightFinrankDef_2 M / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
          · change logHeightFinrankDef_2 M / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]
            exact (h_step_hyp_33772.trans (mul_le_mul_of_nonneg_left h_le_hyp_554 (Nat.cast_nonneg MatrixLinearNs1586))).trans h_le_hyp_380
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 μ ≤ km * J
          exact h_step_hyp_31348.trans h_le_hyp_380
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (ww f s i) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact ((h_step_hyp_41738 f s).2.2 i).2
          · change h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
    · intro h0
      have h_deriv_hyp_28 : abelianHeightsDef_36 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_deriv_hyp_28, map_zero])
    · intro l
      change abelianHeightsDef_36 c' x den * w' l = abelianHeightsDef_36 c' x (num l)
      apply inj
      rw [map_mul, hden, abelian_heights_eq_of_mvpoly_poly_lem_82]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_step_hyp_56140.ne', ?_⟩
      rw [log_abs_eq_lem_2 ArtinGaloisNs452 h_step_hyp_56140]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_card_le_hyp_420 h_lt_hyp_1466.le
      linear_combination h_log_le_hyp_410 + h1 + h2
  have h_le_hyp_14758 : 0 ≤ logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) := by
    have := h_step_hyp_46088 M
    positivity
  have h_step_hyp_36638 : ((d : ℝ) * (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) + 1 / km) * J ≤
      artinGaloisDef (Algebra.norm ℤ (submoduleDef_176 (.inl (.inr (.inr 0))))) := by
    change _ ≤ artinGaloisDef (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) + 1 / km) * J =
        d * logHeightFinrankDef_2 M + d * (h_step_hyp_44584 + ((n * k : ℕ) : ℝ) * h_lt_hyp_1802) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logHeightFinrankDef_2 M ≤ d * (MatrixLinearNs1586 * discrLogAbsDef_6 F) := mul_le_mul_of_nonneg_left h_step_hyp_33772 (Nat.cast_nonneg d)
    have h_le_hyp_15134 : ((d : ℝ) + 1) * MatrixLinearNs1586 * discrLogAbsDef_6 F ≤ ((d : ℝ) + 1) * MatrixLinearNs1586 * (IsCoreArithmeticExistsPred468 * J) :=
      mul_le_mul_of_nonneg_left h_le_hyp_5180 (by positivity)
    have h_c : ((d : ℝ) + 1) * MatrixLinearNs1586 * IsCoreArithmeticExistsPred468 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_le_hyp_186 h_lt_hyp_1466.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_hyp_55174 h_lt_hyp_1466.le
    linear_combination hnorm + horder + h_a + h_le_hyp_15134 + h_c + h_e
  have sumDef_588 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (ArtinGaloisNs452 : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p), AbelianHeightsStateNs p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) τ
        (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) e km := by
    intro p _ hp h_dvd_hyp_62 s
    have h_dvd_hyp_114 : ¬ p ∣ ArtinGaloisNs452 := fun h => h_dvd_hyp_62 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (ArtinGaloisNs452 : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (ArtinGaloisNs452 : WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 =
          WittVector.constantCoeff (ArtinGaloisNs452 : WittVector p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_dvd_hyp_114 ((CharP.cast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p ArtinGaloisNs452).mp h0)
    have hu : s (ArtinGaloisNs452 : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_hyp_278 := abelian_heights_eq_of_mvpoly_poly_lem_4 hI ArtinGaloisNs452 absDef_186 (fun g => (hyc g).1) s _ hu
    have himp := h_step_hyp_44314 p (by omega) _ h_exists_hyp_278
    have h_step_hyp_42952 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (absDef_186 g)) := fun g => by
      change s (absDef_186 g) = s (ArtinGaloisNs452 : 𝓞 F) * (↑hsN.unit⁻¹ * s (absDef_186 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ h_lt_hyp_1802 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_hyp_44584 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_lt_hyp_1802 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨linear_recurrence_eq_lem_96⟩
    exact input γ σ ν ζ φ 𝒜 n k e h_step_hyp_1028 den cof num hn hW hpres (by omega)
      (witt_subspace_prop_lem_346 hcover (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_4600 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) (by omega)) p (s ∘ c') _
      h_step_hyp_42952 himp τ (h_lt_hyp_1802 / J) (h_step_hyp_44584 / J) (div_nonneg h_lt_hyp_468 h_lt_hyp_1466.le) hτ km h_step_hyp_642
  have sumDef_264 := h_step_hyp_3164 F hd J _ c' submoduleDef_176 τ (ArtinGaloisNs452 : ℤ) matrix_linear_exists_lem_288 h_le_hyp_14758 h_step_hyp_36638 sumDef_588
  exact abelian_heights_prop_lem_234 witt_subspace_eq_of_mvpoly_poly_lem_350 _ (PolynomialRingsNs1072 : 𝓞 F) (Nat.cast_ne_zero.mpr h_step_hyp_47576.ne')
    (fun l => convex_measure_eq_lem_4552 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (polynomial_rings_le_lem_1006 (.inl l)).1) sumDef_264

end Arithmetic2.V.WittSubspaceNs66

