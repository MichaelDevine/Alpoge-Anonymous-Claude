import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.AbelianHeights.WittSubspaceNs38LogHeightLe

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module _root_.AbcStatement
  Height Arithmetic2.V.EffectiveForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : PolynomialRingsNs1488 g P) (hg : g ≤ g') : PolynomialRingsNs1488 g' P :=
  ⟨h.1.trans hg, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 j) hg⟩

theorem witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : WittSubspaceNs526 γ ι ζ φ} (h :
    WittSubspaceNs86.IsMvpolyPolyIdealEqPred g 𝒜)
    (hg : g ≤ g') : WittSubspaceNs86.IsMvpolyPolyIdealEqPred g' 𝒜 :=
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

theorem core_arithmetic_le_lem_6780 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G')
    {s n k d h_step_hyp_18350 polynomialRingsDef_692 matrix_linear_mem_lem_962 Hc g1 MatrixLinearNs1586 h_step_hyp_1028 km coreArithmeticDef_2204 : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_lt_hyp_1422 : h_step_hyp_18350 ≤ s)
    (hsa : polynomialRingsDef_692 = s + a) (h_step_hyp_2866 : matrix_linear_mem_lem_962 = s + n * k)
    (h_ne_zero_hyp_124 : Hc = PolynomialRingsNs1930.ArtinGaloisNs34.WittSubspaceNs38.IsMvpolyPolyLePred80 G polynomialRingsDef_692) (hg1 : g1 = Hc + polynomialRingsDef_692 + n * k)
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

theorem witt_subspace_le_lem_1152 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem witt_subspace_le_lem_736 {P P' sz d h_step_hyp_18350 MatrixLinearNs1586 : ℕ} {δ h_step_hyp_35240 : ℝ} (hP : 1 ≤ P)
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
end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
