import Proofs.WittSubspace.RelativeFormWittSubspaceLePart2

namespace Arithmetic2.RelativeForm
open Arithmetic2.V.WittSubspaceNs66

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

private theorem core_arithmetic_le_lem_2208 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem core_arithmetic_le_lem_2770 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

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

private theorem core_arithmetic_le_lem_5296 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem core_arithmetic_le_lem_2978 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem core_arithmetic_le_lem_6072 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem core_arithmetic_le_lem_6116 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end WittSubspaceNs138

theorem core_arithmetic_eq_lem_8486 : IsWittSubspaceLePred184 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : WittSubspaceNs1180 a G := hS.1
  have mono := polynomial_rings_prop_lem_456 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have core_arithmetic_exists_lem_758 : k ≤ G^[0] s := hk
  have h_le_hyp_9234 : s + a ≤ G^[1] s :=
    core_arithmetic_le_lem_6282 hG 0 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 hs0) (core_arithmetic_le_lem_2978 le_rfl))
  have h_le_hyp_2586 : s + n * k ≤ G^[1] s :=
    core_arithmetic_le_lem_6282 hG 0 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 hs0)
      (core_arithmetic_le_lem_2208 (core_arithmetic_le_lem_2978 hn) (witt_subspace_le_lem_906 core_arithmetic_exists_lem_758)))
  have h_step_hyp_20396 : G (s + a) ≤ G^[2] s := core_arithmetic_le_lem_1820 hG h_le_hyp_9234
  have h_step_hyp_13678 : G (s + n * k) ≤ G^[2] s := core_arithmetic_le_lem_1820 hG h_le_hyp_2586
  have h_le_hyp_11324 : s + a ≤ G^[2] s := h_le_hyp_9234.trans (mono (by norm_num))
  have core_arithmetic_eq_lem_1694 : k ≤ G^[2] s := core_arithmetic_exists_lem_758.trans (mono (by norm_num))
  have SchemesCurvesNs650 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := witt_subspace_le_lem_906 (a := a) h_le_hyp_11324
  have h_eq_hyp_4638 := core_arithmetic_le_lem_5296 (a := a) h_le_hyp_11324
  have mvpoly_poly_eq_lem_222 := witt_subspace_le_lem_906 (a := a) h_step_hyp_20396
  have ta := core_arithmetic_le_lem_2208 mvpoly_poly_eq_lem_222 (core_arithmetic_le_lem_2770 h_eq_hyp_4638 2)
  have prod_eq_of_matrix_sum_lem := convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 p1 ta) (core_arithmetic_le_lem_2208 pS h_eq_hyp_4638)
  have core_arithmetic_eq_lem_17194 := convex_measure_le_lem_3190 SchemesCurvesNs650 (core_arithmetic_le_lem_2208 h_eq_hyp_4638 prod_eq_of_matrix_sum_lem) ta
  have hq3 : V.EffectiveForm.PolynomialRingsNs52.WittSubspaceHeightNs2.IsWittSubspaceLePred62 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    core_arithmetic_le_lem_6282 hG 2 (by norm_num) (convex_measure_le_lem_3190 SchemesCurvesNs650 (convex_measure_le_lem_3190 SchemesCurvesNs650 core_arithmetic_eq_lem_17194 pS)
      (core_arithmetic_le_lem_2208 (core_arithmetic_le_lem_2978 hn) (witt_subspace_le_lem_906 core_arithmetic_eq_lem_1694)))
  have h_step_hyp_37814 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    core_arithmetic_le_lem_6282 hG 2 (by norm_num) (convex_measure_le_lem_3190 SchemesCurvesNs650 (witt_subspace_le_lem_906 h_step_hyp_13678) pS)
  have val_fld_5996 : N ≤ G^[4] s := hN.trans (core_arithmetic_le_lem_1820 hG hq3)
  have h_step_hyp_31948 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := core_arithmetic_le_lem_1820 hG h_step_hyp_37814
  have h_le_hyp_294 : s + a ≤ G^[4] s := h_le_hyp_9234.trans (mono (by norm_num))
  have h_step_hyp_28604 : G (s + n * k) ≤ G^[4] s := h_step_hyp_13678.trans (mono (by norm_num))
  have h_le_hyp_1842 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_eq_hyp_1426 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have ArtinGaloisNs1758 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have h_eq_hyp_9138 := core_arithmetic_le_lem_5296 (a := a) h_le_hyp_294
  have matrixLinearDef_1332 := witt_subspace_le_lem_906 (a := a) val_fld_5996
  have h_step_hyp_31060 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    core_arithmetic_le_lem_6282 hG 4 (by norm_num) (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758
      (convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_906 h_step_hyp_31948) matrixLinearDef_1332) (core_arithmetic_le_lem_2770 h_eq_hyp_9138 4)) (witt_subspace_le_lem_906 h_step_hyp_28604))
      (core_arithmetic_le_lem_2208 core_arithmetic_le_lem_6116 (core_arithmetic_le_lem_2770 h_eq_hyp_9138 2)))
  have h_step_hyp_37202 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    core_arithmetic_le_lem_6282 hG 4 (by norm_num) (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 (convex_measure_le_lem_3190 ArtinGaloisNs1758 (witt_subspace_le_lem_906 h_eq_hyp_1426)
      (core_arithmetic_le_lem_6072 (by norm_num))) (core_arithmetic_le_lem_2208 (convex_measure_le_lem_3190 ArtinGaloisNs1758
        (core_arithmetic_le_lem_2208 (core_arithmetic_le_lem_6072 (by norm_num)) matrixLinearDef_1332) r1) (witt_subspace_le_lem_906 h_le_hyp_1842))) r1)
  have h_eq_hyp_7966 := core_arithmetic_le_lem_1820 hG h_step_hyp_31060
  have h_step_hyp_35692 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := h_step_hyp_37202.trans (mono (by norm_num))
  have h7 := core_arithmetic_le_lem_6282 hG 6 (by norm_num) (convex_measure_le_lem_3190 (by omega) (witt_subspace_le_lem_906 h_eq_hyp_7966) (witt_subspace_le_lem_906 h_step_hyp_35692))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end Arithmetic2.RelativeForm
