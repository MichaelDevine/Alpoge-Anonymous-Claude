import Proofs.AbelianHeights.AbelianHeightsNs18AbelianHeightsEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs1404FinrankLogLe
import Proofs.AbelianHeights.MatrixLinearNs1640PolyLogHeight

namespace Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs18

open Corollaries AbelianHeightsNs446 AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem finrank_le_lem_110 (hW : IsAbelianHeightsExistsPred52 W) (hst : IsAbelianHeightsExistsPred120 W N) {l : AlgebraicClosure K} (h_step_hyp_4362 : IsAbelianHeightsPropPred24 W l) :
    N ≤ logDef_20 (finrank ℚ K) (affineHeight l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, h_le_hyp_8582, K1, _, _, h_step_hyp_53702, l1, r, val_fld_1682, hg, core_arithmetic_eq_lem_3242⟩ := artin_galois_eq_lem_9914 K W N l h_step_hyp_4362 hst hN
  have h_step_hyp_60428 : affineHeight l1 = affineHeight l := by rw [← core_arithmetic_eq_lem_4716 K1 ℂ h_step_hyp_53702 l1, val_fld_1682, core_arithmetic_eq_lem_4716 _ ℂ ι l]
  have hnn : 0 ≤ affineHeight l := AbelianHeightsNs524.abelian_heights_le_lem_846 l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have h_finrank_le_hyp_132 : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have h_log_hyp_398 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have core_arithmetic_eq_lem_23628 := AbelianHeightsNs524.log_lt_lem_10
  have hH : 26 ≤ 3 * affineHeight l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * affineHeight l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logDef_20 (finrank ℚ K) (affineHeight l) N : ℝ) := Nat.le_ceil _
  have infPlaceFinPlaceDiscrDef : tensorLiouvilleDef_12 l1 Λ.N = 3 * affineHeight l + 26 * Real.log (6 * (N : ℝ)) := by rw [tensorLiouvilleDef_12, h_step_hyp_60428, h_le_hyp_8582]
  have prop_fld_20 : (46000 : ℝ) ≤ (logDef_20 (finrank ℚ K) (affineHeight l) N : ℝ) := by nlinarith
  have h_eq_hyp_7622 := core_arithmetic_eq_lem_15682 (ι l) Λ K1 h_step_hyp_53702 l1 r val_fld_1682 hg
  obtain ⟨_, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_4362
  refine h_le_hyp_8582.ge.trans (abelian_heights_eq_lem_1310 (ι l) Λ _ K1 h_step_hyp_53702 l1 r val_fld_1682 hg ?_ ?_ (by exact_mod_cast prop_fld_20)
    (abelian_heights_eq_lem_3000 hW core_arithmetic_eq_lem_15176 ι Λ.L1 Λ.logExpDef_12)).2
  · rw [h_le_hyp_8582, h_step_hyp_60428] at h_eq_hyp_7622
    linarith
  · rw [infPlaceFinPlaceDiscrDef]
    nlinarith

theorem finrank_le_lem_104 (hW : IsAbelianHeightsExistsPred52 W) (hst : IsAbelianHeightsExistsPred120 W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + affineHeight W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, h_step_hyp_4362⟩ := WittSubspaceNs576.artin_galois_prop_lem_1264 W
  exact WittSubspaceNs576.polynomial_rings_iff_lem_452 _ _ _ _ finrank_pos (AbelianHeightsNs524.abelian_heights_le_lem_846 _) (witt_subspace_eq_lem_2756 K W l h_step_hyp_4362)
    (finrank_le_lem_110 hW hst h_step_hyp_4362)

theorem abelian_heights_le_of_log_lem_4 {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (matrix_eq_of_mvpoly_poly_lem_14 : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases matrix_eq_of_mvpoly_poly_lem_14 with h1 | h2
  · have IsConvexMeasureExistsPred82 : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans IsConvexMeasureExistsPred82) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans IsConvexMeasureExistsPred82).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact ArtinGaloisNs1472.artin_galois_le_of_log_lem_4 n c κ k X d h hn hc hκ hk hX core_arithmetic_exists_lem_828 hd hh h2 hE

theorem finrank_le_lem_218 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : FinrankStruct78 (6 * finrank ℚ K) A B)
    (hW : IsAbelianHeightsExistsPred52 W) (hst : IsAbelianHeightsExistsPred120 W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (MatrixLinearNs650 A B (finrank ℚ K) : ℝ) ^ (linear_recurrence_eq_lem_486 + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (MatrixLinearNs650 A B (finrank ℚ K) : ℝ) := by exact_mod_cast abelian_heights_le_lem_1120 hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact abelian_heights_le_of_log_lem_4 (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (ArtinGaloisNs1472.abs_le_lem_2072 hA B _) (AbelianHeightsNs524.abelian_heights_le_lem_846 _)
    ((PolynomialRingsNs2126.artin_galois_eq_lem_2706 A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (finrank_le_lem_104 hW hst)

end Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs18
