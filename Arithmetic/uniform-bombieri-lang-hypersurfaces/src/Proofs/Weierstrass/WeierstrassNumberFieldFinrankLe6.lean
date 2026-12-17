import Proofs.Weierstrass.WeierstrassPolyRingHomEq2
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField10
import Proofs.NumberField.NumberFieldMvpolyPoly17

namespace aux_sym_5167.AuxNs404.AuxNs267

open AuxNs3019 aux_sym_8266 aux_sym_8266.aux_sym_6392 aux_sym_8266.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem finrank_le_lem_30 (hW : weierstrassRingHomComplexDef_3 W) (hst : weierstrassAlgHomDef_3 W N) {l : AlgebraicClosure K} (h_step_3829 : weierstrassDef_63 W l) :
    N ≤ logDef_26 (finrank ℚ K) (aux_decl_372 l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, h_step_30753, K1, _, _, h_step_47526, l1, r, aux_sym_2961, hg, aux_sym_1538⟩ := aux_lem_31350 K W N l h_step_3829 hst hN
  have h_step_53483 : aux_decl_372 l1 = aux_decl_372 l := by rw [← aux_lem_6117 K1 ℂ h_step_47526 l1, aux_sym_2961, aux_lem_6117 _ ℂ ι l]
  have hnn : 0 ≤ aux_decl_372 l := WeierstrassIntermediateFieldNs7.aux_le_lem_7636 l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have h_step_44819 : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast aux_sym_1538
  have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have h_step_41957 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have aux_sym_10106 := WeierstrassIntermediateFieldNs7.log_lt_lem_8
  have hH : 26 ≤ 3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logDef_26 (finrank ℚ K) (aux_decl_372 l) N : ℝ) := Nat.le_ceil _
  have aux_sym_8602 : aux_sym_284 l1 Λ.N = 3 * aux_decl_372 l + 26 * Real.log (6 * (N : ℝ)) := by rw [aux_sym_284, h_step_53483, h_step_30753]
  have aux_sym_464 : (46000 : ℝ) ≤ (logDef_26 (finrank ℚ K) (aux_decl_372 l) N : ℝ) := by nlinarith
  have h_step_43670 := aux_lem_20269 (ι l) Λ K1 h_step_47526 l1 r aux_sym_2961 hg
  obtain ⟨_, aux_sym_6589⟩ := h_step_3829
  refine h_step_30753.ge.trans (aux_lem_13378 (ι l) Λ _ K1 h_step_47526 l1 r aux_sym_2961 hg ?_ ?_ (by exact_mod_cast aux_sym_464)
    (eq_of_weierstrass_ring_hom_lem_24 hW aux_sym_6589 ι Λ.L1 Λ.aux_sym_10249)).2
  · rw [h_step_30753, h_step_53483] at h_step_43670
    linarith
  · rw [aux_sym_8602]
    nlinarith

theorem finrank_le_lem_29 (hW : weierstrassRingHomComplexDef_3 W) (hst : weierstrassAlgHomDef_3 W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + aux_decl_372 W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, h_step_3829⟩ := AuxNs3487.exists_of_weierstrass_lem_5 W
  exact AuxNs3487.aux_le_lem_8251 _ _ _ _ finrank_pos (WeierstrassIntermediateFieldNs7.aux_le_lem_7636 _) (aux_lem_25986 K W l h_step_3829)
    (finrank_le_lem_30 hW hst h_step_3829)

theorem le_of_log_lem_40 {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (aux_sym_6598 : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases aux_sym_6598 with h1 | h2
  · have aux_sym_5944 : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans aux_sym_5944) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans aux_sym_5944).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact IntermediateFieldNumberFieldNs21.le_of_log_lem_23 n c κ k X d h hn hc hκ hk hX aux_sym_6653 hd hh h2 hE

theorem finrank_le_lem_57 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : numberFieldFinrankDef_59 (6 * finrank ℚ K) A B)
    (hW : weierstrassRingHomComplexDef_3 W) (hst : weierstrassAlgHomDef_3 W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (aux_sym_2312 A B (finrank ℚ K) : ℝ) ^ (aux_sym_5336 + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (aux_sym_2312 A B (finrank ℚ K) : ℝ) := by exact_mod_cast aux_le_lem_10062 hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact le_of_log_lem_40 (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (IntermediateFieldNumberFieldNs21.aux_le_lem_8868 hA B _) (WeierstrassIntermediateFieldNs7.aux_le_lem_7636 _)
    ((AuxNs6310.aux_lem_8829 A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (finrank_le_lem_29 hW hst)

end aux_sym_5167.AuxNs404.AuxNs267
