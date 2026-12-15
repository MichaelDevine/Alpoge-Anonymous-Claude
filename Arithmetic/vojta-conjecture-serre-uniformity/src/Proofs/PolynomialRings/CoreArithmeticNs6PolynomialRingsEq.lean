import Proofs.CoreArithmetic.WittSubspaceNs10CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70 Module WittSubspaceNs908.WittSubspaceNs10

private theorem polynomial_rings_eq_lem_2544 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (mvpolyPolyDef_1106 z U V l)) = mvpolyPolyDef_1106 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvpoly_poly_eq_lem_2556 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvpolyPolyMvpolyDef_82 ρ u m i)) = mvpolyPolyMvpolyDef_82 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvpolyPolyMvpolyDef_82, map_rename]
  · simp [mvpolyPolyMvpolyDef_82]

private theorem polynomial_rings_prop_of_prod_lem_4 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open WittSubspaceNs908.WittSubspaceNs10.CoreArithmeticNs2554 in
theorem LogStruct50 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    artinGaloisDef_40 e₀ (wittSubspaceDef_166 B k) F ≤ J →
    2 ≤ finrankExpDef_2 F ∧ 0 < J ∧ artinGaloisDef_40 e₀ (B (wittSubspaceDef_442 k)) F ≤ 2 * J ∧
    (B (wittSubspaceDef_442 k) : ℝ) * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ J ∧ Real.log (9 * finrankExpDef_2 F) ≤ J / 4 := by
  intro F _ _ B k J hk matrix_eq_zero_lem_168
  obtain ⟨hb, hmono, -, polynomial_rings_le_of_mvpoly_poly_lem_152, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (wittSubspaceDef_442 k) := Nat.cast_nonneg _
  have hq : (wittSubspaceDef_166 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (wittSubspaceDef_442 k) + 1) := by
    simp only [wittSubspaceDef_166, wittSubspaceDef_442]
    push_cast
    ring
  have polynomial_rings_eq_lem_774 : 100 * ((B (wittSubspaceDef_442 k) : ℝ) + 1) ≤ wittSubspaceDef_166 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (wittSubspaceDef_442 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have norm_le_lem_540 : 100 * (k : ℝ) ≤ wittSubspaceDef_166 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_eq_hyp_3920 := polynomial_rings_le_of_mvpoly_poly_lem_152 (wittSubspaceDef_166 B k) 1 he
  rw [pow_one] at h_eq_hyp_3920
  have hab : 0 ≤ Real.log (finrank ℚ F) * discrFinrankLogDef_4 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤ (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    nlinarith
  have h_ideal_hyp_104 : (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤ J := by
    linarith
  have h_eq_hyp_1520 : 100 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
      (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hμ := finrank_lt_lem_4 F
  have h_eq_hyp_1946 := finrank_log_eq_lem_8 F
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_le_hyp_360 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExpDef_2 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have val_fld_5668 : Real.log (9 * finrankExpDef_2 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_lt_hyp_1466, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hb
    unfold finrankExpDef_2
    nlinarith
  · have hle : B (wittSubspaceDef_442 k) ≤ wittSubspaceDef_166 B k := by
      have : (B (wittSubspaceDef_442 k) : ℝ) ≤ wittSubspaceDef_166 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (wittSubspaceDef_442 k) : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
        (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
        (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem polynomial_rings_eq_lem_3726 (hE : InfPlaceIdealNormIdealStruct18) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsNormLePred18 F ι κ) e₀ n (3 * a) B) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsWittSubspaceNeZeroPred20 F ι κ) e₀ n a (wittSubspaceDef_166 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak matrix_eq_zero_lem_168
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_matrix_hyp_10
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_lt_hyp_1466, h_finrank_le_hyp_52, hB', h_lt_hyp_880, val_fld_5750⟩ := LogStruct50 he F B k J hk matrix_eq_zero_lem_168
  have h_mem_hyp_3572 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm (z (u j)) ≤ logNorm U ∧
      logHeightFinrankDef_2 U ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧ logHeightFinrankDef_2 V ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧
      logHeightFinrankDef_2 m ≤ Real.log (9 * finrankExpDef_2 F ^ 2) ∧ logNorm m ≤ Real.log (9 * finrankExpDef_2 F ^ 2) :=
    fun j => witt_subspace_eq_lem_2600 (witt_subspace_ne_zero_lem_82 hE) witt_subspace_le_lem_204 F (z (u j)) (hu j j.2).2.1
  choose U V m h_step_hyp_23868 using h_mem_hyp_3572
  have h_le_hyp_14978 : k ≤ wittSubspaceDef_442 k := by unfold wittSubspaceDef_442; nlinarith
  have h_le_hyp_874 : 3 * k ≤ wittSubspaceDef_442 k := by unfold wittSubspaceDef_442; nlinarith
  have h_card_le_hyp_66 : Fintype.card (WittSubspaceStruct70 ι s) ≤ 3 * a := by
    simp only [WittSubspaceStruct70, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_card_hyp_152 : Fintype.card (WittSubspaceStruct158 κ s) ≤ 3 * a := by
    simp only [WittSubspaceStruct158, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (wittSubspaceDef_442 k) ≤ wittSubspaceDef_166 B k := by
    unfold wittSubspaceDef_166 wittSubspaceDef_442
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_finrank_log_le_lem_8 := abs_eq_lem_46 F ι s J z u τ U V h_lt_hyp_1466 val_fld_5750 hz fun j => ⟨(h_step_hyp_23868 j).2.2.2.2.1, (h_step_hyp_23868 j).2.2.2.2.2.1⟩
  have polynomial_rings_eq_lem_5442 := tot_deg_abs_eq_lem F ι κ s k (wittSubspaceDef_166 B k) (B (wittSubspaceDef_442 k)) J z ρ u U V m hk hQ h_lt_hyp_1466 hρ fun j =>
    ⟨(h_step_hyp_23868 j).1, (mul_le_mul_of_nonneg_left (h_step_hyp_23868 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_step_hyp_41052⟩ := core_arithmetic_le_lem_6450 F ι s k J z u g γ M U V m hk hs h_lt_hyp_1466 h_lt_hyp_880
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_matrix_hyp_10
    fun j => ⟨(h_step_hyp_23868 j).2.1, (h_step_hyp_23868 j).2.2.1, (h_step_hyp_23868 j).2.2.2.1, (h_step_hyp_23868 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_step_hyp_14332⟩ := hB F (WittSubspaceStruct70 ι s) (WittSubspaceStruct158 κ s) s (wittSubspaceDef_442 k) (2 * J) h_card_le_hyp_66 h_card_hyp_152
    (by omega) (by omega) h_finrank_le_hyp_52 (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_finrank_log_le_lem_8 polynomial_rings_eq_lem_5442 hst hM' h_step_hyp_41052
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_le_hyp_14978 hkp, ?_⟩
  rw [polynomial_rings_eq_lem_2544, mvpoly_poly_eq_lem_2556] at h_step_hyp_14332
  refine witt_subspace_prop_lem_514 matrix_linear_le_lem_1908 polynomial_rings_eq_lem_1960 (witt_subspace_eq_lem_2678 polynomial_rings_eq_lem_1960 polynomial_rings_eq_lem_6334) coeff_eq_lem_588 polynomial_rings_eq_lem_6334 witt_subspace_eq_lem_480
    mvpoly_poly_abs_eq_lem_26 p ι κ n s k (wittSubspaceDef_442 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_le_hyp_874 ?_ (fun j hj => (hu j hj).1) h_step_hyp_14332
  have mvpoly_poly_tot_deg_le_lem_206 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact polynomial_rings_prop_of_prod_lem_4 _ mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
