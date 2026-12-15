import Proofs.WittSubspace.WittSubspaceNs10InfPlaceIdeal
import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90
import Proofs.PolynomialRings.WittSubspaceNs10LogStruct48

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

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

theorem polynomial_rings_prop_lem_698 (hP : LogNormStruct) (hN : LogStruct32) (h_step_hyp_45532 : LogStruct48) (h_step_hyp_18126 : MvpolyPolyStruct178)
    (hSt : LogNormStruct6) (hK : IsMvpolyPolyPrimeLePred18) : IsWittSubspaceEqPred360 := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs matrix_eq_zero_lem_168
  intro z ρ u g τ γ M hz hρ hu hM h_matrix_hyp_10
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_lt_hyp_1466, h_finrank_le_hyp_52, hB', h_lt_hyp_880, val_fld_5750⟩ := hN F B k J hk matrix_eq_zero_lem_168
  have h_mem_hyp_3572 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm (z (u j)) ≤ logNorm U ∧
      logHeightFinrankDef_2 U ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧ logHeightFinrankDef_2 V ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧
      logHeightFinrankDef_2 m ≤ Real.log (9 * finrankExpDef_2 F ^ 2) ∧ logNorm m ≤ Real.log (9 * finrankExpDef_2 F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m h_step_hyp_23868 using h_mem_hyp_3572
  have h_le_hyp_14978 : k ≤ wittSubspaceDef_442 k := by unfold wittSubspaceDef_442; nlinarith
  have h_le_hyp_874 : 3 * k ≤ wittSubspaceDef_442 k := by unfold wittSubspaceDef_442; nlinarith
  have h_card_le_hyp_66 : Fintype.card (WittSubspaceStruct70 ι s) ≤ wittSubspaceDef_442 k := by
    simp only [WittSubspaceStruct70, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_card_hyp_152 : Fintype.card (WittSubspaceStruct158 κ s) ≤ wittSubspaceDef_442 k := by
    simp only [WittSubspaceStruct158, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (wittSubspaceDef_442 k) ≤ wittSubspaceDef_166 B k := by
    unfold wittSubspaceDef_166 wittSubspaceDef_442
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_finrank_log_le_lem_8 := h_step_hyp_45532 F ι s J z u τ U V h_lt_hyp_1466 val_fld_5750 hz fun j => ⟨(h_step_hyp_23868 j).2.2.2.2.1, (h_step_hyp_23868 j).2.2.2.2.2.1⟩
  have polynomial_rings_eq_lem_5442 := h_step_hyp_18126 F ι κ s k (wittSubspaceDef_166 B k) (B (wittSubspaceDef_442 k)) J z ρ u U V m hk hQ h_lt_hyp_1466 hρ fun j =>
    ⟨(h_step_hyp_23868 j).1, (mul_le_mul_of_nonneg_left (h_step_hyp_23868 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_step_hyp_41052⟩ := hSt F ι s k J z u g γ M U V m hk hs h_lt_hyp_1466 h_lt_hyp_880
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_matrix_hyp_10
    fun j => ⟨(h_step_hyp_23868 j).2.1, (h_step_hyp_23868 j).2.2.1, (h_step_hyp_23868 j).2.2.2.1, (h_step_hyp_23868 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_step_hyp_14332⟩ := hB F (WittSubspaceStruct70 ι s) (WittSubspaceStruct158 κ s) n s (wittSubspaceDef_442 k) (2 * J) h_card_le_hyp_66 h_card_hyp_152 hn
    (hnk.trans h_le_hyp_14978) (hs.trans h_le_hyp_14978) h_finrank_le_hyp_52 (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_finrank_log_le_lem_8 polynomial_rings_eq_lem_5442 hst hM' h_step_hyp_41052
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_le_hyp_14978 hkp, ?_⟩
  rw [polynomial_rings_eq_lem_2544, mvpoly_poly_eq_lem_2556] at h_step_hyp_14332
  refine hK p ι κ n s k (wittSubspaceDef_442 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_le_hyp_874 ?_ (fun j hj => (hu j hj).1) h_step_hyp_14332
  have mvpoly_poly_tot_deg_le_lem_206 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact polynomial_rings_prop_of_prod_lem_4 _ mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
