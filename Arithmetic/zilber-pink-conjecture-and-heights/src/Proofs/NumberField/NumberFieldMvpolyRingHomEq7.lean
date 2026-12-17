import Proofs.NumberField.NumberFieldPlaceMvpoly2
import Proofs.WittVector.WittMvpolySubmodule29
import Proofs.NumberField.NumberFieldMvpolyRingHom2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

private theorem of_ring_hom_lem_77 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (auxDef_10818 z U V l)) = auxDef_10818 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvpoly_of_ring_hom_lem_8 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvpolyDef_63 ρ u m i)) = mvpolyDef_63 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvpolyDef_63, map_rename]
  · simp [mvpolyDef_63]

private theorem of_prod_lem_3 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

theorem aux_lem_11330 (hP : numberFieldRingHomComplexDef_3) (hN : numberFieldLogDef_25) (h_step_40194 : numberFieldLogDef_30) (h_step_16026 : numberFieldMvpolyEvalDef_4)
    (hSt : numberFieldRingHomComplexDef_19) (hK : mvpolyPrimeDef_14) : auxDef_3107 := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs aux_sym_5952
  intro z ρ u g τ γ M hz hρ hu hM h_step_19980
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_step_35628, h_step_16030, hB', h_step_22207, aux_sym_9456⟩ := hN F B k J hk aux_sym_5952
  have h_step_46044 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ aux_sym_4393 (z (u j)) ≤ aux_sym_4393 U ∧
      aux_sym_2211 U ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧ aux_sym_2211 V ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧
      aux_sym_2211 m ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ∧ aux_sym_4393 m ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m h_step_21153 using h_step_46044
  have h_step_54400 : k ≤ auxDef_5527 k := by unfold auxDef_5527; nlinarith
  have h_step_3084 : 3 * k ≤ auxDef_5527 k := by unfold auxDef_5527; nlinarith
  have h_step_10088 : Fintype.card (auxDef_3217 ι s) ≤ auxDef_5527 k := by
    simp only [auxDef_3217, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_step_46564 : Fintype.card (auxDef_6829 κ s) ≤ auxDef_5527 k := by
    simp only [auxDef_6829, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (auxDef_5527 k) ≤ auxDef_1681 B k := by
    unfold auxDef_1681 auxDef_5527
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have aux_sym_2965 := h_step_40194 F ι s J z u τ U V h_step_35628 aux_sym_9456 hz fun j => ⟨(h_step_21153 j).2.2.2.2.1, (h_step_21153 j).2.2.2.2.2.1⟩
  have aux_sym_8119 := h_step_16026 F ι κ s k (auxDef_1681 B k) (B (auxDef_5527 k)) J z ρ u U V m hk hQ h_step_35628 hρ fun j =>
    ⟨(h_step_21153 j).1, (mul_le_mul_of_nonneg_left (h_step_21153 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_step_36249⟩ := hSt F ι s k J z u g γ M U V m hk hs h_step_35628 h_step_22207
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_step_19980
    fun j => ⟨(h_step_21153 j).2.1, (h_step_21153 j).2.2.1, (h_step_21153 j).2.2.2.1, (h_step_21153 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_step_12634⟩ := hB F (auxDef_3217 ι s) (auxDef_6829 κ s) n s (auxDef_5527 k) (2 * J) h_step_10088 h_step_46564 hn
    (hnk.trans h_step_54400) (hs.trans h_step_54400) h_step_16030 (auxDef_10818 z U V) (mvpolyDef_63 ρ u m) (auxDef_12958 u s) g (auxDef_6204 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) aux_sym_2965 aux_sym_8119 hst hM' h_step_36249
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_step_54400 hkp, ?_⟩
  rw [of_ring_hom_lem_77, mvpoly_of_ring_hom_lem_8] at h_step_12634
  refine hK p ι κ n s k (auxDef_5527 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_step_3084 ?_ (fun j hj => (hu j hj).1) h_step_12634
  have aux_sym_8200 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact of_prod_lem_3 _ aux_sym_8200

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
