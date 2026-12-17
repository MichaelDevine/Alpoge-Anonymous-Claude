import Proofs.General.AuxLemmas389
import Proofs.NumberField.NumberFieldMvpolyFinrank37

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 MvPolynomial NumberField aux_sym_349 Module AuxNs5223.AuxNs42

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

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open AuxNs5223.AuxNs42.AuxNs4368 in
theorem number_field_log_le_lem_6 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    aux_sym_217 e₀ (auxDef_1681 B k) F ≤ J →
    2 ≤ numberFieldFinrankExpDef_4 F ∧ 0 < J ∧ aux_sym_217 e₀ (B (auxDef_5527 k)) F ≤ 2 * J ∧
    (B (auxDef_5527 k) : ℝ) * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ J ∧ Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ J / 4 := by
  intro F _ _ B k J hk aux_sym_5952
  obtain ⟨hb, hmono, -, aux_sym_8976, -⟩ := aux_sym_6226 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (auxDef_5527 k) := Nat.cast_nonneg _
  have hq : (auxDef_1681 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (auxDef_5527 k) + 1) := by
    simp only [auxDef_1681, auxDef_5527]
    push_cast
    ring
  have aux_sym_1386 : 100 * ((B (auxDef_5527 k) : ℝ) + 1) ≤ auxDef_1681 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (auxDef_5527 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have aux_sym_5010 : 100 * (k : ℝ) ≤ auxDef_1681 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_step_22160 := aux_sym_8976 (auxDef_1681 B k) 1 he
  rw [pow_one] at h_step_22160
  have hab : 0 ≤ Real.log (finrank ℚ F) * numberFieldFinrankLogDef_102 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F ≤ (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    nlinarith
  have h_step_38416 : (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤ J := by
    linarith
  have h_step_8840 : 100 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
      (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_35628 : 0 < J := by linarith
  have hμ := lt_of_number_field_lem F
  have h_step_11020 := finrank_log_eq_of_number_field_lem_5 F
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_step_17969 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have aux_sym_9303 : Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_step_35628, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hb
    unfold numberFieldFinrankExpDef_4
    nlinarith
  · have hle : B (auxDef_5527 k) ≤ auxDef_1681 B k := by
      have : (B (auxDef_5527 k) : ℝ) ≤ auxDef_1681 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (auxDef_5527 k) : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
        (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
        (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem aux_lem_16694 (hE : numberFieldPlaceProdDef_3) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : numberFieldCardDef_3 (fun F _ _ ι κ _ _ => ringHomComplexNormDef_6 F ι κ) e₀ n (3 * a) B) :
    numberFieldCardDef_3 (fun F _ _ ι κ _ _ => auxDef_7476 F ι κ) e₀ n a (auxDef_1681 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak aux_sym_5952
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_step_19980
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_step_35628, h_step_16030, hB', h_step_22207, aux_sym_9456⟩ := number_field_log_le_lem_6 he F B k J hk aux_sym_5952
  have h_step_46044 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ aux_sym_4393 (z (u j)) ≤ aux_sym_4393 U ∧
      aux_sym_2211 U ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧ aux_sym_2211 V ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧
      aux_sym_2211 m ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ∧ aux_sym_4393 m ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) :=
    fun j => aux_lem_24272 (aux_lem_9727 hE) aux_lem_5738 F (z (u j)) (hu j j.2).2.1
  choose U V m h_step_21153 using h_step_46044
  have h_step_54400 : k ≤ auxDef_5527 k := by unfold auxDef_5527; nlinarith
  have h_step_3084 : 3 * k ≤ auxDef_5527 k := by unfold auxDef_5527; nlinarith
  have h_step_10088 : Fintype.card (auxDef_3217 ι s) ≤ 3 * a := by
    simp only [auxDef_3217, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_step_46564 : Fintype.card (auxDef_6829 κ s) ≤ 3 * a := by
    simp only [auxDef_6829, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (auxDef_5527 k) ≤ auxDef_1681 B k := by
    unfold auxDef_1681 auxDef_5527
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have aux_sym_2965 := aux_lem_865 F ι s J z u τ U V h_step_35628 aux_sym_9456 hz fun j => ⟨(h_step_21153 j).2.2.2.2.1, (h_step_21153 j).2.2.2.2.2.1⟩
  have aux_sym_8119 := aux_lem_5491 F ι κ s k (auxDef_1681 B k) (B (auxDef_5527 k)) J z ρ u U V m hk hQ h_step_35628 hρ fun j =>
    ⟨(h_step_21153 j).1, (mul_le_mul_of_nonneg_left (h_step_21153 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_step_36249⟩ := aux_lem_31604 F ι s k J z u g γ M U V m hk hs h_step_35628 h_step_22207
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_step_19980
    fun j => ⟨(h_step_21153 j).2.1, (h_step_21153 j).2.2.1, (h_step_21153 j).2.2.2.1, (h_step_21153 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_step_12634⟩ := hB F (auxDef_3217 ι s) (auxDef_6829 κ s) s (auxDef_5527 k) (2 * J) h_step_10088 h_step_46564
    (by omega) (by omega) h_step_16030 (auxDef_10818 z U V) (mvpolyDef_63 ρ u m) (auxDef_12958 u s) g (auxDef_6204 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) aux_sym_2965 aux_sym_8119 hst hM' h_step_36249
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_step_54400 hkp, ?_⟩
  rw [of_ring_hom_lem_77, mvpoly_of_ring_hom_lem_8] at h_step_12634
  refine aux_lem_17051 aux_lem_25575 aux_lem_9055 (aux_lem_24976 aux_lem_9055 aux_lem_28312) aux_lem_18723 aux_lem_28312 aux_lem_4861
    aux_lem_10393 p ι κ n s k (auxDef_5527 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_step_3084 ?_ (fun j hj => (hu j hj).1) h_step_12634
  have aux_sym_8200 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact of_prod_lem_3 _ aux_sym_8200

end aux_sym_5167.aux_sym_10058.AuxNs21
