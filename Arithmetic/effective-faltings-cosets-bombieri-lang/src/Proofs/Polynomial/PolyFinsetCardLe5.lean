module
public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Proofs.NumberField.NumberFieldPlaceIdealEq9
public import Proofs.NumberField.NumberFieldFinrankLog34
public import Proofs.General.AuxLemmas1140

@[expose] public section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_1808 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.aux_le_lem_4309 g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.aux_sym_266 (hG.1.aux_sym_582 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.aux_sym_351 (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.aux_le_lem_6 h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.aux_sym_351 (by omega) (by omega)
  exact hG.le (hG.1.aux_sym_266 (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem aux_lem_2168 : auxDef_6467 := by
  intro G G' hG h_step_39849 h_step_40890 aux_sym_1515 g F _ _ τ T p A B hF hT hp hpT hpg hAn h_step_6099 hA hB hAB z hz hL
  have h_step_4125 : ∀ ρ ∈ algHomFinsetDef_11 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [aux_sym_6345 F τ]
      exact hpg i
  have hR : (algHomFinsetDef_11 τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast aux_le_lem_1808 hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases h_step_27280 : z ∈ algHomFinsetDef_11 τ p
  · linarith [h_step_4125 z h_step_27280]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have aux_sym_8976 := h_step_39849 g F hF (g + 40) (algHomFinsetDef_11 τ p) (by omega) (by omega)
    (fun ρ hρ => (h_step_4125 ρ hρ).trans hg₁) z h_step_27280
  have aux_sym_10764 := h_step_40890 (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) h_step_27280 hL
  have h_step_51729 := aux_sym_1515 (g + 40) 10 F A B (by omega) hAn h_step_6099 (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [aux_sym_6345 F τ] at aux_sym_10764 h_step_51729
  set R := algHomFinsetDef_11 τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [aux_lem_9463 F z (p i), hpg i, Real.log_two_lt_d9]
  have h_step_9086 : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ h_step_34143 ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [aux_lem_9463 F z ρ, h_step_4125 ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff h_step_9086
  rw [hcard] at aux_sym_8976
  push_cast at aux_sym_8976 h_step_51729
  have hh := aux_lem_2153 F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have h_step_6029 : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end AuxNs3019.AuxNs1893
