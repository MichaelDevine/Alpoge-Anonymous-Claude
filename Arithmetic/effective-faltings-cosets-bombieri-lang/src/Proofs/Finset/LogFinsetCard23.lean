module

public import Proofs.NumberField.NumberFieldFinrankAlgHom8
public import Proofs.NumberField.NumberFieldPlaceIdealEq9
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_4157 aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_7501 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : aux_sym_6190 e t) (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem aux_lem_5696 : auxDef_1452 := by
  intro G G' hL aux_sym_8200 h_step_40890 g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.aux_le_lem_6 (hG.aux_le_lem_9459 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.aux_le_lem_2123 _)
  have h_step_17156 : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.aux_le_lem_4309 g)) (by norm_num)
  have h_step_26588 : 16 * G (g + 4) ≤ G' g := hL.le (hG.aux_sym_351 h_step_17156 hB) (by norm_num)
  have h_step_52882 : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have h_step_42889 := aux_sym_6345 F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans h_step_26588
    exact (hph i).trans this
  push Not at hz
  have h_step_2415 : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have h_step_25136 : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have h_step_19443 : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have h_step_38865 := aux_sym_8200 (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans h_step_52882)
    (by simpa [h_step_42889] using fun i => (hph i).trans h_step_52882) z h_step_2415 (τ z) h_step_25136
  rcases h_step_38865 with hex | h_step_38865
  · exact Or.inl (aux_lem_7501 hex (by omega))
  right
  have h_step_46996 := h_step_40890 (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans h_step_52882) (fun i => by rw [h_step_42889]; exact (hph i).trans h_step_52882) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, h_step_42889] at h_step_46996
  rw [hcard, h_step_19443, h_step_42889] at h_step_38865
  have hdiff : ∑ i, aux_sym_4157.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (AuxNs3019.log_le_lem_657 z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have h_step_55810 : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := AuxNs3019.aux_sym_6339 z
  have h_step_16847 : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right h_step_55810 hh
  have h_step_49886 : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast h_step_26588
  have aux_sym_5417 := Real.log_two_lt_d9
  push_cast at h_step_38865 h_step_46996 hfin
  linarith

end AuxNs3019.AuxNs1893
