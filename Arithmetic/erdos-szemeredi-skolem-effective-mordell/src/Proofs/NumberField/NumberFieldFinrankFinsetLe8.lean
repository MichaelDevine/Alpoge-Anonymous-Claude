module
public import Proofs.Finset.FinsetCardSumLe8
public import Proofs.General.AuxLemmas740

@[expose] public section

noncomputable section

open NumberField Module
open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

private lemma finset_sum_le_lem_46 (d D : ℕ) (hD : 1 ≤ D) :
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤
      ((d * 2 ^ ((d + 1) * d) + 1 : ℕ) : ℝ) * (D : ℝ) ^ (d * 2 ^ ((d + 1) * d) + 1) := by
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have h_step_12338 : ∀ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have aux_sym_8526 : i < d := Finset.mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ Finset.range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (Finset.sum_le_sum h_step_12338)
    _ = (c : ℝ) * (D : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
        push_cast
        ring

private lemma aux_le_lem_10329 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b d : ℕ} (hd : d ≤ G^[i] b) :
    d * 2 ^ ((d + 1) * d) + 1 ≤ G^[i + 5] b := by
  have h1 : d + 1 ≤ G^[i + 1] b := hG.aux_le_lem_105 hd
  have h2 : (d + 1) * d ≤ G^[i + 2] b := hG.aux_sym_351 h1 (hG.up hd (by omega))
  have h3 : 2 ^ ((d + 1) * d) ≤ G^[i + 3] b := hG.aux_sym_1341 h2
  have h4 : d * 2 ^ ((d + 1) * d) ≤ G^[i + 4] b := hG.aux_sym_351 (hG.up hd (by omega)) h3
  exact hG.aux_le_lem_105 h4

theorem finrank_le_of_number_field_lem_7 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} (K : Type) [Field K] [NumberField K]
    (hd : finrank ℚ K ≤ G^[i] b) :
    ∃ κ : ℝ, 1 ≤ κ ∧ κ ≤ (G^[i + 6] b : ℕ) * ((discr K).natAbs : ℝ) ^ G^[i + 6] b ∧ placeDef_29 K κ ∧
      placeDef_26 K (⌈8 * κ⌉₊ ^ finrank ℚ K) := by
  obtain ⟨θ, hθ, hH⟩ := aux_lem_22486 K
  have hD1 : (1 : ℝ) ≤ (discr K).natAbs := le_of_number_field_lem_78 K
  have hD : 1 ≤ (discr K).natAbs := by exact_mod_cast hD1
  set d := finrank ℚ K
  set c := d * 2 ^ ((d + 1) * d) + 1
  have hc : c ≤ G^[i + 6] b := hG.up (aux_le_lem_10329 hG hd) (by omega)
  refine ⟨1 + ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j, ?_, ?_,
    aux_lem_9873 aux_lem_17573 K θ _ hθ hH,
    aux_lem_1637 aux_lem_17573 K θ _ hθ hH⟩
  · have : 0 ≤ ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · refine (finset_sum_le_lem_46 d _ hD).trans ?_
    have hc' : (c : ℝ) ≤ (G^[i + 6] b : ℕ) := by exact_mod_cast hc
    gcongr

end aux_sym_5167.aux_sym_3096.AuxNs3460
