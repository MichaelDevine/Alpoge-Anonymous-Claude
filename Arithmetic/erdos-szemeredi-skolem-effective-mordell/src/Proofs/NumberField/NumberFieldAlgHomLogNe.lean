module

public import Proofs.NumberField.NumberFieldMvpolyFinrank92
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq4

@[expose] public section

namespace AuxNs3019.AuxNs4487

open NumberField Module Real aux_sym_4157 AuxNs3019.AuxNs1254 AuxNs3019.AuxNs2440

private lemma ne_of_number_field_alg_hom_lem {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : algHomDef_250 σ S B) {e : Fin M → K}
    (he : Function.Injective e) (aux_sym_10470 : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨aux_sym_10470 i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma aux_le_lem_10515 {h J M T r r' D : ℝ} (hh : 0 ≤ h) (aux_sym_5952 : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have aux_sym_4786 : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ aux_sym_4786 (by norm_num)]
  nlinarith

private lemma aux_le_lem_10232 {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (aux_sym_5952 : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh aux_sym_5952)]

theorem aux_lem_8404 : auxDef_960 := by
  intro h_step_39153 h_step_32982 h_step_47938 h_step_5468 B m t R C hB hm h_step_46554 h_step_38415 K _ _ σ S e J hK hS h_step_44751 he aux_sym_10470
    aux_sym_5952 h_step_2215
  obtain ⟨P, hP0, hPdeg, hPe, h_step_47406⟩ :=
    h_step_39153 (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) h_step_2215
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have aux_sym_7719 : auxDef_10889 (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, h_step_36500⟩ := h_step_38415 K e (σ ∘ e) _ hK he aux_sym_7719 hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := ne_of_number_field_alg_hom_lem hB h_step_44751 he.1 aux_sym_10470
  have aux_sym_5102 : aux_sym_7000 e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc aux_sym_7000 e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => h_step_2215 a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_47028 : aux_sym_7000 (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [aux_sym_7000, eq_of_alg_hom_lem_259] using aux_sym_5102
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (aux_sym_10470 i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, h_step_9400⟩ :=
    h_step_47938 K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := aux_sym_6339 x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [h_step_5468 K (e i) hK hi, h_step_2215 i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast h_step_46554
  have h_step_39585 := aux_le_lem_10515 hhx aux_sym_5952 aux_sym_5102 h_step_47028 hdisc (Nat.cast_nonneg _) hT
  have aux_sym_4595 : expDef_48 e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := h_step_47406 x
    push_cast at hP
    linarith [h_step_32982 K σ (m ^ 2) e x P hsq hPe hPx]
  have h_step_25129 := aux_le_lem_10232 (by exact_mod_cast hm) hhx (by linarith) aux_sym_4595
  push_cast at h_step_9400 h_step_39585 ⊢
  linarith [Real.log_two_lt_d9]

end AuxNs3019.AuxNs4487
