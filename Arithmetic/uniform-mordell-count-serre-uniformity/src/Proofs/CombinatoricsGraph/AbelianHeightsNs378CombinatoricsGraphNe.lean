module

public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2
public import Proofs.AbelianHeights.AbelianHeightsNs378FinrankLt100

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Real AbcStatement Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402

private lemma combinatorics_graph_ne_of_inj_lem {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : IsNcardAbsEqZeroPred4 σ S B) {e : Fin M → K}
    (he : Function.Injective e) (artin_galois_eq_lem_10008 : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨artin_galois_eq_lem_10008 i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma combinatorics_graph_le_lem_3132 {h J M T r r' D : ℝ} (hh : 0 ≤ h) (matrix_eq_zero_lem_168 : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have val_fld_2864 : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ val_fld_2864 (by norm_num)]
  nlinarith

private lemma combinatorics_graph_le_lem_3020 {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh matrix_eq_zero_lem_168)]

theorem combinatorics_graph_eq_lem_1494 : IsPolynomialRingsLePred12 := by
  intro h_mem_hyp_3038 h_step_hyp_37360 h_eq_hyp_8354 h_step_hyp_6262 B m t R C hB hm h_step_hyp_52586 h_step_hyp_43502 K _ _ σ S e J hK hS h_lt_hyp_1852 he artin_galois_eq_lem_10008
    matrix_eq_zero_lem_168 h_step_hyp_2564
  obtain ⟨P, hP0, hPdeg, hPe, h_step_hyp_53556⟩ :=
    h_mem_hyp_3038 (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) h_step_hyp_2564
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have matrix_linear_eq_zero_lem_1192 : IsPrimeSpectrumInjNeZeroPred (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, h_step_hyp_41356⟩ := h_step_hyp_43502 K e (σ ∘ e) _ hK he matrix_linear_eq_zero_lem_1192 hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := combinatorics_graph_ne_of_inj_lem hB h_lt_hyp_1852 he.1 artin_galois_eq_lem_10008
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : sumDef_416 e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc sumDef_416 e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => h_step_hyp_2564 a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_coeff_eq_hyp_52 : sumDef_416 (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [sumDef_416, finrank_lt_lem_100] using witt_subspace_prop_of_mvpoly_poly_lem_138
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (artin_galois_eq_lem_10008 i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, h_step_hyp_10702⟩ :=
    h_eq_hyp_8354 K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := log_height_le_lem_88 x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [h_step_hyp_6262 K (e i) hK hi, h_step_hyp_2564 i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast h_step_hyp_52586
  have h_not_hyp_154 := combinatorics_graph_le_lem_3132 hhx matrix_eq_zero_lem_168 witt_subspace_prop_of_mvpoly_poly_lem_138 h_coeff_eq_hyp_52 hdisc (Nat.cast_nonneg _) hT
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsValExistsPred58 e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := h_step_hyp_53556 x
    push_cast at hP
    linarith [h_step_hyp_37360 K σ (m ^ 2) e x P hsq hPe hPx]
  have h_eq_hyp_4400 := combinatorics_graph_le_lem_3020 (by exact_mod_cast hm) hhx (by linarith) polynomial_rings_eq_of_mvpoly_poly_lem_560
  push_cast at h_step_hyp_10702 h_not_hyp_154 ⊢
  linarith [Real.log_two_lt_d9]

end Corollaries.AbelianHeightsNs378
