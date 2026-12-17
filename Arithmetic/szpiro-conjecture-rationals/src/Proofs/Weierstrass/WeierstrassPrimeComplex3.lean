module
public import Proofs.Weierstrass.WeierstrassMatrixDet

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma of_prime_lem_80 {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (aux_sym_6589 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr aux_sym_6142), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := aux_sym_6589 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_le_lem_401 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma aux_le_lem_5738 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma of_weierstrass_prime_lem_4 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ aux_sym_5228 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold aux_sym_5228 prodDef_40
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

theorem aux_lem_7948 : auxDef_5798 := by
  intro h_step_56114 hCoeff h_step_22239 h_step_38537 h_step_37329 h_step_35719 h_step_11312 h_step_17552 h_step_8240 δ hδ
  obtain ⟨C₁, hC₁⟩ := h_step_37329
  obtain ⟨C₂, hC₂⟩ := h_step_11312
  obtain ⟨C₃, h_step_28926⟩ := h_step_17552 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, h_step_30400⟩ := h_step_8240 (δ / 4) (by positivity)
  refine ⟨3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2) * C₃ / c₄, ?_⟩
  intro W L M f G θ hW hG hθ Ω h_step_54887 r hr aux_sym_4939 n hn aux_sym_1930
  obtain ⟨hΔ, aux_sym_2099, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrassPrimeDef_23 W a := h_step_56114 W hΔ aux_sym_2099
  have hR : cardDef_11 a := hCoeff W a hE
  obtain ⟨c, hc1, h_step_43568, h_step_48520⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, aux_sym_2101, h_step_5770, h_step_25284⟩ := hC₂ M hM
  have hNM : aux_sym_5228 W ∣ M := h_step_38537 W M f a hΔ hE hf
  have h_step_54698 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_step_5770 (dvd_trans (of_weierstrass_prime_lem_4 aux_sym_2101 hΔ h) hNM)
  obtain ⟨γ, hγ, h_step_25849⟩ := h_step_35719 W M l f a G hM hE hf hG aux_sym_2101 h_step_5770 h_step_54698
  obtain ⟨h_step_12154, h_step_37723⟩ := aux_le_lem_5738 aux_sym_2101.two_le ((h_step_22239 W l aux_sym_2101).1 h_step_54698)
  set t : ℤ := (l : ℤ) + 1 - aux_sym_1277 W l with ht
  have hmem := h_step_48520 γ hγ I
  rw [← h_step_25849] at hmem
  have h_step_38824 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_step_54887 _).mp h_step_38824
  have h_step_16064 : Ω ≠ 0 := by
    rintro rfl
    apply aux_sym_4939
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply aux_sym_4939
    rw [hr]
    simp
  have h_step_53081 : (c : ℝ) * t * r = k := mul_right_cancel₀ h_step_16064 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_step_12154.le]
  have h_step_53201 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_step_39428 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_step_53201]
      exact h_step_53081
    exact_mod_cast this
  have hdvd := of_prime_lem_80 aux_sym_1930 hm0 hr0 h_step_39428 hn
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_step_39428]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr aux_sym_6142) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_49339 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_step_26016 : 0 < |Ω| := abs_pos.mpr h_step_16064
  have aux_sym_10062 : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have aux_sym_9143 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_step_53081, ← h_step_53201, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_step_44391 : |Ω| ≠ 0 := h_step_26016.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_49339, aux_sym_9143]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_7333 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have h_step_12040 : 0 ≤ C₁ := by
    by_contra h
    rw [not_le] at h
    have : (c : ℝ) ≥ 1 := by exact_mod_cast hc1
    nlinarith
  have h_step_35402 : 0 ≤ C₂ := by
    by_contra h
    rw [not_le] at h
    have : (l : ℝ) ≥ 2 := by exact_mod_cast aux_sym_2101.two_le
    nlinarith
  have hmb : (m : ℝ) ≤ 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have aux_sym_393 : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_step_37723
    have aux_sym_446 : (c : ℝ) * l ≤ (C₁ * log (2 * M)) * (C₂ * log (2 * M)) :=
      mul_le_mul h_step_43568 h_step_25284 (Nat.cast_nonneg _) (by positivity)
    have aux_sym_5417 := log_le_lem_401 hM1 hδ
    rw [h_step_53201]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left aux_sym_393 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((C₁ * log (2 * M)) * (C₂ * log (2 * M))) := by linarith
      _ = 3 * C₁ * C₂ * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have h_step_4260 : ‖G 1‖ ≤ C₃ * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_step_28926 M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero] at this
  have aux_sym_6804 : (0 : ℝ) < aux_sym_5228 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hNM hM
  have h_step_41110 : (aux_sym_5228 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have h_step_54676 : |Ω|⁻¹ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have h_step_6662 : (Ω : ℂ) ∈ L.lattice := (h_step_54887 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_step_30400 W hΔ aux_sym_2099).2 L hL (Ω : ℂ) h_step_6662 (Complex.ofReal_ne_zero.mpr h_step_16064)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos aux_sym_6804 h_step_41110 (by linarith)
    have h3 : c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ |Ω| :=
      le_trans (mul_le_mul_of_nonneg_left h2 hc₄.le) h1
    have h4 : 0 < c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h3
      _ = (M : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg aux_sym_7333.le]
        field_simp
  have aux_sym_5406 : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add aux_sym_7333, ← rpow_add aux_sym_7333]
    congr 1
    ring
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := aux_sym_10062
    _ ≤ (3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C₃ * (M : ℝ) ^ (θ + δ / 4)) * ((M : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb h_step_4260 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          h_step_54676 (inv_nonneg.mpr h_step_26016.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) h_step_4260)
    _ = 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2) * C₃ / c₄ * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [aux_sym_5406]
        ring

end AuxNs3019
