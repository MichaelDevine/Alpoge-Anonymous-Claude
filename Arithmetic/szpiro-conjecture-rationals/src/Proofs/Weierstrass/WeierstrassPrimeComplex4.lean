module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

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

private lemma log_le_lem_656 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (1 / ((n : ℝ) + 1) / 2) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h := log_le_lem_401 hM aux_sym_6035
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have heq : 16 * 2 ^ (δ / 2) / δ ^ 2 = 16 * 2 ^ (δ / 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  rw [heq] at h
  have hMp : 0 ≤ M ^ (δ / 2) := by positivity
  have hn2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn2 hMp)]

theorem aux_lem_14152 : auxDef_6832 := by
  intro aux_sym_9701 lc C P h_step_56114 hCoeff h_step_22239 h_step_38537 h_step_37329 h_step_35719 h_step_11312 h_step_17552 h_step_8240 n W L M f G θ hW hG hθ
    Ω h_step_54887 r hr aux_sym_4939 q hq aux_sym_2439
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hidx : (1 : ℝ) / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [h_step_52427]
    push_cast
    field_simp
    ring
  obtain ⟨hΔ, aux_sym_2099, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrassPrimeDef_23 W a := h_step_56114 W hΔ aux_sym_2099
  have hR : cardDef_11 a := hCoeff W a hE
  obtain ⟨c, hc1, h_step_43568, h_step_48520⟩ := h_step_37329 W L M f a hΔ hL hM hE hf
  obtain ⟨l, aux_sym_2101, h_step_5770, h_step_25284⟩ := h_step_11312 M hM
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
  have hdvd := of_prime_lem_80 aux_sym_2439 hm0 hr0 h_step_39428 hq
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_step_39428]; simp)
  have h_step_51432 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr aux_sym_6142) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_49339 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_step_26016 : 0 < |Ω| := abs_pos.mpr h_step_16064
  have h_step_18359 : (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have aux_sym_9143 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_step_53081, ← h_step_53201, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_step_44391 : |Ω| ≠ 0 := h_step_26016.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_49339, aux_sym_9143]
      field_simp
    rw [heq]
    exact h_step_51432
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_7333 : (0 : ℝ) < M := by linarith
  have hmb : (m : ℝ) ≤ 3 * aux_sym_9701 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have aux_sym_393 : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_step_37723
    have aux_sym_446 : (c : ℝ) * l ≤ (aux_sym_9701 * log (2 * M)) * (lc * log (2 * M)) :=
      mul_le_mul h_step_43568 h_step_25284 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))
    have aux_sym_5417 := log_le_lem_656 hM1 n
    rw [h_step_53201]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left aux_sym_393 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((aux_sym_9701 * log (2 * M)) * (lc * log (2 * M))) := by linarith
      _ = 3 * aux_sym_9701 * lc * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * aux_sym_9701 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have h_step_4260 : ‖G 1‖ ≤ C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_step_17552 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero, hidx] at this
  have h_step_41110 : (aux_sym_5228 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hN1 : (1 : ℝ) ≤ aux_sym_5228 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have h_step_54676 : |Ω|⁻¹ ≤ P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_step_6662 : (Ω : ℂ) ∈ L.lattice := (h_step_54887 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_step_8240 (4 * n + 3) W hΔ aux_sym_2099).2 L hL (Ω : ℂ) h_step_6662 (Complex.ofReal_ne_zero.mpr h_step_16064)
    rw [Complex.norm_real, Real.norm_eq_abs, hidx] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos (by linarith) h_step_41110 (by linarith)
    have h3 := h2.trans h1
    have h_step_14710 : (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
      rw [← rpow_add aux_sym_7333]
      simp
    calc |Ω|⁻¹ = (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) * |Ω|⁻¹ := by
          rw [h_step_14710, one_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) * (P (4 * n + 3) * |Ω|) * |Ω|⁻¹ := by gcongr
      _ = P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h_step_26016.ne', mul_one, mul_comm]
  have aux_sym_5406 : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add aux_sym_7333, ← rpow_add aux_sym_7333]
    congr 1
    ring
  have h_step_8608 : (0 : ℝ) ≤ 3 * aux_sym_9701 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
    le_trans (Nat.cast_nonneg _) hmb
  unfold aux_sym_917
  push_cast
  calc (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := h_step_18359
    _ ≤ (3 * aux_sym_9701 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4)) *
          (P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hmb h_step_4260 (norm_nonneg _) h_step_8608) h_step_54676
          (inv_nonneg.mpr h_step_26016.le)
        exact mul_nonneg h_step_8608 (le_trans (norm_nonneg _) h_step_4260)
    _ = 96 * aux_sym_9701 * lc * ((n : ℝ) + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3) *
          (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [aux_sym_5406]
        ring

end AuxNs3019
