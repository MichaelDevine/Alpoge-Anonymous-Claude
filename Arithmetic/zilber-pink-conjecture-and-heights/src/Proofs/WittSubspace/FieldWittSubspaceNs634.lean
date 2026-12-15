module
public import Mathlib

@[expose] public section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped ENNReal NNReal nonZeroDivisors Pointwise

noncomputable section

namespace AnalyticZeroFree.Field

variable {L : Type*} [Field L] [NumberField L]

def WittSubspaceNs634 (χ : 𝓞 L → ℝ) : Prop :=
  ∀ a b : 𝓞 L, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b

theorem ideal_norm_ideal_finrank_exists_lem :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      house (α : L) ≤ (B * Ideal.absNorm J) ^ ((Module.finrank ℚ L : ℝ)⁻¹) := by
  classical
  set V : ℝ≥0∞ := MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis L)) *
    (2 : ℝ≥0∞) ^ (Module.finrank ℝ (mixedSpace L)) with h_step_hyp_56340
  have hV : V ≠ ⊤ := by
    have := minkowskiBound_lt_top L 1
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis] at this
    simpa [h_step_hyp_56340, mul_assoc] using this.ne
  set v : ℝ≥0 := V.toNNReal
  refine ⟨(v + 1 : ℝ≥0), by simp, fun J matrix_eq_zero_lem_168 => ?_⟩
  set n : ℕ := Ideal.absNorm J with hn
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by simpa [hn, Ideal.absNorm_eq_zero_iff] using matrix_eq_zero_lem_168
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr matrix_eq_zero_lem_168)
  set d := Module.finrank ℚ L
  have hd : 0 < d := Module.finrank_pos
  let R : ℝ≥0 := ((v + 1) * n) ^ ((d : ℝ)⁻¹)
  have hR : R ^ d = (v + 1) * n := by
    simp only [R]
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, inv_mul_cancel₀ (by positivity),
      NNReal.rpow_one]
  have h_ideal_norm_ideal_hyp : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 L)⁰ L) = n := by
    rw [FractionalIdeal.absNorm_eq' 1 J]
    · simp [hn]
    · simp [I, FractionalIdeal.coe_coeIdeal, IsLocalization.coeSubmodule]
  have artin_galois_eq_lem_782 : minkowskiBound L I = V * n := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis]
    simp only [Units.val_mk0, I] at h_ideal_norm_ideal_hyp ⊢
    rw [h_ideal_norm_ideal_hyp, h_step_hyp_56340]
    simp only [Rat.cast_natCast, ENNReal.ofReal_natCast]
    ring
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt (K := L) (I := I) (f := fun _ => R) (by
    rw [convexBodyLT_volume, artin_galois_eq_lem_782, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hR,
      ← ENNReal.coe_toNNReal hV]
    have h1 : (1 : ℝ≥0) ≤ convexBodyLTFactor L := one_le_convexBodyLTFactor L
    have : v * n < convexBodyLTFactor L * ((v + 1) * n) := by
      have hn' : (0 : ℝ≥0) < n := by exact_mod_cast Nat.pos_of_ne_zero core_arithmetic_le_lem_1142
      calc v * n < (v + 1) * n := by gcongr; exact lt_add_one v
        _ ≤ convexBodyLTFactor L * ((v + 1) * n) := le_mul_of_one_le_left (by positivity) h1
    exact_mod_cast this)
  obtain ⟨α, hα, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  refine ⟨α, hα, by rintro rfl; simp at ha0, ?_⟩
  have hle : house ((α : 𝓞 L) : L) ≤ R := by
    rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    exact (hlt (InfinitePlace.mk φ)).le
  simpa [R, NNReal.coe_rpow] using hle

theorem WittSubspaceNs634.matrix_eq_lem {χ : 𝓞 L → ℝ} (hχ : WittSubspaceNs634 χ) : χ 1 = 0 := by
  have h := hχ 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem WittSubspaceNs634.core_arithmetic_eq_of_matrix_lem_14 {χ : 𝓞 L → ℝ} (hχ : WittSubspaceNs634 χ) {a : 𝓞 L} (ha : a ≠ 0)
    (n : ℕ) : χ (a ^ n) = n * χ a := by
  induction n with
  | zero => simp [hχ.matrix_eq_lem]
  | succ n ih =>
    rw [pow_succ, hχ _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem witt_subspace_le_lem_1084 {x y K : ℝ} (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + K) :
    x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  have hpos : 0 < x - y := sub_pos.mpr hxy
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (x - y))
  have h1 := h (n + 1) n.succ_pos
  have h2 : K < n * (x - y) := (div_lt_iff₀ hpos).mp hn
  push_cast at h1
  nlinarith

theorem finrank_ne_zero_lem_2 {a : 𝓞 L} (ha : a ≠ 0) :
    ∃ a' : 𝓞 L, a' ≠ 0 ∧ a * a' = ((Algebra.norm ℤ a).natAbs : 𝓞 L) ∧
      Algebra.norm ℤ a * Algebra.norm ℤ a' =
        ((Algebra.norm ℤ a).natAbs : ℤ) ^ Module.finrank ℚ L := by
  have hmem := Ideal.absNorm_mem (Ideal.span {a})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨a', h⟩ := hmem
  have hN : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  refine ⟨a', ?_, h.symm, ?_⟩
  · rintro rfl
    exact hN (Nat.cast_eq_zero.mp (h.trans (mul_zero a)))
  · rw [← map_mul, ← h, Algebra.norm_natCast, RingOfIntegers.rank]

theorem ideal_norm_ideal_exists_of_log_lem {χ : 𝓞 L → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (h_step_hyp_19300 : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C) :
    ∃ K : ℝ, ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      χ α ≤ c * Real.log (Ideal.absNorm J) / Module.finrank ℚ L + K := by
  obtain ⟨B, hB, hex⟩ := ideal_norm_ideal_finrank_exists_lem (L := L)
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  refine ⟨c * Real.log B / Module.finrank ℚ L + C, fun J matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨α, hα, hα0, hle⟩ := hex J matrix_eq_zero_lem_168
  refine ⟨α, hα, hα0, ?_⟩
  have hN : (1 : ℝ) ≤ Ideal.absNorm J := by
    have : Ideal.absNorm J ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using matrix_eq_zero_lem_168
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h_step_hyp_7268 : 0 < house (α : L) := by
    rw [house, norm_pos_iff]
    intro h0
    apply hα0
    have : ((α : 𝓞 L) : L) = 0 := (map_eq_zero_iff _ (canonicalEmbedding L).injective).mp h0
    exact_mod_cast this
  have diff_on_diff_exists_lem_8 : Real.log (house (α : L)) ≤
      (Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L := by
    calc Real.log (house (α : L))
        ≤ Real.log ((B * Ideal.absNorm J) ^ ((Module.finrank ℚ L : ℝ)⁻¹)) :=
          Real.log_le_log h_step_hyp_7268 hle
      _ = (Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L := by
          rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
  calc χ α ≤ c * Real.log (house (α : L)) + C := h_step_hyp_19300 α hα0
    _ ≤ c * ((Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L) + C := by gcongr
    _ = _ := by ring

theorem WittSubspaceNs634.finrank_log_abs_ne_zero_lem {χ : 𝓞 L → ℝ} (hχ : WittSubspaceNs634 χ) {c C : ℝ}
    (sum_le_lem_332 : ∀ a : 𝓞 L, a ≠ 0 → 0 ≤ χ a)
    (h_step_hyp_19300 : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C)
    (hint : ∀ q : ℤ, q ≠ 0 → χ (q : 𝓞 L) = c * Real.log |(q : ℝ)|) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * Real.log |((Algebra.norm ℤ a : ℤ) : ℝ)| / Module.finrank ℚ L := by
  have hc : 0 ≤ c := by
    have h2 := hint 2 two_ne_zero
    have h0 := sum_le_lem_332 ((2 : ℤ) : 𝓞 L) (Int.cast_ne_zero.mpr two_ne_zero)
    rw [h2] at h0
    have hl : 0 < Real.log |((2 : ℤ) : ℝ)| := by norm_num [Real.log_pos]
    exact nonneg_of_mul_nonneg_left h0 hl
  obtain ⟨K, hK⟩ := ideal_norm_ideal_exists_of_log_lem hc h_step_hyp_19300
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have combinatoricsGraphDef_132 : ∀ b : 𝓞 L, b ≠ 0 →
      χ b ≤ c * Real.log |((Algebra.norm ℤ b : ℤ) : ℝ)| / Module.finrank ℚ L := by
    intro b hb
    apply witt_subspace_le_lem_1084 (K := K)
    intro n _
    have matrix_eq_zero_lem_168 : Ideal.span {b ^ n} ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using pow_ne_zero n hb
    obtain ⟨α, hα, hα0, hle⟩ := hK _ matrix_eq_zero_lem_168
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hα
    have hs : s ≠ 0 := left_ne_zero_of_mul hα0
    rw [hχ _ _ hs (pow_ne_zero _ hb), hχ.core_arithmetic_eq_of_matrix_lem_14 hb, Ideal.absNorm_span_singleton, _root_.map_pow,
      Int.natAbs_pow, Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] at hle
    have := sum_le_lem_332 s hs
    have he : c * (n * Real.log |((Algebra.norm ℤ b : ℤ) : ℝ)|) / Module.finrank ℚ L =
        n * (c * Real.log |((Algebra.norm ℤ b : ℤ) : ℝ)| / Module.finrank ℚ L) := by ring
    linarith
  intro a ha
  obtain ⟨a', ha', hmul, hnorm⟩ := finrank_ne_zero_lem_2 ha
  set m := (Algebra.norm ℤ a).natAbs with hm
  have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  have h_abs_hyp_162 : |((Algebra.norm ℤ a : ℤ) : ℝ)| = m := by rw [hm, Nat.cast_natAbs, Int.cast_abs]
  have hsum : χ a + χ a' = c * Real.log m := by
    rw [← hχ _ _ ha ha', hmul]
    have := hint (m : ℤ) (by exact_mod_cast hm0)
    rw [Int.cast_natCast] at this
    rw [this]
    simp
  have h_log_hyp_218 : Real.log |((Algebra.norm ℤ a' : ℤ) : ℝ)| =
      Module.finrank ℚ L * Real.log m - Real.log m := by
    have hR : (m : ℝ) * |((Algebra.norm ℤ a' : ℤ) : ℝ)| = (m : ℝ) ^ Module.finrank ℚ L := by
      have := congrArg (fun z : ℤ => |(z : ℝ)|) hnorm
      simp only [Int.cast_mul, abs_mul, Int.cast_pow, Int.cast_natCast, abs_pow,
        Nat.abs_cast] at this
      rw [h_abs_hyp_162] at this
      exact this
    have h_lt_hyp_344 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have coeff_ne_zero_of_val_lem : |((Algebra.norm ℤ a' : ℤ) : ℝ)| ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hR
      exact (pow_pos h_lt_hyp_344 _).ne' hR.symm
    have := congrArg Real.log hR
    rw [Real.log_mul h_lt_hyp_344.ne' coeff_ne_zero_of_val_lem, Real.log_pow] at this
    linarith
  have h1 := combinatoricsGraphDef_132 a ha
  have h2 := combinatoricsGraphDef_132 a' ha'
  rw [h_log_hyp_218] at h2
  rw [h_abs_hyp_162] at h1 ⊢
  have he : c * (Module.finrank ℚ L * Real.log m - Real.log m) / Module.finrank ℚ L =
      c * Real.log m - c * Real.log m / Module.finrank ℚ L := by
    field_simp
  linarith

theorem WittSubspaceNs634.padic_val_finrank_log_ne_zero_lem {χ : 𝓞 L → ℝ} (hχ : WittSubspaceNs634 χ) {c C : ℝ}
    {ℓ : ℕ} [Fact ℓ.Prime]
    (sum_le_lem_332 : ∀ a : 𝓞 L, a ≠ 0 → 0 ≤ χ a)
    (h_step_hyp_19300 : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C)
    (hint : ∀ q : ℤ, q ≠ 0 → χ (q : 𝓞 L) = c * (padicValInt ℓ q : ℝ) * Real.log ℓ) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
  have hℓ : ℓ.Prime := Fact.out
  have h_log_lt_hyp_50 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  have log_height_abs_le_lem : ∀ m : ℕ, m ≠ 0 → χ (m : 𝓞 L) = c * (padicValNat ℓ m : ℝ) * Real.log ℓ := by
    intro m hm
    have := hint (m : ℤ) (by exact_mod_cast hm)
    rwa [Int.cast_natCast, padicValInt.of_nat] at this
  have hc : 0 ≤ c := by
    have h0 := sum_le_lem_332 (ℓ : 𝓞 L) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    rw [log_height_abs_le_lem ℓ hℓ.ne_zero, padicValNat_self, Nat.cast_one, mul_one] at h0
    exact nonneg_of_mul_nonneg_left h0 h_log_lt_hyp_50
  obtain ⟨K, hK⟩ := ideal_norm_ideal_exists_of_log_lem hc h_step_hyp_19300
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have combinatoricsGraphDef_132 : ∀ b : 𝓞 L, b ≠ 0 →
      χ b ≤ c * (padicValInt ℓ (Algebra.norm ℤ b) : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
    intro b hb
    obtain ⟨b', hb', hmul, -⟩ := finrank_ne_zero_lem_2 hb
    set m := (Algebra.norm ℤ b).natAbs with hm
    have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using hb
    set k := padicValNat ℓ m with hk
    rw [show padicValInt ℓ (Algebra.norm ℤ b) = k from rfl]
    obtain ⟨m', hm'⟩ : ℓ ^ k ∣ m := pow_padicValNat_dvd
    have hsum : χ b + χ b' = c * k * Real.log ℓ := by
      rw [← hχ _ _ hb hb', hmul, log_height_abs_le_lem m hm0]
    apply witt_subspace_le_lem_1084 (K := K)
    intro n _
    set J : Ideal (𝓞 L) := Ideal.span {b ^ n, (ℓ : 𝓞 L) ^ (n * k)}
    have h_step_hyp_53618 : b ^ n ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have h_ideal_mem_hyp_40 : (ℓ : 𝓞 L) ^ (n * k) ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have matrix_eq_zero_lem_168 : J ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at h_step_hyp_53618
      exact pow_ne_zero n hb h_step_hyp_53618
    have h_le_hyp_5224 : Real.log (Ideal.absNorm J) ≤ ((n * k : ℕ) : ℝ) * Real.log ℓ := by
      have h1 : Ideal.absNorm J ∣ ℓ ^ (n * k * Module.finrank ℚ L) := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr h_ideal_mem_hyp_40)
        rwa [← Nat.cast_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← pow_mul] at this
      have h2 : Ideal.absNorm J ∣ m ^ n := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr h_step_hyp_53618)
        rwa [Ideal.absNorm_span_singleton, _root_.map_pow, Int.natAbs_pow] at this
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp h1
      rw [hj] at h2 ⊢
      have h_le_hyp_950 : j ≤ n * k := by
        have := (padicValNat_dvd_iff_le (pow_ne_zero n hm0)).mp h2
        simpa [hk] using this
      rw [Nat.cast_pow, Real.log_pow]
      gcongr
    obtain ⟨α, hα, hα0, hle⟩ := hK J matrix_eq_zero_lem_168
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hα
    have core_arithmetic_prop_lem_3428 : b ^ n * b' ^ n = (ℓ : 𝓞 L) ^ (n * k) * (m' : 𝓞 L) ^ n := by
      rw [← mul_pow, hmul, hm', Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm k n]
    have h_eq_hyp_322 : α * b' ^ n = (ℓ : 𝓞 L) ^ (n * k) * (s * (m' : 𝓞 L) ^ n + t * b' ^ n) := by
      linear_combination (-(b' ^ n)) * hst + s * core_arithmetic_prop_lem_3428
    have h_le_hyp_4344 : (ℓ : 𝓞 L) ^ (n * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    have h_ne_zero_hyp_1696 : s * (m' : 𝓞 L) ^ n + t * b' ^ n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_eq_hyp_322
      exact mul_ne_zero hα0 (pow_ne_zero n hb') h_eq_hyp_322
    have h_step_hyp_33914 : χ α + n * χ b' =
        c * ((n * k : ℕ) : ℝ) * Real.log ℓ + χ (s * (m' : 𝓞 L) ^ n + t * b' ^ n) := by
      rw [← hχ.core_arithmetic_eq_of_matrix_lem_14 hb', ← hχ _ _ hα0 (pow_ne_zero n hb'), h_eq_hyp_322, hχ _ _ h_le_hyp_4344 h_ne_zero_hyp_1696, ← Nat.cast_pow,
        log_height_abs_le_lem _ (pow_ne_zero _ hℓ.ne_zero), padicValNat.prime_pow]
    have h_eq_hyp_2966 := sum_le_lem_332 _ h_ne_zero_hyp_1696
    have h_log_le_hyp_1168 : c * Real.log (Ideal.absNorm J) ≤ c * (((n * k : ℕ) : ℝ) * Real.log ℓ) :=
      mul_le_mul_of_nonneg_left h_le_hyp_5224 hc
    have e2 : c * Real.log (Ideal.absNorm J) / Module.finrank ℚ L ≤
        c * (((n * k : ℕ) : ℝ) * Real.log ℓ) / Module.finrank ℚ L :=
      div_le_div_of_nonneg_right h_log_le_hyp_1168 hd.le
    have h3 : (n : ℝ) * χ b + n * χ b' = n * (c * k * Real.log ℓ) := by rw [← mul_add, hsum]
    have e1 : c * (((n * k : ℕ) : ℝ) * Real.log ℓ) / Module.finrank ℚ L =
        n * (c * k * Real.log ℓ / Module.finrank ℚ L) := by push_cast; ring
    have matrix_linear_eq_lem_9940 : c * ((n * k : ℕ) : ℝ) * Real.log ℓ = n * (c * k * Real.log ℓ) := by push_cast; ring
    linarith
  intro a ha
  obtain ⟨a', ha', hmul, hnorm⟩ := finrank_ne_zero_lem_2 ha
  set m := (Algebra.norm ℤ a).natAbs with hm
  have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  have h_step_hyp_62530 : Algebra.norm ℤ a ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using ha
  have h_mem_hyp_2628 : Algebra.norm ℤ a' ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using ha'
  have hva : padicValInt ℓ (Algebra.norm ℤ a) = padicValNat ℓ m := rfl
  have hsum : χ a + χ a' = c * (padicValNat ℓ m : ℝ) * Real.log ℓ := by
    rw [← hχ _ _ ha ha', hmul, log_height_abs_le_lem m hm0]
  have hv' : (padicValInt ℓ (Algebra.norm ℤ a') : ℝ) =
      Module.finrank ℚ L * (padicValNat ℓ m : ℝ) - padicValNat ℓ m := by
    have := congrArg (padicValInt ℓ) hnorm
    rw [padicValInt.mul h_step_hyp_62530 h_mem_hyp_2628, hva, ← Nat.cast_pow, padicValInt.of_nat, padicValNat.pow] at this
    have h' : ((padicValNat ℓ m + padicValInt ℓ (Algebra.norm ℤ a') : ℕ) : ℝ) =
        ((Module.finrank ℚ L * padicValNat ℓ m : ℕ) : ℝ) := by rw [this]
    push_cast at h'
    linarith
  have h1 := combinatoricsGraphDef_132 a ha
  have h2 := combinatoricsGraphDef_132 a' ha'
  rw [hv'] at h2
  rw [hva] at h1 ⊢
  have he : c * (Module.finrank ℚ L * (padicValNat ℓ m : ℝ) - padicValNat ℓ m) * Real.log ℓ /
      Module.finrank ℚ L = c * (padicValNat ℓ m : ℝ) * Real.log ℓ -
        c * (padicValNat ℓ m : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
    field_simp
  linarith

end AnalyticZeroFree.Field
