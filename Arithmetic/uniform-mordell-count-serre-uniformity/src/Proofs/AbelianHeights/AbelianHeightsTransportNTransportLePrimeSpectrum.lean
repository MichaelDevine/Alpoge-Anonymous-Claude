module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart4

@[expose] public section

namespace Corollaries.AbelianHeightsTransportNs

open Corollaries AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

section Transport

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma val_le_of_prime_spectrum_ideal_lem_6 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z ≤ 1) :
    w.valuation L (algebraMap F L z) ≤ 1 ∧
      (v.valuation F z < 1 → w.valuation L (algebraMap F L z) < 1) := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := F) z hz
  have hcomm : ∀ r : 𝓞 F, algebraMap F L (algebraMap (𝓞 F) F r) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) r) := fun r => rfl
  have h_deg_hyp_22 : algebraMap (𝓞 F) (𝓞 L) d ∉ w.asIdeal := by
    intro h
    apply hd
    rw [hvw.over]
    exact h
  have h_step_hyp_42908 : w.valuation L (algebraMap F L (algebraMap (𝓞 F) F d)) = 1 := by
    rw [hcomm]
    exact le_antisymm (w.valuation_le_one _)
      (not_lt.mp fun h => h_deg_hyp_22 ((w.valuation_lt_one_iff_mem _).mp h))
  have hmul : w.valuation L (algebraMap F L z) =
      w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n)) := by
    rw [← hcomm, ← hnd, map_mul, map_mul, h_step_hyp_42908, mul_one]
  refine ⟨hmul ▸ w.valuation_le_one _, fun hlt => ?_⟩
  rw [hmul, w.valuation_lt_one_iff_mem]
  have h_eq_hyp_4486 : v.valuation F (algebraMap (𝓞 F) F d) = 1 :=
    le_antisymm (v.valuation_le_one _) (not_lt.mp fun h => hd ((v.valuation_lt_one_iff_mem _).mp h))
  have hn' : v.valuation F (algebraMap (𝓞 F) F n) < 1 := by
    rw [← hnd, map_mul]
    simpa [h_eq_hyp_4486] using hlt
  have hn : n ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := F) n).mp hn'
  rw [hvw.over] at hn
  exact hn

end Transport

section Local

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma abs_le_lem_2038 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

lemma abelian_heights_eq_lem_776 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by
    calc (1 : Γ) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a)

lemma val_eq_lem_180 {p : ℕ} (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 := by
  have h2 : w.valuation L (2 : L) ≤ 1 := by simpa using abs_le_lem_2038 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by simpa using abs_le_lem_2038 w 3
  have hp := abs_le_lem_2038 w p
  have core_arithmetic_eq_lem_23628 : w.valuation L (6 * p : L) = w.valuation L (2 : L) * w.valuation L (3 : L) *
      w.valuation L (p : L) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [core_arithmetic_eq_lem_23628] at h_step_hyp_16442
  have h23 := abelian_heights_eq_lem_776 (mul_le_one' h2 h3) hp h_step_hyp_16442
  refine ⟨abelian_heights_eq_lem_776 h2 h3 h23, ?_⟩
  rw [mul_comm] at h23
  exact abelian_heights_eq_lem_776 h3 h2 h23


lemma val_lt_lem_54 {a b : L} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < 1) : w.valuation L (a * b) < 1 := by
  rw [Valuation.map_mul]
  calc w.valuation L a * w.valuation L b ≤ 1 * w.valuation L b := by gcongr
    _ < 1 := by simpa using hb

lemma val_lt_lem_262 {a b c d : L} (ha : w.valuation L a ≤ 1)
    (hd : w.valuation L d ≤ 1) (hac : w.valuation L (a - c) < 1)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : w.valuation L (b - d) < 1) : w.valuation L (a * b - c * d) < 1 := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (val_lt_lem_54 w ha supp_coeff_le_of_mvpoly_poly_lem_80)
    (val_lt_lem_54 w hd hac)

lemma val_eq_lem_150 {a b : L} (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) : w.valuation L a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (hab.trans_eq hb.symm), hb]

lemma val_lt_lem_166 {a b : L} (ha : w.valuation L a = 1) (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) (n : ℤ) : w.valuation L (a ^ n - b ^ n) < 1 := by
  have log_height_abs_le_lem : ∀ m : ℕ, w.valuation L (a ^ m - b ^ m) < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact val_lt_lem_54 w ha.le ih
      · exact val_lt_lem_54 w (by simp [Valuation.map_pow, hb]) hab
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hb
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using log_height_abs_le_lem m
  · have e : a ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) = (b ^ m - a ^ m) * (a ^ m * b ^ m)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    rw [e, Valuation.map_mul, Valuation.map_inv, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, ha, hb, Valuation.map_sub_swap]
    simpa using log_height_abs_le_lem m

lemma val_lt_lem_26 {ζ : L} {d : ℕ} (hd : 0 < d) (hζ : w.valuation L (ζ ^ d - 1) < 1)
    (hprim : ∀ i : ℕ, 0 < i → i < d → w.valuation L (ζ ^ i - 1) = 1) (n : ℤ) :
    w.valuation L ζ = 1 ∧ ((d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) < 1) ∧
      (¬ (d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) = 1) := by
  have core_arithmetic_eq_lem_3242 : w.valuation L (ζ ^ d) = 1 :=
    val_eq_lem_150 w (by simp) hζ
  have hz : w.valuation L ζ = 1 := by
    rw [Valuation.map_pow] at core_arithmetic_eq_lem_3242
    rcases lt_trichotomy (w.valuation L ζ) 1 with h | h | h
    · exact absurd core_arithmetic_eq_lem_3242 (pow_lt_one₀ zero_le h hd.ne').ne
    · exact h
    · exact absurd core_arithmetic_eq_lem_3242 (one_lt_pow₀ h hd.ne').ne'
  have prop_fld_972 : ζ ≠ 0 := by rintro rfl; simp at hz
  have h_norm_lt_hyp_44 : (0 : ℤ) < d := by exact_mod_cast hd
  set q := n / d
  set r := n % d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h_norm_lt_hyp_44.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ h_norm_lt_hyp_44
  have hsplit : ζ ^ n = (ζ ^ d) ^ q * ζ ^ r := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ prop_fld_972, Int.mul_ediv_add_emod]
  have hnr : w.valuation L (ζ ^ n - ζ ^ r) < 1 := by
    have e : ζ ^ n - ζ ^ r = ζ ^ r * ((ζ ^ d) ^ q - 1 ^ q) := by rw [hsplit, one_zpow]; ring
    rw [e]
    refine val_lt_lem_54 w (by rw [map_zpow₀, hz, one_zpow]) ?_
    exact val_lt_lem_166 w core_arithmetic_eq_lem_3242 (by simp) (by simpa using hζ) q
  refine ⟨hz, fun hdn => ?_, fun hdn => ?_⟩
  · have : r = 0 := Int.emod_eq_zero_of_dvd hdn
    simpa [this] using hnr
  · have hr : r ≠ 0 := fun h => hdn (Int.dvd_of_emod_eq_zero h)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hr0
    have matrix_linear_eq_zero_lem_1390 : 0 < i := by omega
    have coreArithmeticDef_2274 : i < d := by omega
    have e : ζ ^ n - 1 = (ζ ^ n - ζ ^ r) + (ζ ^ r - 1) := by ring
    have hri : w.valuation L (ζ ^ r - 1) = 1 := by
      rw [hi, zpow_natCast]; exact hprim i matrix_linear_eq_zero_lem_1390 coreArithmeticDef_2274
    rw [e, Valuation.map_add_eq_of_lt_right _ (hnr.trans_eq hri.symm), hri]

lemma val_le_lem_204 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : IsValPrimeSpectrumLtPred w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact Valuation.map_add_le _ hx (hσ x hx).le

lemma abelian_heights_prop_lem_30 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ)
    (j : ℕ) : IsValPrimeSpectrumLtPred w (σ ^ j) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply]
    have e : (σ ^ j) (σ x) - x = ((σ ^ j) (σ x) - σ x) + (σ x - x) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (ih _ (val_le_lem_204 w hσ hx)) (hσ x hx)

lemma val_lt_lem_34 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : IsValPrimeSpectrumLtPred w σ) {ϖ ζ : L} (hϖ : ϖ ≠ 0) (hζ : w.valuation L ζ = 1)
    (h_ne_zero_hyp_814 : w.valuation L (σ ϖ - ζ * ϖ) < w.valuation L ϖ)
    (j : ℕ) (n : ℤ) (t : L) (ht : t ≠ 0) (htv : w.valuation L t = w.valuation L ϖ ^ n) :
    w.valuation L ((σ ^ j) t - ζ ^ ((j : ℤ) * n) * t) < w.valuation L t := by
  have abs_sum_le_lem_246 : w.valuation L ϖ ≠ 0 := by simpa using hϖ
  have h_lt_hyp_1372 : 0 < w.valuation L ϖ := zero_lt_iff.mpr abs_sum_le_lem_246
  set r₁ := σ ϖ / ϖ with hr₁
  have h_val_hyp_334 : w.valuation L (r₁ - ζ) < 1 := by
    have e : σ ϖ - ζ * ϖ = ϖ * (r₁ - ζ) := by rw [hr₁]; field_simp
    rw [e, Valuation.map_mul] at h_ne_zero_hyp_814
    exact lt_of_mul_lt_mul_left (h_ne_zero_hyp_814.trans_eq (mul_one _).symm) zero_le
  have h_val_le_hyp_10 : w.valuation L r₁ ≤ 1 := (val_eq_lem_150 w hζ h_val_hyp_334).le
  have core_arithmetic_exists_lem_630 : ∀ j : ℕ, ∃ r : L, (σ ^ j) ϖ = ϖ * r ∧ w.valuation L (r - ζ ^ j) < 1 := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr, h_step_hyp_10046⟩ := ih
      refine ⟨r * (σ ^ j) r₁, ?_, ?_⟩
      · have e : σ ϖ = ϖ * r₁ := by rw [hr₁]; field_simp
        rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, hr, mul_assoc]
      · rw [pow_succ]
        refine val_lt_lem_262 w
          (val_eq_lem_150 w (by simp [Valuation.map_pow, hζ]) h_step_hyp_10046).le hζ.le h_step_hyp_10046 ?_
        have e : (σ ^ j) r₁ - ζ = ((σ ^ j) r₁ - r₁) + (r₁ - ζ) := by ring
        rw [e]
        exact Valuation.map_add_lt _ (abelian_heights_prop_lem_30 w hσ j r₁ h_val_le_hyp_10) h_val_hyp_334
  obtain ⟨r, hr, h_step_hyp_10046⟩ := core_arithmetic_exists_lem_630 j
  have h_mvpoly_poly_hyp_132 : w.valuation L (ζ ^ j) = 1 := by simp [Valuation.map_pow, hζ]
  have hrv : w.valuation L r = 1 := val_eq_lem_150 w h_mvpoly_poly_hyp_132 h_step_hyp_10046
  set u := t / ϖ ^ n with hu
  have htu : t = ϖ ^ n * u := by rw [hu]; field_simp
  have huv : w.valuation L u = 1 := by
    have core_arithmetic_le_lem_1142 : w.valuation L ϖ ^ n ≠ 0 := zpow_ne_zero _ abs_sum_le_lem_246
    rw [hu, Valuation.map_div, map_zpow₀, ← htv, div_self (htv ▸ core_arithmetic_le_lem_1142)]
  have h_step_hyp_52930 : w.valuation L ((σ ^ j) u - u) < 1 := abelian_heights_prop_lem_30 w hσ j u huv.le
  have h_eq_hyp_1326 : w.valuation L (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) < 1 :=
    val_lt_lem_262 w (by rw [map_zpow₀, hrv, one_zpow]) huv.le
      (val_lt_lem_166 w hrv h_mvpoly_poly_hyp_132 h_step_hyp_10046 n) h_step_hyp_52930
  have e : (σ ^ j) t - ζ ^ ((j : ℤ) * n) * t =
      ϖ ^ n * (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) := by
    rw [htu, map_mul, map_zpow₀, hr, zpow_mul, zpow_natCast, mul_zpow]
    ring
  rw [e, Valuation.map_mul, htu, Valuation.map_mul, huv, mul_one, map_zpow₀]
  exact mul_lt_of_lt_one_right (zpow_pos h_lt_hyp_1372 n) h_eq_hyp_1326

end Local

section CoreArithmeticNs2430

variable {L : Type} [Field L] (W : WeierstrassCurve L)

lemma abelian_heights_eq_lem_1522 {x y : L} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆]
  linear_combination 1728 * h

end CoreArithmeticNs2430

section Doubling

open WeierstrassCurve

variable {K : Type} [Field K] (W : WeierstrassCurve K)

lemma abelian_heights_eq_lem_692 [CharZero K] {x y : K} (hY : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    12 * W.toAffine.addX x x (W.toAffine.slope x x y y) + W.b₂ =
      ((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 / (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2) -
        2 * (12 * x + W.b₂) := by
  have coeff_ne_zero_of_val_lem : y ≠ W.toAffine.negY x y := by
    intro h
    apply hY
    rw [Affine.negY] at h
    linear_combination h
  have hℓ : W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [Affine.slope_of_Y_ne rfl coeff_ne_zero_of_val_lem,
      show y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ hY]
  rw [Affine.addX]
  generalize W.toAffine.slope x x y y = ℓ at hℓ ⊢
  rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hY))]
  simp only [b₂, b₄, c₄]
  linear_combination (2304 * (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
    W.a₁ * y)) + 2304 * W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ

lemma abelian_heights_eq_zero_of_prime_lem_4 {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (R : W.toAffine.Point)
    (hR : p • R = 0) (h : R + R = 0 ∨ R + R + R = 0) : R = 0 := by
  have core_arithmetic_prop_of_abs_lem_6 : addOrderOf R ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hR
  have h_step_hyp_47216 : ∃ k, k ≤ 3 ∧ addOrderOf R ∣ k ∧ 0 < k := by
    rcases h with h | h
    · exact ⟨2, by norm_num, addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h),
        by norm_num⟩
    · refine ⟨3, le_rfl, addOrderOf_dvd_of_nsmul_eq_zero ?_, by norm_num⟩
      rw [succ_nsmul, two_nsmul]; exact h
  obtain ⟨k, prop_fld_1940, hdk, core_arithmetic_exists_lem_758⟩ := h_step_hyp_47216
  rcases hp.eq_one_or_self_of_dvd _ core_arithmetic_prop_of_abs_lem_6 with h1 | h1
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · have := Nat.le_of_dvd core_arithmetic_exists_lem_758 hdk
    omega

end Doubling

section WittSubspaceNs1140

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma matrix_linear_lt_lem_282 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ}
    (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.mpr hc)

lemma abelian_heights_lt_lem_108 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (h : a < b)
    (n : ℕ) (hn : n ≠ 0) : a ^ n < b ^ n := by
  exact pow_lt_pow_left₀ h zero_le hn

lemma val_lt_lem_286 {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a + b) ^ n) < D := by
  rw [map_pow] at *
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ h le_rfl) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ le_rfl h) n) ha

lemma val_lt_lem_208 {n : ℕ} {a : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D) :
    w.valuation L ((-a) ^ n) < D := by
  rwa [map_pow, Valuation.map_neg, ← map_pow]

lemma val_lt_lem_70 {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a - b) ^ n) < D := by
  rw [sub_eq_add_neg]
  exact val_lt_lem_286 w ha (val_lt_lem_208 w hb)

lemma val_eq_lem_294 {n : ℕ} {u a : L} (hu : w.valuation L u = 1) :
    w.valuation L ((u * a) ^ n) = w.valuation L (a ^ n) := by
  rw [map_pow, map_pow, map_mul, hu, one_mul]

lemma val_lt_lem_270 {c X : L} {D : WithZero (Multiplicative ℤ)} (hc : w.valuation L (c ^ 3) ≤ D)
    (hX : w.valuation L (X ^ 6) < D) : w.valuation L ((c * X) ^ 2) < D := by
  have hD : D ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hX)
  rw [map_pow] at hc hX ⊢
  rw [map_mul]
  refine lt_of_pow_lt_pow_left' 3 ?_
  calc ((w.valuation L c * w.valuation L X) ^ 2) ^ 3 =
        (w.valuation L c ^ 3) ^ 2 * w.valuation L X ^ 6 := by
        simp only [← pow_mul, mul_pow]
    _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
    _ < D ^ 2 * D := matrix_linear_lt_lem_282 (pow_ne_zero 2 hD) hX
    _ = D ^ 3 := (pow_succ D 2).symm

end WittSubspaceNs1140

section Exact

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma val_eq_of_prime_lem_46 (hInt : PrimeSpectrumPrimeValStruct14) (hInj : PrimeSpectrumPrimeValStruct22)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (prop_fld_1748 : 5 ≤ p)
    (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ)
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((2 * y + W.a₁ * x + W.a₃) ^ 4) = w.valuation L W.Δ := by
  have h_val_hyp_214 := (hInt L W w p x y h hΔ hp h_step_hyp_16442 hc hR).2
  refine le_antisymm h_val_hyp_214 (not_lt.mp fun hlt => ?_)
  have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) := (Affine.nonsingular_neg x y).mpr h
  have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
    rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have h_step_hyp_19990 := (hInj L W w p x y x (W.toAffine.negY x y) h h' hΔ hp h_step_hyp_16442 hc hR hR'
    (by rw [sub_self, mul_zero, zero_pow (by norm_num), map_zero]; exact zero_lt_iff.mpr hD0)
    (by
      have e : 2 * (y - W.toAffine.negY x y) + W.a₁ * (x - x) =
          2 * (2 * y + W.a₁ * x + W.a₃) := by simp only [Affine.negY]; ring
      rw [e, val_eq_lem_294 w (val_eq_lem_180 w h_step_hyp_16442).1]
      exact hlt)).2
  have hneg : (Affine.Point.some x y h : W.toAffine.Point) = -Affine.Point.some x y h := by
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, true_and]
    exact h_step_hyp_19990
  have h2 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h = 0 := by
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  exact absurd (abelian_heights_eq_zero_of_prime_lem_4 W hp prop_fld_1748 _ hR (Or.inl h2)) (by rintro ⟨⟩)

lemma abelian_heights_prop_of_prime_val_lem (hInt : PrimeSpectrumPrimeValStruct14) (hInj : PrimeSpectrumPrimeValStruct22)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (prop_fld_1748 : 5 ≤ p)
    (h_step_hyp_16442 : w.valuation L (6 * p : L) = 1)
    (hc : (w.valuation L (W.c₆ ^ 2) < w.valuation L W.Δ ∧
        w.valuation L (W.c₄ ^ 3) = w.valuation L W.Δ) ∨
      (w.valuation L (W.c₄ ^ 3) < w.valuation L W.Δ ∧
        w.valuation L (W.c₆ ^ 2) = w.valuation L W.Δ))
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((12 * x + W.b₂) ^ 6) = w.valuation L W.Δ := by
  have hc' : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ := by
    rcases hc with hc | hc
    · exact hc.2.le
    · exact hc.1.le
  refine le_antisymm (hInt L W w p x y h hΔ hp h_step_hyp_16442 hc' hR).1 (not_lt.mp fun hX => ?_)
  obtain ⟨h2, h3⟩ := val_eq_lem_180 w h_step_hyp_16442
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have h_val_hyp_214 := val_eq_of_prime_lem_46 w hInt hInj W hΔ hp prop_fld_1748 h_step_hyp_16442 hc' h hR
  have h_log_hyp_88 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_le_hyp_2308 : w.valuation L (192 : L) = 1 := by
    rw [show (192 : L) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3]
    simp
  have hrhs : ∀ X' : L, w.valuation L (X' ^ 6) < w.valuation L W.Δ →
      w.valuation L ((X' ^ 3 - 3 * W.c₄ * X') ^ 2) < w.valuation L W.Δ := by
    intro X' hX'
    refine val_lt_lem_70 w (by rw [← pow_mul]; exact hX') ?_
    rw [mul_assoc, val_eq_lem_294 w h3]
    exact val_lt_lem_270 w hc' hX'
  have h_val_hyp_6 : w.valuation L (((2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) = w.valuation L W.Δ := by
    rw [← pow_mul]; exact h_val_hyp_214
  rcases hc with ⟨h_step_hyp_53056, -⟩ | ⟨h_eq_hyp_1426, -⟩
  · have e := abelian_heights_eq_lem_1522 W h.1
    have h_step_hyp_47216 : w.valuation L ((432 * (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) <
        w.valuation L W.Δ := by
      rw [e]
      refine val_lt_lem_70 w (hrhs _ hX) ?_
      rw [val_eq_lem_294 w h2]
      exact h_step_hyp_53056
    rw [val_eq_lem_294 w h_log_hyp_88, h_val_hyp_6] at h_step_hyp_47216
    exact lt_irrefl _ h_step_hyp_47216
  · have h_mem_hyp_2608 : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), map_zero] at h_val_hyp_214
      exact hD0 h_val_hyp_214.symm
    have coeff_ne_zero_of_val_lem : y ≠ W.toAffine.negY x y := by
      intro h'
      apply h_mem_hyp_2608
      rw [Affine.negY] at h'
      linear_combination h'
    have h₂ := Affine.nonsingular_add h h (fun hxy => coeff_ne_zero_of_val_lem hxy.right)
    have matrix_linear_le_lem_250 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
        Affine.Point.some _ _ h₂ := Affine.Point.add_self_of_Y_ne coeff_ne_zero_of_val_lem
    have hX₂ := abelian_heights_eq_lem_692 W h_mem_hyp_2608
    generalize W.toAffine.addY x x y (W.toAffine.slope x x y y) = y₂ at h₂ matrix_linear_le_lem_250
    generalize W.toAffine.addX x x (W.toAffine.slope x x y y) = x₂ at h₂ matrix_linear_le_lem_250 hX₂
    have hR₂ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [← matrix_linear_le_lem_250, nsmul_add, hR, add_zero]
    have hA : w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) < w.valuation L W.Δ :=
      val_lt_lem_70 w (by rw [← pow_mul]; exact hX) h_eq_hyp_1426
    have hT : w.valuation L ((((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 /
        (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2)) ^ 6) < w.valuation L W.Δ := by
      have coreArithmeticDef_2274 : ∀ A B : L, B ≠ 0 → (A ^ 2 / (192 * B ^ 2)) ^ 6 * ((192 : L) ^ 6 * (B ^ 4) ^ 3) =
          (A ^ 3) ^ 4 := by
        intro A B hB
        field_simp
      have core_arithmetic_eq_lem_15176 := congrArg (w.valuation L) (coreArithmeticDef_2274 ((12 * x + W.b₂) ^ 2 - W.c₄) _ h_mem_hyp_2608)
      rw [map_mul, map_mul, map_pow (w.valuation L) (192 : L), h_le_hyp_2308, one_pow, one_mul,
        map_pow (w.valuation L) ((2 * y + W.a₁ * x + W.a₃) ^ 4), h_val_hyp_214,
        map_pow (w.valuation L) (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3)] at core_arithmetic_eq_lem_15176
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      have hle : w.valuation L W.Δ ^ 4 ≤
          w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) ^ 4 := by
        rw [← core_arithmetic_eq_lem_15176, pow_succ']
        exact mul_le_mul' IsSumExistsPred28 le_rfl
      exact absurd hle (not_le.mpr (abelian_heights_lt_lem_108 hA 4 (by norm_num)))
    have h_val_hyp_22 : w.valuation L ((12 * x₂ + W.b₂) ^ 6) < w.valuation L W.Δ := by
      rw [hX₂]
      refine val_lt_lem_70 w hT ?_
      rw [val_eq_lem_294 w h2]
      exact hX
    have e₁ := abelian_heights_eq_lem_1522 W h.1
    have e₂ := abelian_heights_eq_lem_1522 W h₂.1
    have hz : w.valuation L (((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
        (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) ^ 2) < w.valuation L W.Δ := by
      rw [← val_eq_lem_294 w h_log_hyp_88]
      have e : 432 * ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
          (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) =
          ((12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂)) -
            ((12 * x₂ + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x₂ + W.b₂)) := by
        linear_combination e₁ - e₂
      rw [e]
      exact val_lt_lem_70 w (hrhs _ hX) (hrhs _ h_val_hyp_22)
    have matrix_eq_of_mvpoly_poly_lem_14 : w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ ∨
        w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ := by
      by_contra hno
      push Not at hno
      have h4 := abelian_heights_lt_lem_108 hz 2 (by norm_num)
      rw [← map_pow, ← pow_mul, mul_pow, map_mul] at h4
      have hle : w.valuation L W.Δ ^ 2 ≤
          w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) *
            w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) := by
        rw [sq]
        exact mul_le_mul' hno.1 hno.2
      exact absurd h4 (not_lt.mpr hle)
    have h_mem_hyp_2866 : w.valuation L ((12 * (x₂ - x)) ^ 6) < w.valuation L W.Δ := by
      rw [show 12 * (x₂ - x) = (12 * x₂ + W.b₂) - (12 * x + W.b₂) by ring]
      exact val_lt_lem_70 w h_val_hyp_22 hX
    have h_ne_hyp_196 : (Affine.Point.some x y h : W.toAffine.Point) ≠ 0 := by rintro ⟨⟩
    rcases matrix_eq_of_mvpoly_poly_lem_14 with hm | hm
    · obtain ⟨ex, mvpolyPolyMvpolyDef_202⟩ := hInj L W w p x₂ y₂ x y h₂ h hΔ hp h_step_hyp_16442 hc' hR₂ hR h_mem_hyp_2866 (by
        rw [show 2 * (y₂ - y) + W.a₁ * (x₂ - x) =
          -(2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) by ring]
        exact val_lt_lem_208 w hm)
      subst x₂ y₂
      have ideal_mem_lem_130 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          Affine.Point.some x y h := matrix_linear_le_lem_250
      simp at ideal_mem_lem_130
    · have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) :=
        (Affine.nonsingular_neg x y).mpr h
      have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
        rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
      obtain ⟨ex, mvpolyPolyMvpolyDef_202⟩ := hInj L W w p x₂ y₂ x (W.toAffine.negY x y) h₂ h' hΔ hp h_step_hyp_16442 hc' hR₂ hR'
        h_mem_hyp_2866 (by
          rw [show 2 * (y₂ - W.toAffine.negY x y) + W.a₁ * (x₂ - x) =
            2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃) by simp only [Affine.negY]; ring]
          exact hm)
      subst x₂ y₂
      have hneg : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          -Affine.Point.some x y h := by
        rw [matrix_linear_le_lem_250, Affine.Point.neg_some]
      have h_eq_hyp_4476 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h +
          Affine.Point.some x y h = 0 := by
        rw [hneg, neg_add_cancel]
      exact h_ne_hyp_196 (abelian_heights_eq_zero_of_prime_lem_4 W hp prop_fld_1748 _ hR (Or.inr h_eq_hyp_4476))

end Exact


section CoreArithmeticNs3040

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma val_lt_lem_158 {t s η ε : L} (ht : t ≠ 0)
    (h1 : w.valuation L (s - η * t) < w.valuation L t) (h2 : w.valuation L (η - ε) < 1) :
    w.valuation L (s - ε * t) < w.valuation L t := by
  have e1 : s - ε * t = (s - η * t) + (η - ε) * t := by ring
  have matrix_linear_exists_lem_1318 : w.valuation L t ≠ 0 := by simpa using ht
  rw [e1]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul, mul_comm]
  simpa using matrix_linear_lt_lem_282 matrix_linear_exists_lem_1318 h2

end CoreArithmeticNs3040

end Corollaries.AbelianHeightsTransportNs
