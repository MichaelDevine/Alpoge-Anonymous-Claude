module

public import Proofs.Weierstrass.WeierstrassGaloisNumberField36

@[expose] public section

namespace AuxNs3019.WeierstrassNumberFieldNs8

open AuxNs3019 aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

section Transport

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma alg_hom_le_lem_31 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z ≤ 1) :
    w.valuation L (algebraMap F L z) ≤ 1 ∧
      (v.valuation F z < 1 → w.valuation L (algebraMap F L z) < 1) := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := F) z hz
  have hcomm : ∀ r : 𝓞 F, algebraMap F L (algebraMap (𝓞 F) F r) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) r) := fun r => rfl
  have h_step_54001 : algebraMap (𝓞 F) (𝓞 L) d ∉ w.asIdeal := by
    intro h
    apply hd
    rw [hvw.over]
    exact h
  have h_step_37899 : w.valuation L (algebraMap F L (algebraMap (𝓞 F) F d)) = 1 := by
    rw [hcomm]
    exact le_antisymm (w.valuation_le_one _)
      (not_lt.mp fun h => h_step_54001 ((w.valuation_lt_one_iff_mem _).mp h))
  have hmul : w.valuation L (algebraMap F L z) =
      w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n)) := by
    rw [← hcomm, ← hnd, map_mul, map_mul, h_step_37899, mul_one]
  refine ⟨hmul ▸ w.valuation_le_one _, fun hlt => ?_⟩
  rw [hmul, w.valuation_lt_one_iff_mem]
  have h_step_25847 : v.valuation F (algebraMap (𝓞 F) F d) = 1 :=
    le_antisymm (v.valuation_le_one _) (not_lt.mp fun h => hd ((v.valuation_lt_one_iff_mem _).mp h))
  have hn' : v.valuation F (algebraMap (𝓞 F) F n) < 1 := by
    rw [← hnd, map_mul]
    simpa [h_step_25847] using hlt
  have hn : n ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := F) n).mp hn'
  rw [hvw.over] at hn
  exact hn

end Transport

section Local

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma aux_le_lem_8739 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

lemma aux_eq_lem_4055 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by
    calc (1 : Γ) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a)

lemma aux_eq_lem_5741 {p : ℕ} (h_step_14477 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 := by
  have h2 : w.valuation L (2 : L) ≤ 1 := by simpa using aux_le_lem_8739 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by simpa using aux_le_lem_8739 w 3
  have hp := aux_le_lem_8739 w p
  have aux_sym_10106 : w.valuation L (6 * p : L) = w.valuation L (2 : L) * w.valuation L (3 : L) *
      w.valuation L (p : L) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [aux_sym_10106] at h_step_14477
  have h23 := aux_eq_lem_4055 (mul_le_one' h2 h3) hp h_step_14477
  refine ⟨aux_eq_lem_4055 h2 h3 h23, ?_⟩
  rw [mul_comm] at h23
  exact aux_eq_lem_4055 h3 h2 h23


lemma aux_lt_lem_250 {a b : L} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < 1) : w.valuation L (a * b) < 1 := by
  rw [Valuation.map_mul]
  calc w.valuation L a * w.valuation L b ≤ 1 * w.valuation L b := by gcongr
    _ < 1 := by simpa using hb

lemma aux_lt_lem_1119 {a b c d : L} (ha : w.valuation L a ≤ 1)
    (hd : w.valuation L d ≤ 1) (hac : w.valuation L (a - c) < 1)
    (aux_sym_7917 : w.valuation L (b - d) < 1) : w.valuation L (a * b - c * d) < 1 := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (aux_lt_lem_250 w ha aux_sym_7917)
    (aux_lt_lem_250 w hd hac)

lemma aux_eq_lem_4170 {a b : L} (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) : w.valuation L a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (hab.trans_eq hb.symm), hb]

lemma aux_lt_lem_741 {a b : L} (ha : w.valuation L a = 1) (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) (n : ℤ) : w.valuation L (a ^ n - b ^ n) < 1 := by
  have aux_sym_1276 : ∀ m : ℕ, w.valuation L (a ^ m - b ^ m) < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact aux_lt_lem_250 w ha.le ih
      · exact aux_lt_lem_250 w (by simp [Valuation.map_pow, hb]) hab
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at hb
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using aux_sym_1276 m
  · have e : a ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) = (b ^ m - a ^ m) * (a ^ m * b ^ m)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    rw [e, Valuation.map_mul, Valuation.map_inv, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, ha, hb, Valuation.map_sub_swap]
    simpa using aux_sym_1276 m

lemma aux_lt_lem_100 {ζ : L} {d : ℕ} (hd : 0 < d) (hζ : w.valuation L (ζ ^ d - 1) < 1)
    (hprim : ∀ i : ℕ, 0 < i → i < d → w.valuation L (ζ ^ i - 1) = 1) (n : ℤ) :
    w.valuation L ζ = 1 ∧ ((d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) < 1) ∧
      (¬ (d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) = 1) := by
  have aux_sym_1538 : w.valuation L (ζ ^ d) = 1 :=
    aux_eq_lem_4170 w (by simp) hζ
  have hz : w.valuation L ζ = 1 := by
    rw [Valuation.map_pow] at aux_sym_1538
    rcases lt_trichotomy (w.valuation L ζ) 1 with h | h | h
    · exact absurd aux_sym_1538 (pow_lt_one₀ zero_le h hd.ne').ne
    · exact h
    · exact absurd aux_sym_1538 (one_lt_pow₀ h hd.ne').ne'
  have aux_sym_4691 : ζ ≠ 0 := by rintro rfl; simp at hz
  have h_step_24935 : (0 : ℤ) < d := by exact_mod_cast hd
  set q := n / d
  set r := n % d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h_step_24935.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ h_step_24935
  have hsplit : ζ ^ n = (ζ ^ d) ^ q * ζ ^ r := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ aux_sym_4691, Int.mul_ediv_add_emod]
  have hnr : w.valuation L (ζ ^ n - ζ ^ r) < 1 := by
    have e : ζ ^ n - ζ ^ r = ζ ^ r * ((ζ ^ d) ^ q - 1 ^ q) := by rw [hsplit, one_zpow]; ring
    rw [e]
    refine aux_lt_lem_250 w (by rw [map_zpow₀, hz, one_zpow]) ?_
    exact aux_lt_lem_741 w aux_sym_1538 (by simp) (by simpa using hζ) q
  refine ⟨hz, fun hdn => ?_, fun hdn => ?_⟩
  · have : r = 0 := Int.emod_eq_zero_of_dvd hdn
    simpa [this] using hnr
  · have hr : r ≠ 0 := fun h => hdn (Int.dvd_of_emod_eq_zero h)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hr0
    have aux_sym_8999 : 0 < i := by omega
    have aux_sym_8526 : i < d := by omega
    have e : ζ ^ n - 1 = (ζ ^ n - ζ ^ r) + (ζ ^ r - 1) := by ring
    have hri : w.valuation L (ζ ^ r - 1) = 1 := by
      rw [hi, zpow_natCast]; exact hprim i aux_sym_8999 aux_sym_8526
    rw [e, Valuation.map_add_eq_of_lt_right _ (hnr.trans_eq hri.symm), hri]

lemma le_of_alg_hom_lem_72 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : auxDef_13038 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact Valuation.map_add_le _ hx (hσ x hx).le

lemma of_alg_hom_lem_19 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ)
    (j : ℕ) : auxDef_13038 w (σ ^ j) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply]
    have e : (σ ^ j) (σ x) - x = ((σ ^ j) (σ x) - σ x) + (σ x - x) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (ih _ (le_of_alg_hom_lem_72 w hσ hx)) (hσ x hx)

lemma lt_of_alg_hom_lem_5 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : auxDef_13038 w σ) {ϖ ζ : L} (hϖ : ϖ ≠ 0) (hζ : w.valuation L ζ = 1)
    (h_step_23050 : w.valuation L (σ ϖ - ζ * ϖ) < w.valuation L ϖ)
    (j : ℕ) (n : ℤ) (t : L) (ht : t ≠ 0) (htv : w.valuation L t = w.valuation L ϖ ^ n) :
    w.valuation L ((σ ^ j) t - ζ ^ ((j : ℤ) * n) * t) < w.valuation L t := by
  have aux_sym_10642 : w.valuation L ϖ ≠ 0 := by simpa using hϖ
  have h_step_33717 : 0 < w.valuation L ϖ := zero_lt_iff.mpr aux_sym_10642
  set r₁ := σ ϖ / ϖ with hr₁
  have h_step_55864 : w.valuation L (r₁ - ζ) < 1 := by
    have e : σ ϖ - ζ * ϖ = ϖ * (r₁ - ζ) := by rw [hr₁]; field_simp
    rw [e, Valuation.map_mul] at h_step_23050
    exact lt_of_mul_lt_mul_left (h_step_23050.trans_eq (mul_one _).symm) zero_le
  have h_step_22946 : w.valuation L r₁ ≤ 1 := (aux_eq_lem_4170 w hζ h_step_55864).le
  have aux_sym_5024 : ∀ j : ℕ, ∃ r : L, (σ ^ j) ϖ = ϖ * r ∧ w.valuation L (r - ζ ^ j) < 1 := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr, h_step_8830⟩ := ih
      refine ⟨r * (σ ^ j) r₁, ?_, ?_⟩
      · have e : σ ϖ = ϖ * r₁ := by rw [hr₁]; field_simp
        rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, hr, mul_assoc]
      · rw [pow_succ]
        refine aux_lt_lem_1119 w
          (aux_eq_lem_4170 w (by simp [Valuation.map_pow, hζ]) h_step_8830).le hζ.le h_step_8830 ?_
        have e : (σ ^ j) r₁ - ζ = ((σ ^ j) r₁ - r₁) + (r₁ - ζ) := by ring
        rw [e]
        exact Valuation.map_add_lt _ (of_alg_hom_lem_19 w hσ j r₁ h_step_22946) h_step_55864
  obtain ⟨r, hr, h_step_8830⟩ := aux_sym_5024 j
  have h_step_44012 : w.valuation L (ζ ^ j) = 1 := by simp [Valuation.map_pow, hζ]
  have hrv : w.valuation L r = 1 := aux_eq_lem_4170 w h_step_44012 h_step_8830
  set u := t / ϖ ^ n with hu
  have htu : t = ϖ ^ n * u := by rw [hu]; field_simp
  have huv : w.valuation L u = 1 := by
    have aux_sym_1930 : w.valuation L ϖ ^ n ≠ 0 := zpow_ne_zero _ aux_sym_10642
    rw [hu, Valuation.map_div, map_zpow₀, ← htv, div_self (htv ▸ aux_sym_1930)]
  have h_step_46868 : w.valuation L ((σ ^ j) u - u) < 1 := of_alg_hom_lem_19 w hσ j u huv.le
  have h_step_7688 : w.valuation L (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) < 1 :=
    aux_lt_lem_1119 w (by rw [map_zpow₀, hrv, one_zpow]) huv.le
      (aux_lt_lem_741 w hrv h_step_44012 h_step_8830 n) h_step_46868
  have e : (σ ^ j) t - ζ ^ ((j : ℤ) * n) * t =
      ϖ ^ n * (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) := by
    rw [htu, map_mul, map_zpow₀, hr, zpow_mul, zpow_natCast, mul_zpow]
    ring
  rw [e, Valuation.map_mul, htu, Valuation.map_mul, huv, mul_one, map_zpow₀]
  exact mul_lt_of_lt_one_right (zpow_pos h_step_33717 n) h_step_7688

end Local

section AuxStruct209

variable {L : Type} [Field L] (W : WeierstrassCurve L)

lemma aux_lem_15365 {x y : L} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆]
  linear_combination 1728 * h

end AuxStruct209

section Doubling

open WeierstrassCurve

variable {K : Type} [Field K] (W : WeierstrassCurve K)

lemma aux_lem_7130 [CharZero K] {x y : K} (hY : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    12 * W.toAffine.addX x x (W.toAffine.slope x x y y) + W.b₂ =
      ((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 / (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2) -
        2 * (12 * x + W.b₂) := by
  have aux_sym_8036 : y ≠ W.toAffine.negY x y := by
    intro h
    apply hY
    rw [Affine.negY] at h
    linear_combination h
  have hℓ : W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [Affine.slope_of_Y_ne rfl aux_sym_8036,
      show y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ hY]
  rw [Affine.addX]
  generalize W.toAffine.slope x x y y = ℓ at hℓ ⊢
  rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hY))]
  simp only [b₂, b₄, c₄]
  linear_combination (2304 * (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
    W.a₁ * y)) + 2304 * W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ

lemma eq_zero_of_prime_lem_14 {p : ℕ} (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (R : W.toAffine.Point)
    (hR : p • R = 0) (h : R + R = 0 ∨ R + R + R = 0) : R = 0 := by
  have aux_sym_4142 : addOrderOf R ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hR
  have h_step_41736 : ∃ k, k ≤ 3 ∧ addOrderOf R ∣ k ∧ 0 < k := by
    rcases h with h | h
    · exact ⟨2, by norm_num, addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h),
        by norm_num⟩
    · refine ⟨3, le_rfl, addOrderOf_dvd_of_nsmul_eq_zero ?_, by norm_num⟩
      rw [succ_nsmul, two_nsmul]; exact h
  obtain ⟨k, aux_sym_9068, hdk, aux_sym_6142⟩ := h_step_41736
  rcases hp.eq_one_or_self_of_dvd _ aux_sym_4142 with h1 | h1
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · have := Nat.le_of_dvd aux_sym_6142 hdk
    omega

end Doubling

section AuxNs6470

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma aux_lt_lem_803 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ}
    (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.mpr hc)

lemma aux_lt_lem_873 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (h : a < b)
    (n : ℕ) (hn : n ≠ 0) : a ^ n < b ^ n := by
  exact pow_lt_pow_left₀ h zero_le hn

lemma aux_lt_lem_1258 {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a + b) ^ n) < D := by
  rw [map_pow] at *
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ h le_rfl) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ le_rfl h) n) ha

lemma aux_lt_lem_953 {n : ℕ} {a : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D) :
    w.valuation L ((-a) ^ n) < D := by
  rwa [map_pow, Valuation.map_neg, ← map_pow]

lemma aux_lt_lem_301 {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a - b) ^ n) < D := by
  rw [sub_eq_add_neg]
  exact aux_lt_lem_1258 w ha (aux_lt_lem_953 w hb)

lemma aux_eq_lem_10413 {n : ℕ} {u a : L} (hu : w.valuation L u = 1) :
    w.valuation L ((u * a) ^ n) = w.valuation L (a ^ n) := by
  rw [map_pow, map_pow, map_mul, hu, one_mul]

lemma aux_lt_lem_1184 {c X : L} {D : WithZero (Multiplicative ℤ)} (hc : w.valuation L (c ^ 3) ≤ D)
    (hX : w.valuation L (X ^ 6) < D) : w.valuation L ((c * X) ^ 2) < D := by
  have hD : D ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hX)
  rw [map_pow] at hc hX ⊢
  rw [map_mul]
  refine lt_of_pow_lt_pow_left' 3 ?_
  calc ((w.valuation L c * w.valuation L X) ^ 2) ^ 3 =
        (w.valuation L c ^ 3) ^ 2 * w.valuation L X ^ 6 := by
        simp only [← pow_mul, mul_pow]
    _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
    _ < D ^ 2 * D := aux_lt_lem_803 (pow_ne_zero 2 hD) hX
    _ = D ^ 3 := (pow_succ D 2).symm

end AuxNs6470

section Exact

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma eq_of_weierstrass_prime_lem_16 (hInt : weierstrassNumberFieldPrimeDef_10) (hInj : weierstrassNumberFieldPrimeDef_16)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (aux_sym_8215 : 5 ≤ p)
    (h_step_14477 : w.valuation L (6 * p : L) = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ)
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((2 * y + W.a₁ * x + W.a₃) ^ 4) = w.valuation L W.Δ := by
  have h_step_38062 := (hInt L W w p x y h hΔ hp h_step_14477 hc hR).2
  refine le_antisymm h_step_38062 (not_lt.mp fun hlt => ?_)
  have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) := (Affine.nonsingular_neg x y).mpr h
  have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
    rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have h_step_17688 := (hInj L W w p x y x (W.toAffine.negY x y) h h' hΔ hp h_step_14477 hc hR hR'
    (by rw [sub_self, mul_zero, zero_pow (by norm_num), map_zero]; exact zero_lt_iff.mpr hD0)
    (by
      have e : 2 * (y - W.toAffine.negY x y) + W.a₁ * (x - x) =
          2 * (2 * y + W.a₁ * x + W.a₃) := by simp only [Affine.negY]; ring
      rw [e, aux_eq_lem_10413 w (aux_eq_lem_5741 w h_step_14477).1]
      exact hlt)).2
  have hneg : (Affine.Point.some x y h : W.toAffine.Point) = -Affine.Point.some x y h := by
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, true_and]
    exact h_step_17688
  have h2 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h = 0 := by
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  exact absurd (eq_zero_of_prime_lem_14 W hp aux_sym_8215 _ hR (Or.inl h2)) (by rintro ⟨⟩)

lemma eq_of_weierstrass_prime_lem (hInt : weierstrassNumberFieldPrimeDef_10) (hInj : weierstrassNumberFieldPrimeDef_16)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (aux_sym_8215 : 5 ≤ p)
    (h_step_14477 : w.valuation L (6 * p : L) = 1)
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
  refine le_antisymm (hInt L W w p x y h hΔ hp h_step_14477 hc' hR).1 (not_lt.mp fun hX => ?_)
  obtain ⟨h2, h3⟩ := aux_eq_lem_5741 w h_step_14477
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have h_step_38062 := eq_of_weierstrass_prime_lem_16 w hInt hInj W hΔ hp aux_sym_8215 h_step_14477 hc' h hR
  have h_step_10022 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_step_8487 : w.valuation L (192 : L) = 1 := by
    rw [show (192 : L) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3]
    simp
  have hrhs : ∀ X' : L, w.valuation L (X' ^ 6) < w.valuation L W.Δ →
      w.valuation L ((X' ^ 3 - 3 * W.c₄ * X') ^ 2) < w.valuation L W.Δ := by
    intro X' hX'
    refine aux_lt_lem_301 w (by rw [← pow_mul]; exact hX') ?_
    rw [mul_assoc, aux_eq_lem_10413 w h3]
    exact aux_lt_lem_1184 w hc' hX'
  have h_step_1480 : w.valuation L (((2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) = w.valuation L W.Δ := by
    rw [← pow_mul]; exact h_step_38062
  rcases hc with ⟨h_step_46974, -⟩ | ⟨h_step_8279, -⟩
  · have e := aux_lem_15365 W h.1
    have h_step_41736 : w.valuation L ((432 * (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) <
        w.valuation L W.Δ := by
      rw [e]
      refine aux_lt_lem_301 w (hrhs _ hX) ?_
      rw [aux_eq_lem_10413 w h2]
      exact h_step_46974
    rw [aux_eq_lem_10413 w h_step_10022, h_step_1480] at h_step_41736
    exact lt_irrefl _ h_step_41736
  · have h_step_33655 : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), map_zero] at h_step_38062
      exact hD0 h_step_38062.symm
    have aux_sym_8036 : y ≠ W.toAffine.negY x y := by
      intro h'
      apply h_step_33655
      rw [Affine.negY] at h'
      linear_combination h'
    have h₂ := Affine.nonsingular_add h h (fun hxy => aux_sym_8036 hxy.right)
    have aux_sym_1264 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
        Affine.Point.some _ _ h₂ := Affine.Point.add_self_of_Y_ne aux_sym_8036
    have hX₂ := aux_lem_7130 W h_step_33655
    generalize W.toAffine.addY x x y (W.toAffine.slope x x y y) = y₂ at h₂ aux_sym_1264
    generalize W.toAffine.addX x x (W.toAffine.slope x x y y) = x₂ at h₂ aux_sym_1264 hX₂
    have hR₂ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [← aux_sym_1264, nsmul_add, hR, add_zero]
    have hA : w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) < w.valuation L W.Δ :=
      aux_lt_lem_301 w (by rw [← pow_mul]; exact hX) h_step_8279
    have hT : w.valuation L ((((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 /
        (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2)) ^ 6) < w.valuation L W.Δ := by
      have aux_sym_8526 : ∀ A B : L, B ≠ 0 → (A ^ 2 / (192 * B ^ 2)) ^ 6 * ((192 : L) ^ 6 * (B ^ 4) ^ 3) =
          (A ^ 3) ^ 4 := by
        intro A B hB
        field_simp
      have aux_sym_6589 := congrArg (w.valuation L) (aux_sym_8526 ((12 * x + W.b₂) ^ 2 - W.c₄) _ h_step_33655)
      rw [map_mul, map_mul, map_pow (w.valuation L) (192 : L), h_step_8487, one_pow, one_mul,
        map_pow (w.valuation L) ((2 * y + W.a₁ * x + W.a₃) ^ 4), h_step_38062,
        map_pow (w.valuation L) (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3)] at aux_sym_6589
      by_contra aux_sym_1561
      push Not at aux_sym_1561
      have hle : w.valuation L W.Δ ^ 4 ≤
          w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) ^ 4 := by
        rw [← aux_sym_6589, pow_succ']
        exact mul_le_mul' aux_sym_1561 le_rfl
      exact absurd hle (not_le.mpr (aux_lt_lem_873 hA 4 (by norm_num)))
    have h_step_4070 : w.valuation L ((12 * x₂ + W.b₂) ^ 6) < w.valuation L W.Δ := by
      rw [hX₂]
      refine aux_lt_lem_301 w hT ?_
      rw [aux_eq_lem_10413 w h2]
      exact hX
    have e₁ := aux_lem_15365 W h.1
    have e₂ := aux_lem_15365 W h₂.1
    have hz : w.valuation L (((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
        (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) ^ 2) < w.valuation L W.Δ := by
      rw [← aux_eq_lem_10413 w h_step_10022]
      have e : 432 * ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
          (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) =
          ((12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂)) -
            ((12 * x₂ + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x₂ + W.b₂)) := by
        linear_combination e₁ - e₂
      rw [e]
      exact aux_lt_lem_301 w (hrhs _ hX) (hrhs _ h_step_4070)
    have aux_sym_6598 : w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ ∨
        w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ := by
      by_contra hno
      push Not at hno
      have h4 := aux_lt_lem_873 hz 2 (by norm_num)
      rw [← map_pow, ← pow_mul, mul_pow, map_mul] at h4
      have hle : w.valuation L W.Δ ^ 2 ≤
          w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) *
            w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) := by
        rw [sq]
        exact mul_le_mul' hno.1 hno.2
      exact absurd h4 (not_lt.mpr hle)
    have h_step_37235 : w.valuation L ((12 * (x₂ - x)) ^ 6) < w.valuation L W.Δ := by
      rw [show 12 * (x₂ - x) = (12 * x₂ + W.b₂) - (12 * x + W.b₂) by ring]
      exact aux_lt_lem_301 w h_step_4070 hX
    have h_step_22978 : (Affine.Point.some x y h : W.toAffine.Point) ≠ 0 := by rintro ⟨⟩
    rcases aux_sym_6598 with hm | hm
    · obtain ⟨ex, aux_sym_5223⟩ := hInj L W w p x₂ y₂ x y h₂ h hΔ hp h_step_14477 hc' hR₂ hR h_step_37235 (by
        rw [show 2 * (y₂ - y) + W.a₁ * (x₂ - x) =
          -(2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) by ring]
        exact aux_lt_lem_953 w hm)
      subst x₂ y₂
      have aux_sym_6294 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          Affine.Point.some x y h := aux_sym_1264
      simp at aux_sym_6294
    · have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) :=
        (Affine.nonsingular_neg x y).mpr h
      have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
        rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
      obtain ⟨ex, aux_sym_5223⟩ := hInj L W w p x₂ y₂ x (W.toAffine.negY x y) h₂ h' hΔ hp h_step_14477 hc' hR₂ hR'
        h_step_37235 (by
          rw [show 2 * (y₂ - W.toAffine.negY x y) + W.a₁ * (x₂ - x) =
            2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃) by simp only [Affine.negY]; ring]
          exact hm)
      subst x₂ y₂
      have hneg : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          -Affine.Point.some x y h := by
        rw [aux_sym_1264, Affine.Point.neg_some]
      have h_step_25751 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h +
          Affine.Point.some x y h = 0 := by
        rw [hneg, neg_add_cancel]
      exact h_step_22978 (eq_zero_of_prime_lem_14 W hp aux_sym_8215 _ hR (Or.inr h_step_25751))

end Exact


section AuxNs5183

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma aux_lt_lem_674 {t s η ε : L} (ht : t ≠ 0)
    (h1 : w.valuation L (s - η * t) < w.valuation L t) (h2 : w.valuation L (η - ε) < 1) :
    w.valuation L (s - ε * t) < w.valuation L t := by
  have e1 : s - ε * t = (s - η * t) + (η - ε) * t := by ring
  have aux_sym_9449 : w.valuation L t ≠ 0 := by simpa using ht
  rw [e1]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul, mul_comm]
  simpa using aux_lt_lem_803 aux_sym_9449 h2

end AuxNs5183

end AuxNs3019.WeierstrassNumberFieldNs8
