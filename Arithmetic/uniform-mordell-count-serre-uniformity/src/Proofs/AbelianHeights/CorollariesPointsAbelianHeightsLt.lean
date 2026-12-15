module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AbelianHeightsNs412

section ArtinGaloisNs206

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma abelian_heights_lt_lem_116 {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a < b) :
    c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 hc)

private lemma matrix_linear_eq_lem_12128 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this
  exact lt_irrefl _ this

private lemma val_le_lem_226 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  exact_mod_cast this

lemma val_eq_lem_218 (p : ℕ) (core_arithmetic_eq_lem_23628 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have h2 := val_le_lem_226 w 2
  have h3 := val_le_lem_226 w 3
  have hp := val_le_lem_226 w p
  push_cast at h2 h3
  have e : (6 * p : L) = 2 * (3 * p) := by ring
  rw [e, map_mul, map_mul] at core_arithmetic_eq_lem_23628
  have h_le_hyp_6996 : w.valuation L 3 * w.valuation L (p : L) ≤ 1 := mul_le_one' h3 hp
  have a2 := matrix_linear_eq_lem_12128 h2 h_le_hyp_6996 core_arithmetic_eq_lem_23628
  rw [a2, one_mul] at core_arithmetic_eq_lem_23628
  exact ⟨a2, matrix_linear_eq_lem_12128 h3 hp core_arithmetic_eq_lem_23628, by rw [mul_comm] at core_arithmetic_eq_lem_23628; exact matrix_linear_eq_lem_12128 hp h3 core_arithmetic_eq_lem_23628⟩

end ArtinGaloisNs206

section Points

variable {L : Type} [Field L]

noncomputable def absDef_580 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x _ _ => 12 * x + E.b₂

noncomputable def absDef_188 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

lemma abelian_heights_eq_lem_2244 (E : WeierstrassCurve L) (P : E.toAffine.Point) :
    absDef_580 E (-P) = absDef_580 E P ∧ absDef_188 E (-P) = -absDef_188 E P := by
  cases P with
  | zero => exact ⟨rfl, by simp [absDef_188]; rfl⟩
  | some x y h =>
    refine ⟨rfl, ?_⟩
    show 2 * E.toAffine.negY x y + E.a₁ * x + E.a₃ = -(2 * y + E.a₁ * x + E.a₃)
    simp only [Affine.negY]
    ring

private lemma abelian_heights_eq_lem_998 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    432 * absDef_188 E P ^ 2 = absDef_580 E P ^ 3 - 3 * E.c₄ * absDef_580 E P - 2 * E.c₆ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [absDef_580, absDef_188, c₄, c₆, b₂, b₄, b₆]
    linear_combination 1728 * he

lemma abelian_heights_eq_lem_484 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    absDef_580 E P = 12 * P.xRep 0 + E.b₂ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => simp [absDef_580, Affine.Point.xRep_some]

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (E : WeierstrassCurve L) (p : ℕ)

structure WittSubspaceNs820 : Prop where
  hΔ : E.Δ ≠ 0
  hp : p.Prime
  prop_fld_1748 : 5 ≤ p
  core_arithmetic_eq_lem_23628 : w.valuation L (6 * p : L) = 1
  hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ

variable {w E p}

lemma val_le_lem_106 (hI : PrimeSpectrumPrimeValStruct14) (hG : WittSubspaceNs820 w E p)
    (P : E.toAffine.Point) (hP : p • P = 0) :
    w.valuation L (absDef_580 E P) ^ 6 ≤ w.valuation L E.Δ ∧
      w.valuation L (absDef_188 E P) ^ 4 ≤ w.valuation L E.Δ := by
  cases P with
  | zero => simp [absDef_580, absDef_188]
  | some x y h =>
    obtain ⟨h1, h2⟩ := hI L E w p x y h hG.hΔ hG.hp hG.core_arithmetic_eq_lem_23628 hG.hc hP
    rw [map_pow] at h1 h2
    exact ⟨h1, h2⟩

lemma abelian_heights_eq_of_val_lem (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22) (hG : WittSubspaceNs820 w E p)
    (P Q : E.toAffine.Point) (hP : p • P = 0) (hQ : p • Q = 0) (hP0 : P ≠ 0) (h_ne_zero_hyp_604 : Q ≠ 0)
    (hX : w.valuation L (absDef_580 E P - absDef_580 E Q) ^ 6 < w.valuation L E.Δ)
    (hY : w.valuation L (absDef_188 E P - absDef_188 E Q) ^ 4 < w.valuation L E.Δ) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl h_ne_zero_hyp_604
    | some x₂ y₂ h₂ =>
      have ex : 12 * (x₁ - x₂) = absDef_580 E (.some x₁ y₁ h₁) - absDef_580 E (.some x₂ y₂ h₂) := by
        simp only [absDef_580]; ring
      have mvpolyPolyMvpolyDef_202 : 2 * (y₁ - y₂) + E.a₁ * (x₁ - x₂) =
          absDef_188 E (.some x₁ y₁ h₁) - absDef_188 E (.some x₂ y₂ h₂) := by
        simp only [absDef_188]; ring
      obtain ⟨rfl, rfl⟩ := matrix_eq_zero_lem_168 L E w p x₁ y₁ x₂ y₂ h₁ h₂ hG.hΔ hG.hp hG.core_arithmetic_eq_lem_23628 hG.hc hP hQ
        (by rw [ex, map_pow]; exact hX) (by rw [mvpolyPolyMvpolyDef_202, map_pow]; exact hY)
      rfl

private lemma zmod_ne_lem (hG : WittSubspaceNs820 w E p) (P : E.toAffine.Point) (hP : p • P = 0)
    (hP0 : P ≠ 0) : P ≠ -P := by
  intro h
  have h2 : (2 : ℕ) • P = 0 := by rw [two_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel P
  have hodd : Odd p := hG.hp.odd_of_ne_two (by have := hG.prop_fld_1748; omega)
  obtain ⟨k, hk⟩ := hodd
  have : p • P = P := by rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  exact hP0 (this.symm.trans hP)

lemma val_eq_lem_386 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    (hG : WittSubspaceNs820 w E p) (P : E.toAffine.Point) (hP : p • P = 0) (hP0 : P ≠ 0) :
    w.valuation L (absDef_188 E P) ^ 4 = w.valuation L E.Δ := by
  refine le_antisymm (val_le_lem_106 hI hG P hP).2 (not_lt.1 fun hlt => ?_)
  have h_le_hyp_10234 : w.valuation L E.Δ ≠ 0 := by simpa using hG.hΔ
  refine zmod_ne_lem hG P hP hP0 (abelian_heights_eq_of_val_lem matrix_eq_zero_lem_168 hG P (-P) hP (by rw [smul_neg, hP, neg_zero])
    hP0 (neg_ne_zero.2 hP0) ?_ ?_)
  · rw [(abelian_heights_eq_lem_2244 E P).1, sub_self, map_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 h_le_hyp_10234
  · rw [(abelian_heights_eq_lem_2244 E P).2, sub_neg_eq_add, ← two_mul, map_mul,
      (val_eq_lem_218 w p hG.core_arithmetic_eq_lem_23628).1, one_mul]
    exact hlt

end Points

section Action

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

noncomputable def abelianHeightsDef_76 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (σ : L →ₐ[F] L)

omit [NumberField L] in
lemma abelian_heights_eq_lem_2446 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    σ (W.baseChange L).b₂ = (W.baseChange L).b₂ ∧ σ (W.baseChange L).a₁ = (W.baseChange L).a₁ ∧
    σ (W.baseChange L).a₃ = (W.baseChange L).a₃ ∧ σ (W.baseChange L).c₄ = (W.baseChange L).c₄ ∧
    σ (W.baseChange L).c₆ = (W.baseChange L).c₆ ∧ σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
  simp only [WeierstrassCurve.baseChange, map_b₂, map_a₁, map_a₃, map_c₄, map_c₆, map_Δ,
    AlgEquiv.commutes, and_self]

lemma abelian_heights_eq_lem_1210 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    absDef_580 _ (abelianHeightsDef_76 W σ P) = σ (absDef_580 _ P) ∧
      absDef_188 _ (abelianHeightsDef_76 W σ P) = σ (absDef_188 _ P) := by
  obtain ⟨hb, polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_5864, -⟩ := abelian_heights_eq_lem_2446 W σ
  cases P with
  | zero => exact ⟨by simp [abelianHeightsDef_76, absDef_580]; rfl, by simp [abelianHeightsDef_76, absDef_188]; rfl⟩
  | some x y h =>
    refine ⟨?_, ?_⟩
    · show 12 * σ x + (W.baseChange L).b₂ = σ (12 * x + (W.baseChange L).b₂)
      rw [map_add, map_mul, hb, map_ofNat]
    · show 2 * σ y + (W.baseChange L).a₁ * σ x + (W.baseChange L).a₃ =
        σ (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃)
      rw [map_add, map_add, map_mul, map_mul, polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_5864, map_ofNat]

omit [NumberField L] in
lemma abelian_heights_ne_zero_lem_172 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) : abelianHeightsDef_76 W σ P ≠ 0 := by
  intro h
  apply hP
  apply Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [map_zero]
  exact h

private lemma val_eq_lem_162 {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) {z : L}
    (hz : w.valuation L z = 1) : w.valuation L (σ z) = 1 := by
  have e : σ z = z + (σ z - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hσ z hz.le)]
  exact hz

lemma val_eq_lem_104 (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ)
    (hΔ : (W.baseChange L).Δ ≠ 0) {a : L} {k : ℕ}
    (ha : w.valuation L a ^ k = w.valuation L (W.baseChange L).Δ) :
    w.valuation L (σ a) ^ k = w.valuation L (W.baseChange L).Δ := by
  have h_le_hyp_10234 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hΔ
  have h1 : w.valuation L (a ^ k / (W.baseChange L).Δ) = 1 := by
    rw [map_div₀, map_pow, ha, div_self h_le_hyp_10234]
  have h2 := val_eq_lem_162 hσ h1
  rw [map_div₀, map_pow, (abelian_heights_eq_lem_2446 W σ).2.2.2.2.2] at h2
  rw [map_div₀, map_pow] at h2
  rwa [div_eq_one_iff_eq h_le_hyp_10234] at h2

private lemma val_lt_lem_300 {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) {a b : L} (hb : b ≠ 0)
    (hab : w.valuation L a ≤ w.valuation L b) (hvb : w.valuation L (σ b) = w.valuation L b) :
    w.valuation L (σ a - σ b / b * a) < w.valuation L b := by
  have h_val_hyp_290 : w.valuation L b ≠ 0 := by simpa using hb
  have h_step_hyp_22900 : σ b ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact h_val_hyp_290 hvb.symm
  have hz : w.valuation L (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hab zero_le
  have core_arithmetic_prop_lem_2620 := hσ (a / b) hz
  rw [map_div₀] at core_arithmetic_prop_lem_2620
  have e : σ a - σ b / b * a = σ b * (σ a / σ b - a / b) := by field_simp
  rw [e, map_mul, hvb]
  simpa using abelian_heights_lt_lem_116 h_val_hyp_290 core_arithmetic_prop_lem_2620

end Action


section h_step_hyp_62326

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma val_lt_lem_252 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a + b) ^ n < D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n) ha

private lemma val_le_lem_92 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a + b) ^ n ≤ D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n).trans hb
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n).trans ha

private lemma val_lt_lem_16 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a - b) ^ n < D := by
  rw [sub_eq_add_neg]
  exact val_lt_lem_252 ha (by rwa [Valuation.map_neg])

private lemma val_le_lem_152 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a - b) ^ n ≤ D := by
  rw [sub_eq_add_neg]
  exact val_le_lem_92 ha (by rwa [Valuation.map_neg])

private lemma abelian_heights_eq_lem_1352 (x : WithZero (Multiplicative ℤ)) (m n : ℕ) :
    (x ^ m) ^ n = x ^ (m * n) := (pow_mul x m n).symm

end h_step_hyp_62326

lemma val_eq_of_prime_spectrum_lem_42 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {E : WeierstrassCurve L}
    {p : ℕ} (hG : WittSubspaceNs820 w E p) (T : E.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ w.valuation L (absDef_580 E (k • T)) ^ 6 = w.valuation L E.Δ := by
  set D := w.valuation L E.Δ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hG.hΔ
  have prop_fld_1748 := hG.prop_fld_1748
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have val_fld_2864 : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    omega
  have h_step_hyp_50432 : p • (2 • T) = 0 := by rw [smul_comm, hpT, smul_zero]
  have h_ne_zero_hyp_1392 : 2 • T ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  obtain ⟨h2, h3, -⟩ := val_eq_lem_218 w p hG.core_arithmetic_eq_lem_23628
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hX1 : w.valuation L (absDef_580 E T) ^ 6 < D := by
    have h1 := coeff_ne_zero_of_val_lem 1 (Or.inl rfl)
    rw [one_nsmul] at h1
    exact lt_of_le_of_ne (val_le_lem_106 hI hG T hpT).1 h1
  have hX2 : w.valuation L (absDef_580 E (2 • T)) ^ 6 < D :=
    lt_of_le_of_ne (val_le_lem_106 hI hG _ h_step_hyp_50432).1 (coeff_ne_zero_of_val_lem 2 (Or.inr rfl))
  have h_step_hyp_53056 : w.valuation L E.c₄ ^ 6 ≤ D ^ 2 := by
    have hc := hG.hc
    rw [map_pow] at hc
    have := pow_le_pow_left₀ zero_le hc 2
    rwa [abelian_heights_eq_lem_1352] at this
  have h_step_hyp_36490 : ∀ X : L, w.valuation L X ^ 6 < D → w.valuation L (X ^ 3) ^ 2 < D := by
    intro X hX
    rw [map_pow, abelian_heights_eq_lem_1352]
    exact hX
  have h_abs_hyp_36 : ∀ X : L, w.valuation L X ^ 6 < D →
      w.valuation L (3 * (E.c₄ * X)) ^ 2 < D := by
    intro X hX
    rw [map_mul, h3, one_mul, map_mul]
    refine lt_of_pow_lt_pow_left₀ 3 zero_le ?_
    calc ((w.valuation L E.c₄ * w.valuation L X) ^ 2) ^ 3
        = w.valuation L E.c₄ ^ 6 * w.valuation L X ^ 6 := by
          rw [abelian_heights_eq_lem_1352, mul_pow]
      _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
      _ < D ^ 2 * D := mul_lt_mul_of_pos_left hX (pow_pos (zero_lt_iff.2 hD0) 2)
      _ = D ^ 3 := by rw [← pow_succ]
  have e : (432 : L) * ((absDef_188 E T - absDef_188 E (2 • T)) * (absDef_188 E T + absDef_188 E (2 • T))) =
      (absDef_580 E T ^ 3 + -(absDef_580 E (2 • T) ^ 3)) +
        (-(3 * (E.c₄ * absDef_580 E T)) + 3 * (E.c₄ * absDef_580 E (2 • T))) := by
    linear_combination abelian_heights_eq_lem_998 E T val_fld_2864 - abelian_heights_eq_lem_998 E (2 • T) h_ne_zero_hyp_1392
  have h_log_hyp_88 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3,
      one_pow, one_pow, mul_one]
  have hrhs : w.valuation L ((absDef_580 E T ^ 3 + -(absDef_580 E (2 • T) ^ 3)) +
      (-(3 * (E.c₄ * absDef_580 E T)) + 3 * (E.c₄ * absDef_580 E (2 • T)))) ^ 2 < D :=
    val_lt_lem_252 (val_lt_lem_252 (h_step_hyp_36490 _ hX1) (by rw [Valuation.map_neg]; exact h_step_hyp_36490 _ hX2))
      (val_lt_lem_252 (by rw [Valuation.map_neg]; exact h_abs_hyp_36 _ hX1) (h_abs_hyp_36 _ hX2))
  rw [← e, map_mul, h_log_hyp_88, one_mul, map_mul, mul_pow] at hrhs
  have h_step_hyp_6868 := val_le_lem_106 hI hG T hpT
  have h_eq_hyp_2182 := val_le_lem_106 hI hG _ h_step_hyp_50432
  rcases lt_or_eq_of_le (val_le_lem_152 h_step_hyp_6868.2 h_eq_hyp_2182.2) with hA | hA
  · have h := abelian_heights_eq_of_val_lem matrix_eq_zero_lem_168 hG T (2 • T) hpT h_step_hyp_50432 val_fld_2864 h_ne_zero_hyp_1392 (val_lt_lem_16 hX1 hX2) hA
    apply val_fld_2864
    calc T = 2 • T - T := by rw [two_nsmul, add_sub_cancel_right]
      _ = 0 := by rw [← h, sub_self]
  rcases lt_or_eq_of_le (val_le_lem_92 h_step_hyp_6868.2 h_eq_hyp_2182.2) with hB | hB
  · have h := abelian_heights_eq_of_val_lem matrix_eq_zero_lem_168 hG T (-(2 • T)) hpT (by rw [smul_neg, h_step_hyp_50432, neg_zero]) val_fld_2864
      (neg_ne_zero.2 h_ne_zero_hyp_1392) (by rw [(abelian_heights_eq_lem_2244 E _).1]; exact val_lt_lem_16 hX1 hX2)
      (by rw [(abelian_heights_eq_lem_2244 E _).2, sub_neg_eq_add]; exact hB)
    have h_le_hyp_5804 : (3 : ℕ) • T = 0 := by
      calc (3 : ℕ) • T = T + 2 • T := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
        _ = -(2 • T) + 2 • T := by rw [← h]
        _ = 0 := neg_add_cancel _
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h_le_hyp_5804
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq := pow_lt_pow_left₀ hrhs zero_le two_ne_zero
  rw [mul_pow, abelian_heights_eq_lem_1352, abelian_heights_eq_lem_1352, hA, hB, sq] at hsq
  exact lt_irrefl _ hsq


section Character

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

lemma val_lt_lem_154 (hI : PrimeSpectrumPrimeValStruct14) (hG : WittSubspaceNs820 w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (h_step_hyp_40824 : w.valuation L (absDef_580 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ P) -
        absDef_580 _ (abelianHeightsDef_76 W σ P₀) / absDef_580 _ P₀ * absDef_580 _ P) <
      w.valuation L (absDef_580 _ P₀) := by
  have h_le_hyp_10234 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : absDef_580 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_step_hyp_40824; exact h_le_hyp_10234 h_step_hyp_40824.symm
  have hab : w.valuation L (absDef_580 _ P) ≤ w.valuation L (absDef_580 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_step_hyp_40824]; exact (val_le_lem_106 hI hG P hP).1
  have hvb : w.valuation L (σ (absDef_580 _ P₀)) = w.valuation L (absDef_580 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1 ?_
    rw [h_step_hyp_40824]; exact val_eq_lem_104 W hσ hG.hΔ h_step_hyp_40824
  rw [(abelian_heights_eq_lem_1210 W σ P).1, (abelian_heights_eq_lem_1210 W σ P₀).1]
  exact val_lt_lem_300 hσ hb hab hvb

lemma val_lt_lem_274 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    (hG : WittSubspaceNs820 w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hP₀ : p • P₀ = 0) (h_ne_zero_hyp_1286 : P₀ ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ P) -
        absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀ * absDef_188 _ P) <
      w.valuation L (absDef_188 _ P₀) := by
  have h_mem_hyp_3916 := val_eq_lem_386 hI matrix_eq_zero_lem_168 hG P₀ hP₀ h_ne_zero_hyp_1286
  have h_le_hyp_10234 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : absDef_188 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_mem_hyp_3916; exact h_le_hyp_10234 h_mem_hyp_3916.symm
  have hab : w.valuation L (absDef_188 _ P) ≤ w.valuation L (absDef_188 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le ?_
    rw [h_mem_hyp_3916]; exact (val_le_lem_106 hI hG P hP).2
  have hvb : w.valuation L (σ (absDef_188 _ P₀)) = w.valuation L (absDef_188 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1 ?_
    rw [h_mem_hyp_3916]; exact val_eq_lem_104 W hσ hG.hΔ h_mem_hyp_3916
  rw [(abelian_heights_eq_lem_1210 W σ P).2, (abelian_heights_eq_lem_1210 W σ P₀).2]
  exact val_lt_lem_300 hσ hb hab hvb

end Character

end AbelianHeightsNs412

end Corollaries
