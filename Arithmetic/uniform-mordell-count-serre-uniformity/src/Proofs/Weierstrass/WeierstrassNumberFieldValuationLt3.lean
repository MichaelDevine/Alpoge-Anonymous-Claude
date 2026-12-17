module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AuxNs4738

section AuxStruct41

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma aux_lt_lem_955 {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a < b) :
    c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 hc)

private lemma aux_eq_lem_14335 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this
  exact lt_irrefl _ this

private lemma aux_le_lem_7896 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  exact_mod_cast this

lemma aux_eq_lem_7152 (p : ℕ) (aux_sym_10106 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have h2 := aux_le_lem_7896 w 2
  have h3 := aux_le_lem_7896 w 3
  have hp := aux_le_lem_7896 w p
  push_cast at h2 h3
  have e : (6 * p : L) = 2 * (3 * p) := by ring
  rw [e, map_mul, map_mul] at aux_sym_10106
  have h_step_25092 : w.valuation L 3 * w.valuation L (p : L) ≤ 1 := mul_le_one' h3 hp
  have a2 := aux_eq_lem_14335 h2 h_step_25092 aux_sym_10106
  rw [a2, one_mul] at aux_sym_10106
  exact ⟨a2, aux_eq_lem_14335 h3 hp aux_sym_10106, by rw [mul_comm] at aux_sym_10106; exact aux_eq_lem_14335 hp h3 aux_sym_10106⟩

end AuxStruct41

section Points

variable {L : Type} [Field L]

noncomputable def auxDef_14106 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x _ _ => 12 * x + E.b₂

noncomputable def weierstrassDef_18 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

lemma eq_of_weierstrass_lem_75 (E : WeierstrassCurve L) (P : E.toAffine.Point) :
    auxDef_14106 E (-P) = auxDef_14106 E P ∧ weierstrassDef_18 E (-P) = -weierstrassDef_18 E P := by
  cases P with
  | zero => exact ⟨rfl, by simp [weierstrassDef_18]; rfl⟩
  | some x y h =>
    refine ⟨rfl, ?_⟩
    show 2 * E.toAffine.negY x y + E.a₁ * x + E.a₃ = -(2 * y + E.a₁ * x + E.a₃)
    simp only [Affine.negY]
    ring

private lemma eq_of_weierstrass_lem_28 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    432 * weierstrassDef_18 E P ^ 2 = auxDef_14106 E P ^ 3 - 3 * E.c₄ * auxDef_14106 E P - 2 * E.c₆ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [auxDef_14106, weierstrassDef_18, c₄, c₆, b₂, b₄, b₆]
    linear_combination 1728 * he

lemma aux_eq_lem_2695 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    auxDef_14106 E P = 12 * P.xRep 0 + E.b₂ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => simp [auxDef_14106, Affine.Point.xRep_some]

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (E : WeierstrassCurve L) (p : ℕ)

structure AuxNs4701 : Prop where
  hΔ : E.Δ ≠ 0
  hp : p.Prime
  aux_sym_8215 : 5 ≤ p
  aux_sym_10106 : w.valuation L (6 * p : L) = 1
  hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ

variable {w E p}

lemma aux_le_lem_4210 (hI : weierstrassNumberFieldPrimeDef_10) (hG : AuxNs4701 w E p)
    (P : E.toAffine.Point) (hP : p • P = 0) :
    w.valuation L (auxDef_14106 E P) ^ 6 ≤ w.valuation L E.Δ ∧
      w.valuation L (weierstrassDef_18 E P) ^ 4 ≤ w.valuation L E.Δ := by
  cases P with
  | zero => simp [auxDef_14106, weierstrassDef_18]
  | some x y h =>
    obtain ⟨h1, h2⟩ := hI L E w p x y h hG.hΔ hG.hp hG.aux_sym_10106 hG.hc hP
    rw [map_pow] at h1 h2
    exact ⟨h1, h2⟩

lemma aux_eq_lem_1290 (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16) (hG : AuxNs4701 w E p)
    (P Q : E.toAffine.Point) (hP : p • P = 0) (hQ : p • Q = 0) (hP0 : P ≠ 0) (h_step_17208 : Q ≠ 0)
    (hX : w.valuation L (auxDef_14106 E P - auxDef_14106 E Q) ^ 6 < w.valuation L E.Δ)
    (hY : w.valuation L (weierstrassDef_18 E P - weierstrassDef_18 E Q) ^ 4 < w.valuation L E.Δ) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl h_step_17208
    | some x₂ y₂ h₂ =>
      have ex : 12 * (x₁ - x₂) = auxDef_14106 E (.some x₁ y₁ h₁) - auxDef_14106 E (.some x₂ y₂ h₂) := by
        simp only [auxDef_14106]; ring
      have aux_sym_5223 : 2 * (y₁ - y₂) + E.a₁ * (x₁ - x₂) =
          weierstrassDef_18 E (.some x₁ y₁ h₁) - weierstrassDef_18 E (.some x₂ y₂ h₂) := by
        simp only [weierstrassDef_18]; ring
      obtain ⟨rfl, rfl⟩ := aux_sym_5952 L E w p x₁ y₁ x₂ y₂ h₁ h₂ hG.hΔ hG.hp hG.aux_sym_10106 hG.hc hP hQ
        (by rw [ex, map_pow]; exact hX) (by rw [aux_sym_5223, map_pow]; exact hY)
      rfl

private lemma aux_ne_lem_10 (hG : AuxNs4701 w E p) (P : E.toAffine.Point) (hP : p • P = 0)
    (hP0 : P ≠ 0) : P ≠ -P := by
  intro h
  have h2 : (2 : ℕ) • P = 0 := by rw [two_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel P
  have hodd : Odd p := hG.hp.odd_of_ne_two (by have := hG.aux_sym_8215; omega)
  obtain ⟨k, hk⟩ := hodd
  have : p • P = P := by rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  exact hP0 (this.symm.trans hP)

lemma aux_eq_lem_14040 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    (hG : AuxNs4701 w E p) (P : E.toAffine.Point) (hP : p • P = 0) (hP0 : P ≠ 0) :
    w.valuation L (weierstrassDef_18 E P) ^ 4 = w.valuation L E.Δ := by
  refine le_antisymm (aux_le_lem_4210 hI hG P hP).2 (not_lt.1 fun hlt => ?_)
  have h_step_36501 : w.valuation L E.Δ ≠ 0 := by simpa using hG.hΔ
  refine aux_ne_lem_10 hG P hP hP0 (aux_eq_lem_1290 aux_sym_5952 hG P (-P) hP (by rw [smul_neg, hP, neg_zero])
    hP0 (neg_ne_zero.2 hP0) ?_ ?_)
  · rw [(eq_of_weierstrass_lem_75 E P).1, sub_self, map_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 h_step_36501
  · rw [(eq_of_weierstrass_lem_75 E P).2, sub_neg_eq_add, ← two_mul, map_mul,
      (aux_eq_lem_7152 w p hG.aux_sym_10106).1, one_mul]
    exact hlt

end Points

section Action

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

noncomputable def weierstrassAlgHomDef (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (σ : L →ₐ[F] L)

omit [NumberField L] in
lemma eq_of_weierstrass_alg_hom_lem_13 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    σ (W.baseChange L).b₂ = (W.baseChange L).b₂ ∧ σ (W.baseChange L).a₁ = (W.baseChange L).a₁ ∧
    σ (W.baseChange L).a₃ = (W.baseChange L).a₃ ∧ σ (W.baseChange L).c₄ = (W.baseChange L).c₄ ∧
    σ (W.baseChange L).c₆ = (W.baseChange L).c₆ ∧ σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
  simp only [WeierstrassCurve.baseChange, map_b₂, map_a₁, map_a₃, map_c₄, map_c₆, map_Δ,
    AlgEquiv.commutes, and_self]

lemma eq_of_weierstrass_alg_hom_lem_8 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    auxDef_14106 _ (weierstrassAlgHomDef W σ P) = σ (auxDef_14106 _ P) ∧
      weierstrassDef_18 _ (weierstrassAlgHomDef W σ P) = σ (weierstrassDef_18 _ P) := by
  obtain ⟨hb, aux_sym_4153, aux_sym_8664, -⟩ := eq_of_weierstrass_alg_hom_lem_13 W σ
  cases P with
  | zero => exact ⟨by simp [weierstrassAlgHomDef, auxDef_14106]; rfl, by simp [weierstrassAlgHomDef, weierstrassDef_18]; rfl⟩
  | some x y h =>
    refine ⟨?_, ?_⟩
    · show 12 * σ x + (W.baseChange L).b₂ = σ (12 * x + (W.baseChange L).b₂)
      rw [map_add, map_mul, hb, map_ofNat]
    · show 2 * σ y + (W.baseChange L).a₁ * σ x + (W.baseChange L).a₃ =
        σ (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃)
      rw [map_add, map_add, map_mul, map_mul, aux_sym_4153, aux_sym_8664, map_ofNat]

omit [NumberField L] in
lemma ne_zero_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) : weierstrassAlgHomDef W σ P ≠ 0 := by
  intro h
  apply hP
  apply Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [map_zero]
  exact h

private lemma eq_of_alg_hom_lem_85 {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ) {z : L}
    (hz : w.valuation L z = 1) : w.valuation L (σ z) = 1 := by
  have e : σ z = z + (σ z - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hσ z hz.le)]
  exact hz

lemma eq_of_weierstrass_alg_hom_lem_4 (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ)
    (hΔ : (W.baseChange L).Δ ≠ 0) {a : L} {k : ℕ}
    (ha : w.valuation L a ^ k = w.valuation L (W.baseChange L).Δ) :
    w.valuation L (σ a) ^ k = w.valuation L (W.baseChange L).Δ := by
  have h_step_36501 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hΔ
  have h1 : w.valuation L (a ^ k / (W.baseChange L).Δ) = 1 := by
    rw [map_div₀, map_pow, ha, div_self h_step_36501]
  have h2 := eq_of_alg_hom_lem_85 hσ h1
  rw [map_div₀, map_pow, (eq_of_weierstrass_alg_hom_lem_13 W σ).2.2.2.2.2] at h2
  rw [map_div₀, map_pow] at h2
  rwa [div_eq_one_iff_eq h_step_36501] at h2

private lemma lt_of_alg_hom_lem_36 {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ) {a b : L} (hb : b ≠ 0)
    (hab : w.valuation L a ≤ w.valuation L b) (hvb : w.valuation L (σ b) = w.valuation L b) :
    w.valuation L (σ a - σ b / b * a) < w.valuation L b := by
  have h_step_47557 : w.valuation L b ≠ 0 := by simpa using hb
  have h_step_20271 : σ b ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact h_step_47557 hvb.symm
  have hz : w.valuation L (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hab zero_le
  have aux_sym_7472 := hσ (a / b) hz
  rw [map_div₀] at aux_sym_7472
  have e : σ a - σ b / b * a = σ b * (σ a / σ b - a / b) := by field_simp
  rw [e, map_mul, hvb]
  simpa using aux_lt_lem_955 h_step_47557 aux_sym_7472

end Action


section h_step_55188

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma aux_lt_lem_1098 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a + b) ^ n < D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n) ha

private lemma aux_sym_4218 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a + b) ^ n ≤ D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n).trans hb
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n).trans ha

private lemma aux_lt_lem_74 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a - b) ^ n < D := by
  rw [sub_eq_add_neg]
  exact aux_lt_lem_1098 ha (by rwa [Valuation.map_neg])

private lemma aux_sym_5825 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a - b) ^ n ≤ D := by
  rw [sub_eq_add_neg]
  exact aux_sym_4218 ha (by rwa [Valuation.map_neg])

private lemma aux_eq_lem_6815 (x : WithZero (Multiplicative ℤ)) (m n : ℕ) :
    (x ^ m) ^ n = x ^ (m * n) := (pow_mul x m n).symm

end h_step_55188

lemma eq_of_weierstrass_number_field_lem_4 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {E : WeierstrassCurve L}
    {p : ℕ} (hG : AuxNs4701 w E p) (T : E.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ w.valuation L (auxDef_14106 E (k • T)) ^ 6 = w.valuation L E.Δ := by
  set D := w.valuation L E.Δ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hG.hΔ
  have aux_sym_8215 := hG.aux_sym_8215
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have aux_sym_4786 : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    omega
  have h_step_44630 : p • (2 • T) = 0 := by rw [smul_comm, hpT, smul_zero]
  have h_step_38752 : 2 • T ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  obtain ⟨h2, h3, -⟩ := aux_eq_lem_7152 w p hG.aux_sym_10106
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hX1 : w.valuation L (auxDef_14106 E T) ^ 6 < D := by
    have h1 := aux_sym_8036 1 (Or.inl rfl)
    rw [one_nsmul] at h1
    exact lt_of_le_of_ne (aux_le_lem_4210 hI hG T hpT).1 h1
  have hX2 : w.valuation L (auxDef_14106 E (2 • T)) ^ 6 < D :=
    lt_of_le_of_ne (aux_le_lem_4210 hI hG _ h_step_44630).1 (aux_sym_8036 2 (Or.inr rfl))
  have h_step_46974 : w.valuation L E.c₄ ^ 6 ≤ D ^ 2 := by
    have hc := hG.hc
    rw [map_pow] at hc
    have := pow_le_pow_left₀ zero_le hc 2
    rwa [aux_eq_lem_6815] at this
  have h_step_32201 : ∀ X : L, w.valuation L X ^ 6 < D → w.valuation L (X ^ 3) ^ 2 < D := by
    intro X hX
    rw [map_pow, aux_eq_lem_6815]
    exact hX
  have h_step_12338 : ∀ X : L, w.valuation L X ^ 6 < D →
      w.valuation L (3 * (E.c₄ * X)) ^ 2 < D := by
    intro X hX
    rw [map_mul, h3, one_mul, map_mul]
    refine lt_of_pow_lt_pow_left₀ 3 zero_le ?_
    calc ((w.valuation L E.c₄ * w.valuation L X) ^ 2) ^ 3
        = w.valuation L E.c₄ ^ 6 * w.valuation L X ^ 6 := by
          rw [aux_eq_lem_6815, mul_pow]
      _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
      _ < D ^ 2 * D := mul_lt_mul_of_pos_left hX (pow_pos (zero_lt_iff.2 hD0) 2)
      _ = D ^ 3 := by rw [← pow_succ]
  have e : (432 : L) * ((weierstrassDef_18 E T - weierstrassDef_18 E (2 • T)) * (weierstrassDef_18 E T + weierstrassDef_18 E (2 • T))) =
      (auxDef_14106 E T ^ 3 + -(auxDef_14106 E (2 • T) ^ 3)) +
        (-(3 * (E.c₄ * auxDef_14106 E T)) + 3 * (E.c₄ * auxDef_14106 E (2 • T))) := by
    linear_combination eq_of_weierstrass_lem_28 E T aux_sym_4786 - eq_of_weierstrass_lem_28 E (2 • T) h_step_38752
  have h_step_10022 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3,
      one_pow, one_pow, mul_one]
  have hrhs : w.valuation L ((auxDef_14106 E T ^ 3 + -(auxDef_14106 E (2 • T) ^ 3)) +
      (-(3 * (E.c₄ * auxDef_14106 E T)) + 3 * (E.c₄ * auxDef_14106 E (2 • T)))) ^ 2 < D :=
    aux_lt_lem_1098 (aux_lt_lem_1098 (h_step_32201 _ hX1) (by rw [Valuation.map_neg]; exact h_step_32201 _ hX2))
      (aux_lt_lem_1098 (by rw [Valuation.map_neg]; exact h_step_12338 _ hX1) (h_step_12338 _ hX2))
  rw [← e, map_mul, h_step_10022, one_mul, map_mul, mul_pow] at hrhs
  have h_step_6004 := aux_le_lem_4210 hI hG T hpT
  have h_step_12513 := aux_le_lem_4210 hI hG _ h_step_44630
  rcases lt_or_eq_of_le (aux_sym_5825 h_step_6004.2 h_step_12513.2) with hA | hA
  · have h := aux_eq_lem_1290 aux_sym_5952 hG T (2 • T) hpT h_step_44630 aux_sym_4786 h_step_38752 (aux_lt_lem_74 hX1 hX2) hA
    apply aux_sym_4786
    calc T = 2 • T - T := by rw [two_nsmul, add_sub_cancel_right]
      _ = 0 := by rw [← h, sub_self]
  rcases lt_or_eq_of_le (aux_sym_4218 h_step_6004.2 h_step_12513.2) with hB | hB
  · have h := aux_eq_lem_1290 aux_sym_5952 hG T (-(2 • T)) hpT (by rw [smul_neg, h_step_44630, neg_zero]) aux_sym_4786
      (neg_ne_zero.2 h_step_38752) (by rw [(eq_of_weierstrass_lem_75 E _).1]; exact aux_lt_lem_74 hX1 hX2)
      (by rw [(eq_of_weierstrass_lem_75 E _).2, sub_neg_eq_add]; exact hB)
    have h_step_20833 : (3 : ℕ) • T = 0 := by
      calc (3 : ℕ) • T = T + 2 • T := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
        _ = -(2 • T) + 2 • T := by rw [← h]
        _ = 0 := neg_add_cancel _
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h_step_20833
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq := pow_lt_pow_left₀ hrhs zero_le two_ne_zero
  rw [mul_pow, aux_eq_lem_6815, aux_eq_lem_6815, hA, hB, sq] at hsq
  exact lt_irrefl _ hsq


section Character

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

lemma aux_sym_5672 (hI : weierstrassNumberFieldPrimeDef_10) (hG : AuxNs4701 w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (h_step_36059 : w.valuation L (auxDef_14106 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ P) -
        auxDef_14106 _ (weierstrassAlgHomDef W σ P₀) / auxDef_14106 _ P₀ * auxDef_14106 _ P) <
      w.valuation L (auxDef_14106 _ P₀) := by
  have h_step_36501 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : auxDef_14106 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_step_36059; exact h_step_36501 h_step_36059.symm
  have hab : w.valuation L (auxDef_14106 _ P) ≤ w.valuation L (auxDef_14106 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_step_36059]; exact (aux_le_lem_4210 hI hG P hP).1
  have hvb : w.valuation L (σ (auxDef_14106 _ P₀)) = w.valuation L (auxDef_14106 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1 ?_
    rw [h_step_36059]; exact eq_of_weierstrass_alg_hom_lem_4 W hσ hG.hΔ h_step_36059
  rw [(eq_of_weierstrass_alg_hom_lem_8 W σ P).1, (eq_of_weierstrass_alg_hom_lem_8 W σ P₀).1]
  exact lt_of_alg_hom_lem_36 hσ hb hab hvb

lemma aux_sym_9984 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    (hG : AuxNs4701 w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hP₀ : p • P₀ = 0) (h_step_35718 : P₀ ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ P) -
        weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀ * weierstrassDef_18 _ P) <
      w.valuation L (weierstrassDef_18 _ P₀) := by
  have h_step_50514 := aux_eq_lem_14040 hI aux_sym_5952 hG P₀ hP₀ h_step_35718
  have h_step_36501 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : weierstrassDef_18 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_step_50514; exact h_step_36501 h_step_50514.symm
  have hab : w.valuation L (weierstrassDef_18 _ P) ≤ w.valuation L (weierstrassDef_18 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le ?_
    rw [h_step_50514]; exact (aux_le_lem_4210 hI hG P hP).2
  have hvb : w.valuation L (σ (weierstrassDef_18 _ P₀)) = w.valuation L (weierstrassDef_18 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1 ?_
    rw [h_step_50514]; exact eq_of_weierstrass_alg_hom_lem_4 W hσ hG.hΔ h_step_50514
  rw [(eq_of_weierstrass_alg_hom_lem_8 W σ P).2, (eq_of_weierstrass_alg_hom_lem_8 W σ P₀).2]
  exact lt_of_alg_hom_lem_36 hσ hb hab hvb

end Character

end AuxNs4738

end AuxNs3019
