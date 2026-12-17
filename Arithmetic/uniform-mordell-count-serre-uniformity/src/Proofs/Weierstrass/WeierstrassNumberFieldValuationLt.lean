module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLt3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AuxNs4738

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma aux_sym_8758 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma aux_lem_17280 {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma lt_of_alg_hom_lem {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma aux_sym_2045 {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma aux_sym_7874 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma of_alg_hom_lem_174 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    (hG : AuxNs4701 w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_step_35718 : P₀ ≠ 0)
    (h_step_36059 : w.valuation L (auxDef_14106 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (h_step_15048 : (weierstrassAlgHomDef W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ P₀) / auxDef_14106 _ P₀ - 1) < 1)
    (hχ : w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀ - 1) < 1 ∨
      w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀ + 1) < 1) : False := by
  have h_step_36501 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact h_step_15048 (by rw [map_zero])
  have h_step_17265 : weierstrassAlgHomDef W σ S ≠ 0 := ne_zero_of_weierstrass_alg_hom_lem W σ hS0
  have h_step_23319 : p • weierstrassAlgHomDef W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have h_step_50514 := aux_eq_lem_14040 hI aux_sym_5952 hG P₀ hP₀ h_step_35718
  have h_step_12211 : w.valuation L (auxDef_14106 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_step_36059; exact h_step_36501 h_step_36059.symm
  have h_step_25833 : w.valuation L (weierstrassDef_18 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_step_50514; exact h_step_36501 h_step_50514.symm
  have h_step_51493 : w.valuation L (auxDef_14106 _ S) ≤ w.valuation L (auxDef_14106 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [h_step_36059]; exact (aux_le_lem_4210 hI hG S hS).1)
  have h_step_53827 : w.valuation L (weierstrassDef_18 _ S) ≤ w.valuation L (weierstrassDef_18 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [h_step_50514]; exact (aux_le_lem_4210 hI hG S hS).2)
  have hX := aux_lem_17280 (aux_sym_5672 hI hG hσ P₀ h_step_36059 S hS) h1 h_step_51493 h_step_12211
  rw [one_mul] at hX
  have h_step_40211 : w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ S) - auxDef_14106 _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← h_step_36059]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := aux_lem_17280 (aux_sym_9984 hI aux_sym_5952 hG hσ P₀ hP₀ h_step_35718 S hS) hc h_step_53827 h_step_25833
    rw [one_mul] at hY
    have h_step_38062 : w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ S) - weierstrassDef_18 _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_step_50514]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact h_step_15048 (by rw [aux_eq_lem_1290 aux_sym_5952 hG _ _ h_step_23319 hS h_step_17265 hS0 h_step_40211 h_step_38062])
  · have hY := aux_lem_17280 (s := -1) (aux_sym_9984 hI aux_sym_5952 hG hσ P₀ hP₀ h_step_35718 S hS)
      (by rwa [sub_neg_eq_add]) h_step_53827 h_step_25833
    have e : weierstrassDef_18 _ (weierstrassAlgHomDef W σ S) - (-1) * weierstrassDef_18 _ S =
        weierstrassDef_18 _ (weierstrassAlgHomDef W σ S) - weierstrassDef_18 _ (-S) := by
      rw [(eq_of_weierstrass_lem_75 _ S).2]; ring
    rw [e] at hY
    have h_step_38062 : w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ S) - weierstrassDef_18 _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_step_50514]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have h_step_32027 : w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ S) - auxDef_14106 _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(eq_of_weierstrass_lem_75 _ S).1]; exact h_step_40211
    have := aux_eq_lem_1290 aux_sym_5952 hG _ _ h_step_23319 (by rw [smul_neg, hS, neg_zero]) h_step_17265
      (neg_ne_zero.2 hS0) h_step_32027 h_step_38062
    exact h_step_15048 (by rw [this, Affine.Point.xRep_neg])

end Cases

section h_step_42914

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma eq_zero_of_alg_hom_lem_4 (hG : AuxNs4701 w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : auxDef_13038 w σ) {h_step_30717 η α χ : L} (h_step_12211 : h_step_30717 ≠ 0) (h_step_25833 : η ≠ 0)
    (h_step_36059 : w.valuation L h_step_30717 ^ 6 = w.valuation L (W.baseChange L).Δ)
    (h_step_50514 : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (h_step_44372 : σ h_step_30717 = α * h_step_30717) (h_step_4438 : σ η = χ * η)
    (aux_sym_6094 : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (aux_sym_4971 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (aux_sym_4971 (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, h_step_8279, h_step_46974, -⟩ := eq_of_weierstrass_alg_hom_lem_13 W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have h_step_36501 : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have h_step_30831 : w.valuation L h_step_30717 ≠ 0 := by simpa using h_step_12211
  have h_step_46391 : w.valuation L η ≠ 0 := by simpa using h_step_25833
  obtain ⟨h2, h3, -⟩ := aux_eq_lem_7152 w p hG.aux_sym_10106
  have h_step_12060 : w.valuation L (σ h_step_30717) = w.valuation L h_step_30717 :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [h_step_36059]; exact eq_of_weierstrass_alg_hom_lem_4 W hσ hΔ h_step_36059)
  have h_step_45911 : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [h_step_50514]; exact eq_of_weierstrass_alg_hom_lem_4 W hσ hΔ h_step_50514)
  have h_step_1659 : w.valuation L α = 1 := by
    rw [h_step_44372, map_mul] at h_step_12060
    calc w.valuation L α = w.valuation L α * w.valuation L h_step_30717 / w.valuation L h_step_30717 := by
          rw [mul_div_assoc, div_self h_step_30831, mul_one]
      _ = 1 := by rw [h_step_12060, div_self h_step_30831]
  have h_step_5235 : w.valuation L χ = 1 := by
    rw [h_step_4438, map_mul] at h_step_45911
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self h_step_46391, mul_one]
      _ = 1 := by rw [h_step_45911, div_self h_step_46391]
  have h_step_30991 : χ ≠ 0 := by intro h; rw [h, map_zero] at h_step_5235; exact zero_ne_one h_step_5235
  have h_step_48706 : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, h_step_5235, one_pow]
  have h_step_10744 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_step_3190 : w.valuation L (h_step_30717 ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L h_step_30717 ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [h_step_36059, h_step_50514])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ h_step_46391)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have h_step_4865 : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have h_step_6579 : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (aux_sym_7874 h_step_4865 h_step_10744.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, h_step_50514, div_self h_step_36501]
  have h_step_10688 : w.valuation L (E.c₄ * h_step_30717 / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * h_step_30717 / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (h_step_30717 ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, h_step_3190, hunit, mul_one, mul_one]
  have h_step_3241 : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have h_step_52577 : w.valuation L (E.c₄ * h_step_30717 / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [h_step_10688, one_pow]; exact h_step_4865)
  have h_step_3608 : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [h_step_3241, one_pow]; exact h_step_6579)
  have aux_sym_8664 : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (h_step_30717 ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (h_step_30717 ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, h_step_44372, h_step_4438]; field_simp
    have := aux_sym_2045 h_step_3190 (lt_of_alg_hom_lem hσ h_step_3190.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, h_step_48706, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, h_step_4438, h_step_46974]; field_simp
    have := lt_of_alg_hom_lem hσ h_step_3608 hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, h_step_48706, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * h_step_30717 / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * h_step_30717 / η ^ 2) = α / χ ^ 2 * (E.c₄ * h_step_30717 / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, h_step_44372, h_step_4438, h_step_8279]; field_simp
    have := lt_of_alg_hom_lem hσ h_step_52577 hr
    rw [show E.c₄ * h_step_30717 / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * h_step_30717 / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, h_step_48706, one_mul]
    exact this
  have h_step_33451 := aux_sym_7874 h_step_1659.le (le_of_eq (map_one _))
  have h_step_48766 := aux_sym_7874 h_step_5235.le (le_of_eq (map_one _))
  have h_step_49728 : aux_sym_4971 E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le h_step_6579 with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm h_step_4865 (not_lt.1 fun aux_sym_5952 => ?_)
      have := Valuation.map_sub_lt _ aux_sym_5952 hK
      rw [hrel, h_step_10744] at this
      exact lt_irrefl _ this
    have h_step_20236 : w.valuation L (E.c₄ * h_step_30717 / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_step_10688, hJ1, one_pow])
    have hc' := aux_sym_2045 h_step_20236 hc
    have h_step_32283 : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ aux_sym_8664 hc'
    have h_step_12413 : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases aux_sym_8758 h_step_33451.1 h_step_33451.2 (aux_sym_2045 h_step_1659 h_step_32283) with hm | hp1
    · exfalso
      refine aux_sym_6094 hm (aux_sym_8758 h_step_48766.1 h_step_48766.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ h_step_12413 hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ h_step_12413 hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq h_step_36501] at hJ1; exact hJ1
      · rw [h_step_49728, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have h_step_22376 : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [h_step_3241, hK, one_pow])
    have hb' := aux_sym_2045 h_step_22376 hb
    have h_step_41207 : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine aux_sym_8758 h_step_48766.1 h_step_48766.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => aux_sym_6094 h h_step_41207
    have h_step_46893 : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne h_step_4865 fun hJ1 => hα1 ?_
      have h_step_20236 : w.valuation L (E.c₄ * h_step_30717 / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_step_10688, hJ1, one_pow])
      have hc' := aux_sym_2045 h_step_20236 hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have h_step_24437 : w.valuation L (α - 1) = 1 := le_antisymm h_step_33451.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ aux_sym_8664 hb'
    have hq := aux_sym_2045 h_step_24437 h31
    set θ₁ := ξ ^ 4 with hθ₁
    have h_step_17435 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have h_step_33380 : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 h_step_17435]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h_step_33380)
    have h_step_22674 : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, h_step_17435, map_one, one_pow])
    have h_step_47839 : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, h_step_22674, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (aux_sym_4971 E) < 1 := by rw [h_step_49728]; exact h_step_46893
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq h_step_36501] at hK; exact hK
    right
    rcases aux_sym_8758 (aux_sym_7874 h_step_1659.le h_step_22674.le).1 (aux_sym_7874 h_step_1659.le h_step_47839.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, h_step_41207, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, h_step_41207, hK', hJ'⟩

lemma aux_sym_8873 (hI : weierstrassNumberFieldPrimeDef_10) (aux_sym_5952 : weierstrassNumberFieldPrimeDef_16)
    (hG : AuxNs4701 w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : auxDef_13038 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_step_35718 : P₀ ≠ 0)
    (h_step_36059 : w.valuation L (auxDef_14106 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (h_step_15048 : (weierstrassAlgHomDef W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ P₀) / auxDef_14106 _ P₀ + 1) < 1 ∧
      w.valuation L ((weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (aux_sym_4971 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ P₀) / auxDef_14106 _ P₀ - θ) < 1 ∧
      (w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀ - 1) < 1 ∨
        w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (aux_sym_4971 (W.baseChange L)) < 1) := by
  have h_step_36501 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have h_step_50514 := aux_eq_lem_14040 hI aux_sym_5952 hG P₀ hP₀ h_step_35718
  have h_step_12211 : auxDef_14106 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_step_36059; exact h_step_36501 h_step_36059.symm
  have h_step_25833 : weierstrassDef_18 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_step_50514; exact h_step_36501 h_step_50514.symm
  refine eq_zero_of_alg_hom_lem_4 hG hσ h_step_12211 h_step_25833 h_step_36059 h_step_50514 ?_ ?_
    (of_alg_hom_lem_174 hI aux_sym_5952 hG hσ P₀ hP₀ h_step_35718 h_step_36059 S hS h_step_15048) ξ hξ
  · rw [div_mul_cancel₀ _ h_step_12211, (eq_of_weierstrass_alg_hom_lem_8 W σ P₀).1]
  · rw [div_mul_cancel₀ _ h_step_25833, (eq_of_weierstrass_alg_hom_lem_8 W σ P₀).2]

end h_step_42914

end AuxNs4738

end AuxNs3019
