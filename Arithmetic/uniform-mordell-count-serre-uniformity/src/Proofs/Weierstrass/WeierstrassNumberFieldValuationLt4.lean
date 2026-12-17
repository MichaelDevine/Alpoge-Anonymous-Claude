module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLt
public import Proofs.Weierstrass.WeierstrassNumberFieldZmodEq
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomEq4
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly6
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation9

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open AuxNs4738

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma aux_lem_30829 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma aux_lem_16449 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma aux_lem_353 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma aux_le_lem_6381 {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma eq_of_weierstrass_lem_43 {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h₂ =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

end Main

section Final

private lemma eq_of_weierstrass_alg_hom_lem_3 {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (weierstrassAlgHomDef W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (weierstrassAlgHomDef W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma aux_eq_zero_lem_377 {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have aux_sym_10106 : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) aux_sym_10106
  · linear_combination h

private lemma aux_lem_7162 {p : ℕ} (aux_sym_8215 : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem aux_lem_15714 : auxDef_7033 := by
  intro hI aux_sym_5952 F L _ _ _ _ W p T w ξ hΔ hp aux_sym_8215 hT hξ h_step_38998
  obtain ⟨aux_sym_10106, hc', σ, hσ, h_step_52940, S, hS, h_step_15048⟩ := h_step_38998
  have h_step_39509 : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have h_step_36501 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_step_39509
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ h_step_36501).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : AuxNs4701 w (W.baseChange L) p := ⟨h_step_39509, hp, aux_sym_8215, aux_sym_10106, hc⟩
  obtain ⟨v2, v3, -⟩ := aux_eq_lem_7152 w p aux_sym_10106
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have h_step_33651 : weierstrassAlgHomDef W σ T ∈ AddSubgroup.zmultiples T := h_step_52940
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h_step_33651
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have aux_sym_4786 : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, h_step_36059⟩ := eq_of_weierstrass_number_field_lem_4 hI aux_sym_5952 hG T hT
  set P₀ := k • T with h_step_13975
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h_step_34836 : addOrderOf P₀ = p := by
    have aux_sym_514 : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [h_step_13975, aux_sym_514.addOrderOf_nsmul, hT]
  have h_step_30331 : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, h_step_13975, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← h_step_34836]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using h_step_30331 1
  have h_step_35718 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at h_step_34836; exact hp.one_lt.ne h_step_34836
  have h_step_41005 : weierstrassAlgHomDef W σ P₀ = n • P₀ := by
    rw [h_step_13975, map_nsmul, ← hn, smul_comm]
  have h_step_23575 : ∀ m : ℤ, weierstrassAlgHomDef W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, h_step_41005, smul_smul]
  have h_step_50514 := aux_eq_lem_14040 hI aux_sym_5952 hG P₀ hP₀ h_step_35718
  have h_step_12211 : w.valuation L (auxDef_14106 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_step_36059; exact h_step_36501 h_step_36059.symm
  have h_step_25833 : w.valuation L (weierstrassDef_18 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_step_50514; exact h_step_36501 h_step_50514.symm
  have h_step_40222 : auxDef_14106 _ P₀ ≠ 0 := by simpa using h_step_12211
  have h_step_45026 : weierstrassDef_18 _ P₀ ≠ 0 := by simpa using h_step_25833
  have h_step_53387 : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (auxDef_14106 _ P) ≤ w.valuation L (auxDef_14106 _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_step_36059]; exact (aux_le_lem_4210 hI hG P hP).1
  have h_step_26459 : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (auxDef_14106 _ P - auxDef_14106 _ Q) < w.valuation L (auxDef_14106 _ P₀) →
      w.valuation L (weierstrassDef_18 _ P - weierstrassDef_18 _ Q) < w.valuation L (weierstrassDef_18 _ P₀) → P = Q := by
    intro P Q hP hQ hP0 h_step_17208 hx hy
    refine aux_eq_lem_1290 aux_sym_5952 hG P Q hP hQ hP0 h_step_17208 ?_ ?_
    · rw [← h_step_36059]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← h_step_50514]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, h_step_44479⟩ : ∃ α, α = auxDef_14106 _ (weierstrassAlgHomDef W σ P₀) / auxDef_14106 _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, h_step_45992⟩ : ∃ χ, χ = weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) / weierstrassDef_18 _ P₀ := ⟨_, rfl⟩
  have aux_sym_10280 : ∀ P, p • P = 0 →
      w.valuation L (auxDef_14106 _ (weierstrassAlgHomDef W σ P) - α * auxDef_14106 _ P) <
        w.valuation L (auxDef_14106 _ P₀) := by
    intro P hP; rw [h_step_44479]; exact aux_sym_5672 hI hG hσ P₀ h_step_36059 P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (weierstrassDef_18 _ (weierstrassAlgHomDef W σ P) - χ * weierstrassDef_18 _ P) <
        w.valuation L (weierstrassDef_18 _ P₀) := by
    intro P hP; rw [h_step_45992]; exact aux_sym_9984 hI aux_sym_5952 hG hσ P₀ hP₀ h_step_35718 P hP
  have hX1 : auxDef_14106 _ (weierstrassAlgHomDef W σ P₀) = α * auxDef_14106 _ P₀ := by rw [h_step_44479, div_mul_cancel₀ _ h_step_40222]
  have h_step_40752 : weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀) = χ * weierstrassDef_18 _ P₀ := by rw [h_step_45992, div_mul_cancel₀ _ h_step_45026]
  have hP1 : weierstrassAlgHomDef W σ P₀ = n • P₀ := h_step_41005
  have hP2 : weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀) = (n * n) • P₀ := by rw [hP1, h_step_23575]
  have h_step_9506 : weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, h_step_23575]
  have t1 : p • weierstrassAlgHomDef W σ P₀ = 0 := by rw [hP1]; exact h_step_30331 n
  have t2 : p • weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀) = 0 := by rw [hP2]; exact h_step_30331 _
  have h_step_55886 := aux_sym_10280 T hpT
  have h_step_14262 : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (weierstrassAlgHomDef W σ T).xRep = T.xRep := by
      refine eq_of_weierstrass_lem_43 (ne_zero_of_weierstrass_alg_hom_lem W σ aux_sym_4786) aux_sym_4786 ?_
      rw [eq_of_weierstrass_alg_hom_lem_3, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have h_step_35607 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * auxDef_14106 _ P) < w.valuation L (auxDef_14106 _ P₀) :=
    fun c hc P hP => aux_lem_353 hc (h_step_53387 P hP) h_step_12211
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases aux_sym_8873 hI aux_sym_5952 hG hσ P₀ hP₀ h_step_35718 h_step_36059 S hS h_step_15048 ξ hξ with
    ⟨hα, hχ, h_step_8279, hj⟩ | ⟨θ, hθ, hα, hχ, h_step_46974, hj⟩
  ·
    rw [← h_step_44479] at hα
    rw [← h_step_45992] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      aux_le_lem_6381 (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀) = -P₀ := by
      refine h_step_26459 _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (ne_zero_of_weierstrass_alg_hom_lem W σ (ne_zero_of_weierstrass_alg_hom_lem W σ h_step_35718))
        (neg_ne_zero.2 h_step_35718) ?_ ?_
      · rw [(eq_of_weierstrass_lem_75 _ P₀).1]
        have e : auxDef_14106 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) - auxDef_14106 _ P₀ =
            (auxDef_14106 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) - α * auxDef_14106 _ (weierstrassAlgHomDef W σ P₀)) +
              (α + 1) * ((α - 1) * auxDef_14106 _ P₀) := by rw [hX1]; ring
        rw [e]
        refine aux_lem_30829 (aux_sym_10280 _ t1) (aux_lem_353 hα ?_ h_step_12211)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(eq_of_weierstrass_lem_75 _ P₀).2]
        have e : weierstrassDef_18 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) - -weierstrassDef_18 _ P₀ =
            (weierstrassDef_18 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) - χ * weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀)) +
              (χ ^ 2 + 1) * weierstrassDef_18 _ P₀ := by rw [h_step_40752]; ring
        rw [e]
        exact aux_lem_30829 (E2 _ t1) (aux_lem_353 hχ le_rfl h_step_25833)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_step_10141 : l • T = weierstrassAlgHomDef W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have h_step_7035 : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((h_step_7035.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, h_step_53036⟩ := eq_of_prime_lem_29 p hp l hdl
    have h_step_37385 : l • T ≠ 0 := by rw [h_step_10141]; exact ne_zero_of_weierstrass_alg_hom_lem W σ aux_sym_4786
    have h_step_33133 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_step_14262 h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact aux_lem_7162 aux_sym_8215 (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact aux_lem_7162 aux_sym_8215 (by norm_num) (by norm_num) this
    have aux_sym_5944 : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (auxDef_14106 _ (weierstrassAlgHomDef W σ T) - α * auxDef_14106 _ T) + (α + 1) * auxDef_14106 _ T := by
        rw [← h_step_10141, aux_eq_lem_2695 _ _ h_step_37385, aux_eq_lem_2695 _ _ aux_sym_4786]; ring
      rw [e, ← h_step_36059]
      exact pow_lt_pow_left₀ (aux_lem_30829 h_step_55886 (h_step_35607 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, aux_eq_zero_lem_377 hξ, hab, hdl⟩, h_step_53036⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he aux_sym_6589 _
    exact number_field_alg_hom_ne_zero_of_weierstrass_lem (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, h_step_8279⟩) h12 aux_sym_4786 h_step_33133 h_step_37385 aux_sym_5944 L' w' e t₀ C ε T' he aux_sym_6589
  ·
    rw [← h_step_44479] at hα
    rw [← h_step_45992] at hχ
    have h_step_17435 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_step_22674 : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, h_step_17435, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := aux_le_lem_6381 hα h_step_22674.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have h_step_20672 : w.valuation L χ ≤ 1 := aux_le_lem_6381 hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        auxDef_14106 _ (s • P) = auxDef_14106 _ P ∧ weierstrassDef_18 _ (s • P) = s * weierstrassDef_18 _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (eq_of_weierstrass_lem_75 _ P).1], ?_⟩
        rw [neg_smul, one_smul, (eq_of_weierstrass_lem_75 _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination h_step_17435
      rw [e]
      refine aux_lem_16449 ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, h_step_22674, mul_one]; exact hα1
      · rw [map_pow, h_step_22674, one_pow]
    have h_step_25657 : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine aux_lem_16449 ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le h_step_20672
      · rw [map_mul]; exact mul_le_one' hvs h_step_20672
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) = s • P₀ := by
      refine h_step_26459 _ _ (by rw [h_step_9506]; exact h_step_30331 _) (by rw [smul_comm, hP₀, smul_zero])
        (ne_zero_of_weierstrass_alg_hom_lem W σ (ne_zero_of_weierstrass_alg_hom_lem W σ (ne_zero_of_weierstrass_alg_hom_lem W σ h_step_35718))) ?_ ?_ ?_
      · intro h0
        have := congrArg (auxDef_14106 _) h0
        rw [(hsP P₀).1] at this
        exact h_step_40222 this
      · rw [(hsP P₀).1]
        have e : auxDef_14106 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀))) - auxDef_14106 _ P₀ =
            (auxDef_14106 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀))) -
              α * auxDef_14106 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀))) +
              α * (auxDef_14106 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) - α * auxDef_14106 _ (weierstrassAlgHomDef W σ P₀)) +
              (α ^ 3 - 1) * auxDef_14106 _ P₀ := by rw [hX1]; ring
        rw [e]
        exact aux_lem_30829 (aux_lem_30829 (aux_sym_10280 _ t2) (aux_lem_16449 hα1 (aux_sym_10280 _ t1))) (aux_lem_353 hα3 le_rfl h_step_12211)
      · rw [(hsP P₀).2]
        have e : weierstrassDef_18 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀))) - s * weierstrassDef_18 _ P₀ =
            (weierstrassDef_18 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀))) -
              χ * weierstrassDef_18 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀))) +
              χ * (weierstrassDef_18 _ (weierstrassAlgHomDef W σ (weierstrassAlgHomDef W σ P₀)) - χ * weierstrassDef_18 _ (weierstrassAlgHomDef W σ P₀)) +
              (χ ^ 3 - s) * weierstrassDef_18 _ P₀ := by rw [h_step_40752]; ring
        rw [e]
        exact aux_lem_30829 (aux_lem_30829 (E2 _ t2) (aux_lem_16449 h_step_20672 (E2 _ t1))) (aux_lem_353 h_step_25657 le_rfl h_step_25833)
    have h_step_46161 : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← h_step_9506, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [h_step_34836]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (auxDef_14106 _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ h_step_40222 (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine aux_lem_16449 ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ h_step_22674.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have h_step_30468 : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at h_step_46161
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h_step_46161 with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_step_10141 : l • T = s • weierstrassAlgHomDef W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have h_step_7035 : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((h_step_7035.pow 2).add h_step_7035).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact h_step_30468
    obtain ⟨a, b, hab, h_step_53036⟩ := eq_of_prime_lem_61 p hp aux_sym_8215 l hdl
    have h_step_37385 : l • T ≠ 0 := by
      rw [h_step_10141]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact ne_zero_of_weierstrass_alg_hom_lem W σ aux_sym_4786 h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact ne_zero_of_weierstrass_alg_hom_lem W σ aux_sym_4786 h0
    have h_step_33133 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_step_14262 h1 with h | h
      · have := dvd_sub h_step_30468 (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact aux_lem_7162 aux_sym_8215 (by norm_num) (by norm_num) this
        · exact aux_lem_7162 aux_sym_8215 (by norm_num) (by norm_num) this
      · have := dvd_sub h_step_30468 (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact aux_lem_7162 aux_sym_8215 (by norm_num) (by norm_num) this
        · exact aux_lem_7162 aux_sym_8215 (by norm_num) (by norm_num) this
    have aux_sym_5944 : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (auxDef_14106 _ (weierstrassAlgHomDef W σ T) - α * auxDef_14106 _ T) + (α - θ) * auxDef_14106 _ T := by
        rw [← (hsP (weierstrassAlgHomDef W σ T)).1, ← h_step_10141, aux_eq_lem_2695 _ _ h_step_37385, aux_eq_lem_2695 _ _ aux_sym_4786]; ring
      rw [e, ← h_step_36059]
      exact pow_lt_pow_left₀ (aux_lem_30829 h_step_55886 (h_step_35607 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, h_step_53036⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he aux_sym_6589 _
    exact number_field_alg_hom_ne_zero_of_weierstrass_lem (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, h_step_46974⟩) h12 aux_sym_4786 h_step_33133 h_step_37385 aux_sym_5944 L' w' e t₀ C ε T' he aux_sym_6589

theorem aux_lem_26938 : weierstrassNumberFieldAlgHomDef :=
  aux_lem_15714 aux_lem_26604 aux_lem_2091

end Final

end AuxNs3019
