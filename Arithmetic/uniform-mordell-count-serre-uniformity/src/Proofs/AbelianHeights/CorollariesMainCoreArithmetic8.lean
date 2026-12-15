module
public import Proofs.AbelianHeights.CorollariesCasesLt234
public import Proofs.AbelianHeights.CorollariesAbelianHeightsDvd
public import Proofs.AbelianHeights.CorollariesEqPrimeSpectrumPart3
public import Proofs.AbelianHeights.CorollariesAlgebraAbs580
public import Proofs.AbelianHeights.CorollariesSlopeAbelianHeights32

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open AbelianHeightsNs412

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma core_arithmetic_prop_of_val_lem_8 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma core_arithmetic_prop_lem_1956 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma core_arithmetic_prop_of_log_abs_lem {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma matrix_linear_le_lem_1486 {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma abelian_heights_eq_lem_1336 {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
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

private lemma abelian_heights_eq_lem_540 {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (abelianHeightsDef_76 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (abelianHeightsDef_76 W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma abelian_heights_eq_zero_lem_44 {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have core_arithmetic_eq_lem_23628 : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) core_arithmetic_eq_lem_23628
  · linear_combination h

private lemma abelian_heights_not_lem_2 {p : ℕ} (prop_fld_1748 : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem abelian_heights_eq_lem_1542 : IsAbelianHeightsEqPred596 := by
  intro hI matrix_eq_zero_lem_168 F L _ _ _ _ W p T w ξ hΔ hp prop_fld_1748 hT hξ h_step_hyp_44144
  obtain ⟨core_arithmetic_eq_lem_23628, hc', σ, hσ, h_step_hyp_59844, S, hS, h_sum_hyp_82⟩ := h_step_hyp_44144
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have h_le_hyp_10234 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_witt_ne_zero_hyp
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ h_le_hyp_10234).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : WittSubspaceNs820 w (W.baseChange L) p := ⟨h_witt_ne_zero_hyp, hp, prop_fld_1748, core_arithmetic_eq_lem_23628, hc⟩
  obtain ⟨v2, v3, -⟩ := val_eq_lem_218 w p core_arithmetic_eq_lem_23628
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have h_mem_hyp_2606 : abelianHeightsDef_76 W σ T ∈ AddSubgroup.zmultiples T := h_step_hyp_59844
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h_mem_hyp_2606
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have val_fld_2864 : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, h_step_hyp_40824⟩ := val_eq_of_prime_spectrum_lem_42 hI matrix_eq_zero_lem_168 hG T hT
  set P₀ := k • T with h_step_hyp_15838
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h_step_hyp_39424 : addOrderOf P₀ = p := by
    have norm_le_lem_26 : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [h_step_hyp_15838, norm_le_lem_26.addOrderOf_nsmul, hT]
  have h_exists_hyp_262 : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, h_step_hyp_15838, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← h_step_hyp_39424]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using h_exists_hyp_262 1
  have h_ne_zero_hyp_1286 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at h_step_hyp_39424; exact hp.one_lt.ne h_step_hyp_39424
  have h_step_hyp_46424 : abelianHeightsDef_76 W σ P₀ = n • P₀ := by
    rw [h_step_hyp_15838, map_nsmul, ← hn, smul_comm]
  have h_step_hyp_26644 : ∀ m : ℤ, abelianHeightsDef_76 W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, h_step_hyp_46424, smul_smul]
  have h_mem_hyp_3916 := val_eq_lem_386 hI matrix_eq_zero_lem_168 hG P₀ hP₀ h_ne_zero_hyp_1286
  have h_ne_zero_hyp_416 : w.valuation L (absDef_580 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_step_hyp_40824; exact h_le_hyp_10234 h_step_hyp_40824.symm
  have h_lt_hyp_1032 : w.valuation L (absDef_188 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_mem_hyp_3916; exact h_le_hyp_10234 h_mem_hyp_3916.symm
  have h_step_hyp_45566 : absDef_580 _ P₀ ≠ 0 := by simpa using h_ne_zero_hyp_416
  have h_ne_zero_hyp_1648 : absDef_188 _ P₀ ≠ 0 := by simpa using h_lt_hyp_1032
  have h_log_le_hyp_1170 : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (absDef_580 _ P) ≤ w.valuation L (absDef_580 _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_step_hyp_40824]; exact (val_le_lem_106 hI hG P hP).1
  have h_step_hyp_29970 : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (absDef_580 _ P - absDef_580 _ Q) < w.valuation L (absDef_580 _ P₀) →
      w.valuation L (absDef_188 _ P - absDef_188 _ Q) < w.valuation L (absDef_188 _ P₀) → P = Q := by
    intro P Q hP hQ hP0 h_ne_zero_hyp_604 hx hy
    refine abelian_heights_eq_of_val_lem matrix_eq_zero_lem_168 hG P Q hP hQ hP0 h_ne_zero_hyp_604 ?_ ?_
    · rw [← h_step_hyp_40824]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← h_mem_hyp_3916]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, h_eq_hyp_7740⟩ : ∃ α, α = absDef_580 _ (abelianHeightsDef_76 W σ P₀) / absDef_580 _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, h_step_hyp_51932⟩ : ∃ χ, χ = absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀ := ⟨_, rfl⟩
  have CoreArithmeticNs3744 : ∀ P, p • P = 0 →
      w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ P) - α * absDef_580 _ P) <
        w.valuation L (absDef_580 _ P₀) := by
    intro P hP; rw [h_eq_hyp_7740]; exact val_lt_lem_154 hI hG hσ P₀ h_step_hyp_40824 P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ P) - χ * absDef_188 _ P) <
        w.valuation L (absDef_188 _ P₀) := by
    intro P hP; rw [h_step_hyp_51932]; exact val_lt_lem_274 hI matrix_eq_zero_lem_168 hG hσ P₀ hP₀ h_ne_zero_hyp_1286 P hP
  have hX1 : absDef_580 _ (abelianHeightsDef_76 W σ P₀) = α * absDef_580 _ P₀ := by rw [h_eq_hyp_7740, div_mul_cancel₀ _ h_step_hyp_45566]
  have h_le_hyp_11368 : absDef_188 _ (abelianHeightsDef_76 W σ P₀) = χ * absDef_188 _ P₀ := by rw [h_step_hyp_51932, div_mul_cancel₀ _ h_ne_zero_hyp_1648]
  have hP1 : abelianHeightsDef_76 W σ P₀ = n • P₀ := h_step_hyp_46424
  have hP2 : abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀) = (n * n) • P₀ := by rw [hP1, h_step_hyp_26644]
  have h_eq_hyp_1636 : abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, h_step_hyp_26644]
  have t1 : p • abelianHeightsDef_76 W σ P₀ = 0 := by rw [hP1]; exact h_exists_hyp_262 n
  have t2 : p • abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀) = 0 := by rw [hP2]; exact h_exists_hyp_262 _
  have h_eq_hyp_9774 := CoreArithmeticNs3744 T hpT
  have h_step_hyp_16180 : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (abelianHeightsDef_76 W σ T).xRep = T.xRep := by
      refine abelian_heights_eq_lem_1336 (abelian_heights_ne_zero_lem_172 W σ val_fld_2864) val_fld_2864 ?_
      rw [abelian_heights_eq_lem_540, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have h_step_hyp_40342 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * absDef_580 _ P) < w.valuation L (absDef_580 _ P₀) :=
    fun c hc P hP => core_arithmetic_prop_of_log_abs_lem hc (h_log_le_hyp_1170 P hP) h_ne_zero_hyp_416
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases val_prop_lem_18 hI matrix_eq_zero_lem_168 hG hσ P₀ hP₀ h_ne_zero_hyp_1286 h_step_hyp_40824 S hS h_sum_hyp_82 ξ hξ with
    ⟨hα, hχ, h_eq_hyp_1426, hj⟩ | ⟨θ, hθ, hα, hχ, h_step_hyp_53056, hj⟩
  ·
    rw [← h_eq_hyp_7740] at hα
    rw [← h_step_hyp_51932] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      matrix_linear_le_lem_1486 (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀) = -P₀ := by
      refine h_step_hyp_29970 _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (abelian_heights_ne_zero_lem_172 W σ (abelian_heights_ne_zero_lem_172 W σ h_ne_zero_hyp_1286))
        (neg_ne_zero.2 h_ne_zero_hyp_1286) ?_ ?_
      · rw [(abelian_heights_eq_lem_2244 _ P₀).1]
        have e : absDef_580 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) - absDef_580 _ P₀ =
            (absDef_580 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) - α * absDef_580 _ (abelianHeightsDef_76 W σ P₀)) +
              (α + 1) * ((α - 1) * absDef_580 _ P₀) := by rw [hX1]; ring
        rw [e]
        refine core_arithmetic_prop_of_val_lem_8 (CoreArithmeticNs3744 _ t1) (core_arithmetic_prop_of_log_abs_lem hα ?_ h_ne_zero_hyp_416)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(abelian_heights_eq_lem_2244 _ P₀).2]
        have e : absDef_188 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) - -absDef_188 _ P₀ =
            (absDef_188 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) - χ * absDef_188 _ (abelianHeightsDef_76 W σ P₀)) +
              (χ ^ 2 + 1) * absDef_188 _ P₀ := by rw [h_le_hyp_11368]; ring
        rw [e]
        exact core_arithmetic_prop_of_val_lem_8 (E2 _ t1) (core_arithmetic_prop_of_log_abs_lem hχ le_rfl h_lt_hyp_1032)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_norm_hyp_30 : l • T = abelianHeightsDef_76 W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have h_lt_hyp_274 : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((h_lt_hyp_274.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, h_step_hyp_59926⟩ := abelian_heights_dvd_of_prime_lem_8 p hp l hdl
    have h_ne_zero_hyp_1346 : l • T ≠ 0 := by rw [h_norm_hyp_30]; exact abelian_heights_ne_zero_lem_172 W σ val_fld_2864
    have h_ne_hyp_276 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_step_hyp_16180 h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact abelian_heights_not_lem_2 prop_fld_1748 (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact abelian_heights_not_lem_2 prop_fld_1748 (by norm_num) (by norm_num) this
    have IsConvexMeasureExistsPred82 : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (absDef_580 _ (abelianHeightsDef_76 W σ T) - α * absDef_580 _ T) + (α + 1) * absDef_580 _ T := by
        rw [← h_norm_hyp_30, abelian_heights_eq_lem_484 _ _ h_ne_zero_hyp_1346, abelian_heights_eq_lem_484 _ _ val_fld_2864]; ring
      rw [e, ← h_step_hyp_40824]
      exact pow_lt_pow_left₀ (core_arithmetic_prop_of_val_lem_8 h_eq_hyp_9774 (h_step_hyp_40342 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, abelian_heights_eq_zero_lem_44 hξ, hab, hdl⟩, h_step_hyp_59926⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he core_arithmetic_eq_lem_15176 _
    exact abelian_heights_prop_of_prime_spectrum_val_lem_2 (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, h_eq_hyp_1426⟩) h12 val_fld_2864 h_ne_hyp_276 h_ne_zero_hyp_1346 IsConvexMeasureExistsPred82 L' w' e t₀ C ε T' he core_arithmetic_eq_lem_15176
  ·
    rw [← h_eq_hyp_7740] at hα
    rw [← h_step_hyp_51932] at hχ
    have h_step_hyp_19684 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_step_hyp_25660 : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, h_step_hyp_19684, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := matrix_linear_le_lem_1486 hα h_step_hyp_25660.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have h_step_hyp_23344 : w.valuation L χ ≤ 1 := matrix_linear_le_lem_1486 hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        absDef_580 _ (s • P) = absDef_580 _ P ∧ absDef_188 _ (s • P) = s * absDef_188 _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (abelian_heights_eq_lem_2244 _ P).1], ?_⟩
        rw [neg_smul, one_smul, (abelian_heights_eq_lem_2244 _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination h_step_hyp_19684
      rw [e]
      refine core_arithmetic_prop_lem_1956 ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, h_step_hyp_25660, mul_one]; exact hα1
      · rw [map_pow, h_step_hyp_25660, one_pow]
    have h_val_hyp_158 : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine core_arithmetic_prop_lem_1956 ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le h_step_hyp_23344
      · rw [map_mul]; exact mul_le_one' hvs h_step_hyp_23344
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) = s • P₀ := by
      refine h_step_hyp_29970 _ _ (by rw [h_eq_hyp_1636]; exact h_exists_hyp_262 _) (by rw [smul_comm, hP₀, smul_zero])
        (abelian_heights_ne_zero_lem_172 W σ (abelian_heights_ne_zero_lem_172 W σ (abelian_heights_ne_zero_lem_172 W σ h_ne_zero_hyp_1286))) ?_ ?_ ?_
      · intro h0
        have := congrArg (absDef_580 _) h0
        rw [(hsP P₀).1] at this
        exact h_step_hyp_45566 this
      · rw [(hsP P₀).1]
        have e : absDef_580 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀))) - absDef_580 _ P₀ =
            (absDef_580 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀))) -
              α * absDef_580 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀))) +
              α * (absDef_580 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) - α * absDef_580 _ (abelianHeightsDef_76 W σ P₀)) +
              (α ^ 3 - 1) * absDef_580 _ P₀ := by rw [hX1]; ring
        rw [e]
        exact core_arithmetic_prop_of_val_lem_8 (core_arithmetic_prop_of_val_lem_8 (CoreArithmeticNs3744 _ t2) (core_arithmetic_prop_lem_1956 hα1 (CoreArithmeticNs3744 _ t1))) (core_arithmetic_prop_of_log_abs_lem hα3 le_rfl h_ne_zero_hyp_416)
      · rw [(hsP P₀).2]
        have e : absDef_188 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀))) - s * absDef_188 _ P₀ =
            (absDef_188 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀))) -
              χ * absDef_188 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀))) +
              χ * (absDef_188 _ (abelianHeightsDef_76 W σ (abelianHeightsDef_76 W σ P₀)) - χ * absDef_188 _ (abelianHeightsDef_76 W σ P₀)) +
              (χ ^ 3 - s) * absDef_188 _ P₀ := by rw [h_le_hyp_11368]; ring
        rw [e]
        exact core_arithmetic_prop_of_val_lem_8 (core_arithmetic_prop_of_val_lem_8 (E2 _ t2) (core_arithmetic_prop_lem_1956 h_step_hyp_23344 (E2 _ t1))) (core_arithmetic_prop_of_log_abs_lem h_val_hyp_158 le_rfl h_lt_hyp_1032)
    have h_dvd_hyp_222 : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← h_eq_hyp_1636, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [h_step_hyp_39424]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (absDef_580 _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ h_step_hyp_45566 (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine core_arithmetic_prop_lem_1956 ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ h_step_hyp_25660.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have h_step_hyp_34564 : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at h_dvd_hyp_222
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h_dvd_hyp_222 with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_norm_hyp_30 : l • T = s • abelianHeightsDef_76 W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have h_lt_hyp_274 : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((h_lt_hyp_274.pow 2).add h_lt_hyp_274).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact h_step_hyp_34564
    obtain ⟨a, b, hab, h_step_hyp_59926⟩ := abelian_heights_dvd_of_prime_lem_22 p hp prop_fld_1748 l hdl
    have h_ne_zero_hyp_1346 : l • T ≠ 0 := by
      rw [h_norm_hyp_30]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact abelian_heights_ne_zero_lem_172 W σ val_fld_2864 h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact abelian_heights_ne_zero_lem_172 W σ val_fld_2864 h0
    have h_ne_hyp_276 : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_step_hyp_16180 h1 with h | h
      · have := dvd_sub h_step_hyp_34564 (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact abelian_heights_not_lem_2 prop_fld_1748 (by norm_num) (by norm_num) this
        · exact abelian_heights_not_lem_2 prop_fld_1748 (by norm_num) (by norm_num) this
      · have := dvd_sub h_step_hyp_34564 (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact abelian_heights_not_lem_2 prop_fld_1748 (by norm_num) (by norm_num) this
        · exact abelian_heights_not_lem_2 prop_fld_1748 (by norm_num) (by norm_num) this
    have IsConvexMeasureExistsPred82 : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (absDef_580 _ (abelianHeightsDef_76 W σ T) - α * absDef_580 _ T) + (α - θ) * absDef_580 _ T := by
        rw [← (hsP (abelianHeightsDef_76 W σ T)).1, ← h_norm_hyp_30, abelian_heights_eq_lem_484 _ _ h_ne_zero_hyp_1346, abelian_heights_eq_lem_484 _ _ val_fld_2864]; ring
      rw [e, ← h_step_hyp_40824]
      exact pow_lt_pow_left₀ (core_arithmetic_prop_of_val_lem_8 h_eq_hyp_9774 (h_step_hyp_40342 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, h_step_hyp_59926⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he core_arithmetic_eq_lem_15176 _
    exact abelian_heights_prop_of_prime_spectrum_val_lem_2 (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, h_step_hyp_53056⟩) h12 val_fld_2864 h_ne_hyp_276 h_ne_zero_hyp_1346 IsConvexMeasureExistsPred82 L' w' e t₀ C ε T' he core_arithmetic_eq_lem_15176

theorem abelian_heights_eq_lem_2574 : PrimeSpectrumPrimeValStruct :=
  abelian_heights_eq_lem_1542 abelian_heights_eq_lem_2556 abelian_heights_eq_lem_174

end Final

end Corollaries
