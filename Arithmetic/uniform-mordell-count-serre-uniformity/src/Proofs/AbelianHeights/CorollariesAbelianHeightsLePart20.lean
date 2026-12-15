module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrum64

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma abelian_heights_le_lem_586 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le ih (by simp))

private lemma abelian_heights_eq_lem_2074 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((core_arithmetic_eq_lem_15176 a b).trans (max_le le_rfl h.le)) ?_
  have h1 := core_arithmetic_eq_lem_15176 (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma abelian_heights_eq_lem_658 {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (primeSpectrumDef_64 j).baseChange K = primeSpectrumDef_64 (algebraMap F K j) := by
  ext <;> simp [primeSpectrumDef_64, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma abelian_heights_eq_lem_1526 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    IsAbelianHeightsNeZeroPred68 v (primeSpectrumDef_64 t) ∧ v (primeSpectrumDef_64 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine abelian_heights_eq_lem_2074 core_arithmetic_eq_lem_15176 ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast abelian_heights_le_lem_586 core_arithmetic_eq_lem_15176 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have core_arithmetic_exists_lem_828 : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [abelian_heights_eq_lem_2074 core_arithmetic_eq_lem_15176, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast abelian_heights_le_lem_586 core_arithmetic_eq_lem_15176 1296) ht
  have h_eq_hyp_9462 : (primeSpectrumDef_64 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [primeSpectrumDef_64, WeierstrassCurve.b₈]
    field_simp
    ring
  have h_step_hyp_30896 : v (primeSpectrumDef_64 t).b₈ = (v t)⁻¹ := by
    rw [h_eq_hyp_9462, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have h_step_hyp_35342 : v (72 : K) ≤ 1 := by exact_mod_cast abelian_heights_le_lem_586 core_arithmetic_eq_lem_15176 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast abelian_heights_le_lem_586 core_arithmetic_eq_lem_15176 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h_step_hyp_30896⟩
  · simp [primeSpectrumDef_64, WeierstrassCurve.b₂]
  · have : (primeSpectrumDef_64 t).b₄ = -72 / (t - 1728) := by
      simp only [primeSpectrumDef_64, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_step_hyp_30896, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h_step_hyp_35342
  · have : (primeSpectrumDef_64 t).b₆ = -4 / (t - 1728) := by
      simp only [primeSpectrumDef_64, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_step_hyp_30896, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [h_step_hyp_30896]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at h_step_hyp_30896
    exact (inv_pos.mpr hvt).ne h_step_hyp_30896

private lemma abelian_heights_eq_lem_1240 {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : SchemesCurvesStruct92 W) :
    abelianHeightsDef_714 v (W.baseChange (AlgebraicClosure F)) (schemesCurvesDef_452 W σ Q) =
      abelianHeightsDef_714 v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [abelianHeightsDef_714, schemesCurvesDef_452, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma abelian_heights_eq_lem_1920 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    abelianHeightsDef_714 v W (s • P) = abelianHeightsDef_714 v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [abelianHeightsDef_714]

private lemma zmod_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have schemes_curves_exists_lem_146 : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (core_arithmetic_eq_lem_7230 (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (core_arithmetic_eq_lem_7230 (Pi.single 1 1))
    have matrix_linear_eq_lem_8896 := congrFun h₀ 0
    have h_eq_hyp_6922 := congrFun h₀ 1
    have h_eq_hyp_3380 := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at matrix_linear_eq_lem_8896 h_eq_hyp_6922 h_eq_hyp_3380
    rw [Pi.single_eq_of_ne (by decide)] at h_eq_hyp_6922
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at matrix_linear_eq_lem_8896
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h_eq_hyp_6922.symm).resolve_left hc₀
    rw [hu1, mul_zero] at h_eq_hyp_3380
    exact one_ne_zero h_eq_hyp_3380
  have h_det_hyp_70 : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have h_step_hyp_45194 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c h_det_hyp_70
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (h_step_hyp_45194 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply schemes_curves_exists_lem_146
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply schemes_curves_exists_lem_146
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (h_step_hyp_45194 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply schemes_curves_exists_lem_146
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply schemes_curves_exists_lem_146
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma prime_zmod_eq_zero_lem_2 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma abelian_heights_eq_of_prime_zmod_lem_14 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he₀ : IsInjZmodEqZeroPred W p e₀)
    (he : IsInjZmodEqZeroPred W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W, IsInjZmodEqZeroPred W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' matrix_linear_eq_zero_lem_1192 T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (matrix_linear_eq_zero_lem_1192.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, prime_zmod_eq_zero_lem_2, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := matrix_linear_eq_zero_lem_1192.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma prod_mem_of_prime_zmod_lem {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he₀ : IsInjZmodEqZeroPred W p e₀)
    (he : IsInjZmodEqZeroPred W p e) (f : SchemesCurvesStruct92 W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    abelian_heights_eq_of_prime_zmod_lem_14 he₀ he]

private lemma ideal_norm_ideal_ne_of_fin_place_lem {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem abelian_heights_eq_lem_448 : IsAbelianHeightsEqPred962 := by
  intro h_step_hyp_27528 h_step_hyp_29716 h_step_hyp_40140 h_step_hyp_36462 h_step_hyp_21476 h_step_hyp_44922 F _ _ W p _ w e hΔ prop_fld_1748 hwp he h_step_hyp_59630
  obtain ⟨v, D, h_ideal_eq_hyp_44⟩ := h_step_hyp_27528 F w
  obtain ⟨hna, -, h_step_hyp_31844, h_step_hyp_14774, -⟩ := id h_ideal_eq_hyp_44
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_lt_hyp_824 : 0 < valPrimeSpectrumDef_6 w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [valPrimeSpectrumDef_6]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast prop_fld_1748
    nlinarith
  have h_eq_hyp_1454 : valPrimeSpectrumDef_6 w (jInv W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : jInv W ≠ 0 := by
    intro h
    rw [h] at h_eq_hyp_1454
    simp [valPrimeSpectrumDef_6] at h_eq_hyp_1454
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_step_hyp_38540
  have hq : 1 < q := ideal_norm_ideal_ne_of_fin_place_lem w
  have h_eq_zero_hyp_56 : v (algebraMap F _ (jInv W)) = q ^ (-valPrimeSpectrumDef_6 w (jInv W)) := h_step_hyp_31844 _ hj0
  have h_lt_hyp_536 : 1 < v (algebraMap F _ (jInv W)) := by
    rw [h_eq_zero_hyp_56]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-valPrimeSpectrumDef_6 w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact h_step_hyp_31844 _ hp0
  have h_step_hyp_48760 : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have h_eq_hyp_5364 : jInv W ≠ 1728 := by
    intro h
    have h1 := abelian_heights_le_lem_586 hna 1728
    rw [h, map_ofNat] at h_lt_hyp_536
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, h_step_hyp_30808, h_step_hyp_49820⟩ := h_step_hyp_40140 F W hΔ hj0 h_eq_hyp_5364
  have coreArithmeticDef_2740 : IsAbelianHeightsNeZeroPred68 v ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) ∧
      v ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (jInv W)))⁻¹ := by
    rw [abelian_heights_eq_lem_658]
    exact abelian_heights_eq_lem_1526 hna h_lt_hyp_536
  set e' : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 (primeSpectrumDef_64 (jInv W)) :=
    φ.toAddMonoidHom.comp e with h_step_hyp_9072
  have matrix_linear_eq_zero_lem_1192 : Function.Injective e' := φ.injective.comp he.1
  have h_step_hyp_50962 : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (prime_zmod_eq_zero_lem_2 a) ha
  have h_eq_hyp_4880 : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        abelianHeightsDef_714 v ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (jInv W)) ^ (p - 1) ≤
        v (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have h_step_hyp_30152 : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' matrix_linear_eq_zero_lem_1192 a]
      exact addOrderOf_eq_prime (prime_zmod_eq_zero_lem_2 a) ha
    have h := h_step_hyp_21476 (AlgebraicClosure F) v
      ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      coreArithmeticDef_2740.1 hp prop_fld_1748 h_step_hyp_48760 h_step_hyp_30152 (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [h_step_hyp_49820 p (e a) (h_step_hyp_50962 a ha)]
    rw [coreArithmeticDef_2740.2, inv_pow] at h
    have h_lt_hyp_1972 : 0 < v (algebraMap F _ (jInv W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ h_lt_hyp_1972, one_mul] at h
    exact h
  rcases h_step_hyp_36462 (AlgebraicClosure F) v ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) p e'
    hna coreArithmeticDef_2740.1
    (by omega) matrix_linear_eq_zero_lem_1192 with core_arithmetic_eq_lem_7230 | ⟨u, hu, h_step_hyp_45128, h_step_hyp_50286⟩
  · exfalso
    obtain ⟨e₀, he₀, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_44922 F W p hΔ (by omega)
    rw [prod_mem_of_prime_zmod_lem he₀ he] at mvpoly_poly_tot_deg_le_lem_206
    have core_arithmetic_eq_lem_15176 := congrArg v mvpoly_poly_tot_deg_le_lem_206
    rw [map_one, map_mul, map_pow, map_prod] at core_arithmetic_eq_lem_15176
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (jInv W)) ^ (p - 1) ≤
          v (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => h_eq_hyp_4880 a (Finset.ne_of_mem_erase ha) (fun c => core_arithmetic_eq_lem_7230 _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have h_sum_hyp_116 := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [core_arithmetic_eq_lem_15176, hvp, h_eq_zero_hyp_56, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at h_sum_hyp_116
    have matrix_linear_eq_lem_5150 : 0 < -valPrimeSpectrumDef_6 w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -valPrimeSpectrumDef_6 w (jInv W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast prop_fld_1748
        omega
      nlinarith
    exact absurd h_sum_hyp_116 (not_le.mpr (one_lt_zpow₀ hq matrix_linear_eq_lem_5150))
  · refine ⟨v, D, u, h_ideal_eq_hyp_44, hu, h_eq_hyp_4880 u hu h_step_hyp_45128, ?_,
      fun ζ hζ => h_step_hyp_29716 F w p v D ζ hp h_ideal_eq_hyp_44 hwp hζ⟩
    intro σ hσ
    have h_step_hyp_22064 := h_step_hyp_14774 σ hσ
    obtain ⟨s, hs, h_surj_hyp_32⟩ := h_step_hyp_30808 σ
    have h_step_hyp_50694 : ∀ a, ∃ b, e b = schemesCurvesDef_452 W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (schemesCurvesDef_452 W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, prime_zmod_eq_zero_lem_2, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using h_step_hyp_50694
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        abelianHeightsDef_714 v ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        abelianHeightsDef_714 v ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change abelianHeightsDef_714 _ _ (φ (e (g a))) = abelianHeightsDef_714 _ _ (φ (e a))
      rw [hg, h_surj_hyp_32, abelian_heights_eq_lem_1920 _ _ hs, abelian_heights_eq_lem_1240 (primeSpectrumDef_64 (jInv W)) v σ h_step_hyp_22064]
    obtain ⟨s', hs', hG⟩ := zmod_eq_of_prime_lem_4 (by omega) G u (fun a => h_step_hyp_50286 (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end Corollaries
