module
public import Proofs.Weierstrass.MeasureIntegrableIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace AuxNs3019

open IsDedekindDomain NumberField Real Module Height aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma exp_eq_lem_13 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-aux_sym_7900 v x) := by
  rw [aux_sym_7900, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma aux_eq_lem_4329 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_16337 (x : F) (k : ℕ) : aux_sym_7900 v (x ^ k) = k * aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma aux_eq_lem_12585 (x : F) : aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_inv₀, WithZero.log_inv]

private lemma aux_eq_zero_lem_1512 {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : aux_sym_7900 v x = 0 := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma aux_le_lem_7033 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (aux_sym_7900 v a) (aux_sym_7900 v b) ≤ aux_sym_7900 v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [exp_eq_lem_13 v hab, exp_eq_lem_13 v ha, exp_eq_lem_13 v hb] at h
  rcases le_total (-aux_sym_7900 v a) (-aux_sym_7900 v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma eq_of_weierstrass_lem_4 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0) :
    aux_sym_7900 v (aux_sym_4971 W / 1728) = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have e : aux_sym_4971 W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [aux_sym_4971]
    ring
  rw [e, aux_eq_lem_4329 v (pow_ne_zero 3 h_step_8279) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h1728)),
    aux_eq_lem_4329 v (inv_ne_zero hΔ) (inv_ne_zero h1728), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
  push_cast
  ring

private lemma le_of_weierstrass_lem_14 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0)
    (h_step_46974 : W.c₆ ≠ 0) :
    (aux_sym_708 v W : ℤ) + aux_sym_7900 v (1728 : F) ≤
      max 0 (-aux_sym_7900 v (aux_sym_4971 W / 1728)) + aux_sym_3538 v W := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have aux_sym_10106 : min (aux_sym_7900 v (W.c₄ ^ 3)) (aux_sym_7900 v (1728 * W.Δ)) ≤ aux_sym_7900 v (W.c₆ ^ 2) := by
    rw [hrel]
    exact aux_le_lem_7033 v (pow_ne_zero 3 h_step_8279) (mul_ne_zero h1728 hΔ)
      (hrel ▸ pow_ne_zero 2 h_step_46974)
  rw [aux_eq_lem_16337, aux_eq_lem_16337, aux_eq_lem_4329 v h1728 hΔ] at aux_sym_10106
  rw [eq_of_weierstrass_lem_4 v hΔ h_step_8279]
  simp only [aux_sym_3538, aux_sym_750, aux_sym_10348, weierstrassDef_69]
  push_cast at aux_sym_10106 ⊢
  omega

end Local

section Finite

private lemma ideal_log_lt_lem_2 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma exp_eq_of_nnreal_lem {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma aux_eq_lem_14185 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', exp_eq_lem_13 v hy, exp_eq_of_nnreal_lem]
  push_cast
  rfl

private lemma place_log_eq_lem_4 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(aux_sym_7900 v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [aux_eq_lem_14185 v hy, Real.log_zpow]
  push_cast
  ring

private lemma place_ideal_lem_7 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-aux_sym_7900 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, place_log_eq_lem_4 v hy]
  have hL := ideal_log_lt_lem_2 v
  rcases le_total 0 (-aux_sym_7900 v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(aux_sym_7900 v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(aux_sym_7900 v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma place_lem_11 (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v aux_sym_6589 ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at aux_sym_6589 ⊢
  intro h1
  exact aux_sym_6589 (by rw [h1, Real.posLog_one])

private lemma aux_ne_lem_232 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((place_lem_11 y).union (place_lem_11 y⁻¹)).subset fun v aux_sym_6589 ↦ ?_
  have hv' : aux_sym_7900 v y ≠ 0 := by
    intro h
    apply aux_sym_6589
    rw [exp_eq_lem_13 v hy, h, neg_zero, WithZero.exp_zero]
  have hL := ideal_log_lt_lem_2 v
  simp only [Set.mem_union, Function.mem_support]
  rw [place_ideal_lem_7 v hy, place_ideal_lem_7 v (inv_ne_zero hy), aux_eq_lem_12585]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-aux_sym_7900 v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -aux_sym_7900 v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma aux_lem_22722 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAtInternal v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [DivAtInternal, hy]
  refine (aux_ne_lem_232 hy).subset fun v aux_sym_6589 h ↦ aux_sym_6589 ?_
  simp [DivAtInternal, h]

private lemma eq_zero_of_weierstrass_lem_12 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : AuxNs5239 v W) (hΔ : v.valuation F W.Δ = 1) : aux_sym_708 v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [DivAtInternal, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def auxDef_10676 (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ AuxNs5239 v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma aux_lem_13993 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0)
    (h_step_46974 : W.c₆ ≠ 0) : (auxDef_10676 W).Finite := by
  refine ((((?_ : Set.Finite _).union (aux_ne_lem_232 hΔ)).union
    (aux_ne_lem_232 h_step_8279)).union (aux_ne_lem_232 h_step_46974)).union
    (aux_ne_lem_232 (by norm_num))
  refine ((((aux_lem_22722 W.a₁).union (aux_lem_22722 W.a₂)).union
    (aux_lem_22722 W.a₃)).union ((aux_lem_22722 W.a₄).union
    (aux_lem_22722 W.a₆))).subset fun v aux_sym_6589 ↦ ?_
  simp only [Set.mem_ofPred_eq, AuxNs5239, not_and_or] at aux_sym_6589
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma aux_sym_6462 {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0) (h_step_46974 : W.c₆ ≠ 0) (aux_sym_6589 : v ∉ auxDef_10676 W) :
    aux_sym_708 v W = 0 ∧ aux_sym_7900 v (1728 : F) = 0 ∧ aux_sym_3538 v W = 0 := by
  simp only [auxDef_10676, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at aux_sym_6589
  obtain ⟨⟨⟨⟨hW, h_step_38616⟩, h_step_4784⟩, h_step_35262⟩, h_step_10744⟩ := aux_sym_6589
  have hn := eq_zero_of_weierstrass_lem_12 hW h_step_38616
  have h1728 := aux_eq_zero_lem_1512 v (by norm_num) h_step_10744
  have h_step_38279 := aux_eq_zero_lem_1512 v hΔ h_step_38616
  have h_step_10650 := aux_eq_zero_lem_1512 v h_step_8279 h_step_4784
  have h_step_16583 := aux_eq_zero_lem_1512 v h_step_46974 h_step_35262
  refine ⟨hn, h1728, ?_⟩
  simp only [aux_sym_3538, aux_sym_750, aux_sym_10348, weierstrassDef_69, hn, h1728, h_step_38279, h_step_10650, h_step_16583]
  norm_num

private lemma finrank_ideal_lem_4 :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have aux_sym_8200 := FinitePlace.prod_eq_inv_abs_norm h1728
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at aux_sym_8200
  have aux_sym_5417 := congrArg Real.log aux_sym_8200
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h1728] at aux_sym_5417
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at aux_sym_5417
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [place_log_eq_lem_4 v h1728]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, aux_sym_5417]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma place_ring_hom_eq_lem_2 (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma place_finrank_le_of_weierstrass_lem (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (aux_sym_4971 W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← place_ring_hom_eq_lem_2 (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖) ≤ log 1728 + posLog ‖σ (aux_sym_4971 W / 1728)‖ := by
    intro σ
    have e : aux_sym_4971 W = 1728 * (aux_sym_4971 W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (aux_sym_4971 W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (aux_sym_4971 W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (aux_sym_4971 W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (aux_sym_4971 W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem aux_lem_16221 : weierstrassNumberFieldFinrankDef_3 := by
  intro F _ _ W hΔ h_step_8279 h_step_46974
  set x := aux_sym_4971 W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := aux_lem_13993 hΔ h_step_8279 h_step_46974
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ auxDef_10676 W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v aux_sym_6589 ↦ by_contra fun h ↦ aux_sym_6589 (hf v h)
  have aux_sym_6191 :
      (Function.support fun v ↦ (aux_sym_708 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v aux_sym_6589 ↦ by simp [(aux_sym_6462 hΔ h_step_8279 h_step_46974 aux_sym_6589).1]
  have aux_sym_1355 :
      (Function.support fun v ↦ (aux_sym_7900 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v aux_sym_6589 ↦ by simp [(aux_sym_6462 hΔ h_step_8279 h_step_46974 aux_sym_6589).2.1]
  have h_step_45790 :
      (Function.support fun v ↦ (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v aux_sym_6589 ↦ by simp [(aux_sym_6462 hΔ h_step_8279 h_step_46974 aux_sym_6589).2.2]
  have aux_sym_8133 := place_lem_11 x
  have hloc : ∀ v, (aux_sym_708 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (aux_sym_7900 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 h_step_8279) hΔ) (by norm_num)
    rw [place_ideal_lem_7 v hx0]
    have h := le_of_weierstrass_lem_14 v hΔ h_step_8279 h_step_46974
    have h_step_55136 := ideal_log_lt_lem_2 v
    have h' : (aux_sym_708 v W : ℝ) + (aux_sym_7900 v (1728 : F) : ℝ) ≤
        ((max 0 (-aux_sym_7900 v x) : ℤ) : ℝ) + (aux_sym_3538 v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' h_step_55136.le
    linarith [key]
  have hfin : ∑ᶠ v, (aux_sym_708 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (aux_sym_7900 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib aux_sym_6191 aux_sym_1355, ← finsum_add_distrib aux_sym_8133 h_step_45790]
    exact finsum_le_finsum (aux_sym_6191.union aux_sym_1355 |>.subset (Function.support_add _ _))
      (aux_sym_8133.union h_step_45790 |>.subset (Function.support_add _ _)) hloc
  have h1728 : ∑ᶠ v, (aux_sym_7900 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    finrank_ideal_lem_4
  have h_step_43670 : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have h_step_4221 := place_finrank_le_of_weierstrass_lem W
  rw [← hx] at h_step_4221
  unfold naiveCurveHeightInternal logMinDisc_2 ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [h_step_43670]
  linarith

end AuxNs3019
