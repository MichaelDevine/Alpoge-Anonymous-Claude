module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasureExpPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs566ConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs2234

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem card_zmod_eq_lem_44 {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] (α : ι) (P : Z α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)).card * Fintype.card (Z α) =
      (Finset.univ.filter P).card * Fintype.card (∀ i, Z i) := by
  have h_closed_hyp_32 : (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)) =
      Fintype.piFinset (Function.update (fun i => (Finset.univ : Finset (Z i))) α (Finset.univ.filter P)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = α
      · subst hi; simpa using h
      · simp [Function.update_of_ne hi]
    · intro h
      simpa using h α
  rw [h_closed_hyp_32, Fintype.card_piFinset, Fintype.card_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α) (fun i => Fintype.card (Z i))]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (g := fun i => Fintype.card (Z i)) (fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)]; rfl)]
  ring

private theorem card_le_lem_938 {Q m : ℕ} [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q < x.val + m).card ≤ m := by
  have hinj : Set.InjOn (fun x : ZMod Q => x.val + m - Q)
      (Finset.univ.filter fun x : ZMod Q => Q < x.val + m : Set (ZMod Q)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply ZMod.val_injective
    simp only at hxy
    omega
  calc _ ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
            Finset.mem_range] at hx ⊢
          have := ZMod.val_lt x
          omega) hinj
    _ = m := Finset.card_range m

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem zmod_eq_of_bij_lem_2 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun b : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 b d :=
  (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q α))).bijective

private theorem convex_measure_le_lem_4046 (hT : IsTendstoEqPred20 sc) {M S c : ℝ} (hM1 : M = 0 ∨ 1 ≤ M) (hM : M ≤ 2 * sc.T ^ (1 / 1000 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ M * sc.T ^ (1 / 1000 : ℝ)) (hc0 : 0 ≤ c) (hc : c ≤ 25 / sc.T) :
    2 * (M * c) + 8 * artinGaloisDef_72 (M * sc.T ^ (-4 : ℝ)) S ≤ tendstoDef sc 1 * √M := by
  have h_step_hyp_48100 : (1 : ℝ) ≤ (10 : ℝ) ^ 5000 := one_le_pow₀ (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans h_step_hyp_48100 hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  rcases hM1 with h0 | h1
  · subst h0
    simp [artinGaloisDef_72, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  have prop_fld_1538 : (0 : ℝ) ≤ M := le_trans zero_le_one h1
  have h_step_hyp_16180 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h_step_hyp_29554 : M ≤ sc.T := by
    have := ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232.core_arithmetic_le_lem_2454 hT
    have := Real.rpow_nonneg val_fld_2864.le (1 / 1000 : ℝ)
    linarith
  set τ := M * sc.T ^ (-4 : ℝ) with h_step_hyp_22742
  have h_le_hyp_8702 : 0 ≤ τ := mul_nonneg prop_fld_1538 (Real.rpow_nonneg val_fld_2864.le _)
  have h_step_hyp_23186 : τ ≤ sc.T ^ (-3 : ℝ) := by
    have matrix_linear_eq_lem_9940 : sc.T * sc.T ^ (-4 : ℝ) = sc.T ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = 1 + -4 by norm_num, Real.rpow_add val_fld_2864, Real.rpow_one]
    rw [← matrix_linear_eq_lem_9940]
    exact mul_le_mul_of_nonneg_right h_step_hyp_29554 (Real.rpow_nonneg val_fld_2864.le _)
  have deriv_coeff_nat_deg_le_lem_6 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-1 : ℝ) := by
    have h := Real.rpow_le_rpow h_le_hyp_8702 h_step_hyp_23186 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul val_fld_2864.le] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_mem_hyp_1942 : τ * S ≤ sc.T ^ (-1 : ℝ) := by
    have hS2 : S ≤ sc.T * sc.T := hS.trans (mul_le_mul h_step_hyp_29554 h_step_hyp_16180 (Real.rpow_nonneg val_fld_2864.le _) val_fld_2864.le)
    have e1 : sc.T ^ (-3 : ℝ) * (sc.T * sc.T) = sc.T ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = -3 + 1 + 1 by norm_num, Real.rpow_add val_fld_2864, Real.rpow_add val_fld_2864, Real.rpow_one]
      ring
    rw [← e1]
    exact mul_le_mul h_step_hyp_23186 hS2 hS0 (Real.rpow_nonneg val_fld_2864.le _)
  have h_le_hyp_1738 : (sc.T ^ (-(1 / 2) : ℝ)) ^ 2 = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hk : artinGaloisDef_72 τ S ≤ 2 * sc.T ^ (-(1 / 2) : ℝ) := by
    unfold artinGaloisDef_72
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, h_le_hyp_1738]
    have h4 : (0 : ℝ) ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    nlinarith
  have h_mem_hyp_2276 : M * c ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹ ≤ sc.T ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    calc M * c ≤ (2 * sc.T ^ (1 / 1000 : ℝ)) * (25 / sc.T) :=
          mul_le_mul hM hc hc0 (mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864.le _))
      _ = 50 * (sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹) := by ring
      _ ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by linarith
  have core_arithmetic_eq_lem_23628 : (1000 : ℝ) ≤ sc.T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1000 : ℝ) ^ (6 : ℕ))
      (le_trans (by rw [show (1000 : ℝ) ^ (6 : ℕ) = 10 ^ 18 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1 : (1000 : ℝ) ^ (6 : ℕ) ≤ sc.T) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsplit : sc.T ^ (-(1 / 2) : ℝ) = sc.T ^ (-(1 / 3) : ℝ) * (sc.T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]; norm_num
  have h_sum_hyp_8 : tendstoDef sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by unfold tendstoDef; norm_num
  have hsq : 1 ≤ √M := Real.one_le_sqrt.mpr h1
  have h_step_hyp_4904 : 0 ≤ sc.T ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have hinv : (sc.T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact core_arithmetic_eq_lem_23628
  have h_eq_hyp_1326 : 116 * sc.T ^ (-(1 / 2) : ℝ) ≤ sc.T ^ (-(1 / 3) : ℝ) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hinv h_step_hyp_4904
    nlinarith
  rw [h_sum_hyp_8]
  calc 2 * (M * c) + 8 * artinGaloisDef_72 τ S ≤ 116 * sc.T ^ (-(1 / 2) : ℝ) := by
        have := Real.rpow_nonneg val_fld_2864.le (-(1 / 2) : ℝ); linarith
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) := h_eq_hyp_1326
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) * √M := le_mul_of_one_le_right h_step_hyp_4904 hsq

private theorem card_zmod_ne_lem_14 (hT : IsTendstoEqPred20 sc) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.1) p.2.2 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
  classical
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set A : σ → Finset ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) := fun α =>
    Finset.univ ×ˢ ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α) ×ˢ Finset.univ)
    with h_step_hyp_60346
  have hsub : (Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
      IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.1) p.2.2 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)) ⊆ Finset.univ.biUnion A := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, h_step_hyp_60346, Finset.mem_product, Finset.mem_filter]
    by_contra hcon
    have core_arithmetic_eq_lem_7230 : ∀ α, (p.2.1 α).val + q α ≤ Q α := fun α => not_lt.mp fun h => hcon ⟨α, by simp [h]⟩
    apply hp
    funext α
    have hlt : (p.2.1 α).val + (p.2.2 α).val < Q α := by
      have h1 := core_arithmetic_eq_lem_7230 α
      have h2 := ZMod.val_lt (p.2.2 α)
      omega
    have hd : (((p.2.2 α).val : ℕ) : ZMod (Q α)).val = (p.2.2 α).val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (p.2.1 α + (((p.2.2 α).val : ℕ) : ZMod (Q α))).val = (p.2.1 α).val + (p.2.2 α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    simp only [IsZmodZmodEqPred20]
    rw [h1]
    push_cast
    ring
  have hA : ∀ α, ((A α).card : ℝ) ≤ sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
    intro α
    have hc := card_zmod_eq_lem_44 (Z := fun α => ZMod (Q α)) α (fun x : ZMod (Q α) => Q α < x.val + q α)
    have ht := card_le_lem_938 (Q := Q α) (m := q α)
    rw [ZMod.card] at hc
    have hc' : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
        q α * Fintype.card (∀ α, ZMod (Q α)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      simp only [Nat.cast_mul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    have h_lt_hyp_742 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_step_hyp_43328 : (q α : ℝ) ≤ Q α * sc.T ^ (-4 : ℝ) := by
      rw [Real.rpow_neg val_fld_2864.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (by positivity)]
      exact hq α
    have hfb : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) ≤
        sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α)) := by
      have h3 : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
          (sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Q α := by
        calc _ ≤ _ := hc'
          _ ≤ (Q α * sc.T ^ (-4 : ℝ)) * Fintype.card (∀ α, ZMod (Q α)) :=
            mul_le_mul_of_nonneg_right h_step_hyp_43328 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 h_lt_hyp_742
    simp only [h_step_hyp_60346, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (Q₀ α)) := by positivity
    have h4 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (q α)) := by positivity
    calc (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          (((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) *
            Fintype.card (∀ α, ZMod (q α)))
        ≤ (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          ((sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Fintype.card (∀ α, ZMod (q α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfb h4) h0
      _ = _ := by ring
  calc _ ≤ ((Finset.univ.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((A α).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _α : σ, sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := Finset.sum_le_sum fun α _ => hA α
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem convex_measure_eq_of_log_card_lem_14 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (p α))
    (h₀ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) y (δ * √(Fintype.card σ)))
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α)) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) y ((δ + 2 * tendstoDef sc 1) * √(Fintype.card σ)) := by
  classical
  have hj := ArtinDedekindLSeries.ConvexMeasureNs1188.zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q)
  have hMod := ConvexMeasureNs566.card_eq_of_log_lem_6 hT hσ h_log_hyp J₀ (le_refl (∑ α, Real.log (Q₀ α)))
  have hn := ArtinDedekindLSeries.ConvexMeasureNs1188.convex_measure_prop_of_log_card_lem_22 hT hQ h_log_hyp J₀ J
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_hyp_15398 : (0 : ℝ) ≤ Fintype.card σ * sc.T ^ (-4 : ℝ) := by positivity
  have hτ₁ : (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ 1 := by
    have h_log_le_hyp_390 : (0 : ℝ) < sc.T := by linarith
    have h_step_hyp_60530 : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := CoreArithmeticNs1232.core_arithmetic_le_lem_2454 hT
      have := Real.rpow_nonneg h_log_le_hyp_390.le (1 / 1000 : ℝ)
      linarith
    calc (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ sc.T * sc.T ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hσ.trans h_step_hyp_60530) (by positivity)
      _ = sc.T ^ (1 + -4 : ℝ) := by rw [Real.rpow_add h_log_le_hyp_390, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hτ : ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.1) p.2.2 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) :=
    card_zmod_ne_lem_14 hT hq
  have key := PolynomialRingsNs52.computable_abs_le_lem (ConvexMeasureNs1494 := ∀ α, ZMod (Q₀ α)) (Γ := ∀ α, ZMod (Q₀ α)) (Γ' := ∀ α, ZMod (Q α))
    (Δ := ∀ α, ZMod (q α)) (act := fun b d => IsZmodZmodEqPred20 b d) (act' := fun b d => IsZmodZmodEqPred20 b d)
    (j := fun a => IsZmodZmodEqPred20 a.1 a.2) (ξ := ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)
    (val_fld_48 := ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (y := y)
    (fun d => zmod_eq_of_bij_lem_2 d) hj 1 hn hMod h_step_hyp_15398 hτ₁ (by convert hτ) h₀
  refine polynomial_rings_prop_lem_1776 key ?_
  have hM1 : (Fintype.card σ : ℝ) = 0 ∨ 1 ≤ (Fintype.card σ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hS0 : (0 : ℝ) ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_hyp α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set v := sc.T⁻¹ with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 < v := inv_pos.mpr val_fld_2864
  have h_step_hyp_43026 : v * sc.T = 1 := inv_mul_cancel₀ val_fld_2864.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [core_arithmetic_eq_lem_15176, one_div]; exact inv_anti₀ (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_1524 : (sc.T ^ 4)⁻¹ = v ^ 4 := by rw [core_arithmetic_eq_lem_15176, inv_pow]
  have h_step_hyp_32584 : sc.τ ≤ v ^ 4 := by
    have h2 : sc.e / sc.T ≤ v := by
      rw [div_eq_mul_inv, ← core_arithmetic_eq_lem_15176]
      have := sc.tot_deg_le_lem_36
      calc sc.e * v ≤ 1 * v := mul_le_mul_of_nonneg_right (this.trans (by
            rw [one_div]; exact inv_le_one_of_one_le₀ val_fld_5822)) abs_sum_le_lem_246.le
        _ = v := one_mul v
    exact sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) h2 4)
  have hf : coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 3 * (2 * v) := by
    rw [val_fld_1524]
    have hx0 : 0 ≤ 2 * v ^ 4 + sc.τ := by have := sc.core_arithmetic_lt_lem_244; positivity
    have hx3 : 2 * v ^ 4 + sc.τ ≤ 3 * v ^ 4 := by linarith
    have h_val_hyp_28 : v ^ 4 ≤ v ^ 2 * (1 / 100) ^ 2 := by
      rw [show v ^ 4 = v ^ 2 * v ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ abs_sum_le_lem_246.le hv1 2) (by positivity)
    apply core_arithmetic_le_lem_862 hx0 (by positivity)
    · nlinarith
    · nlinarith
    · have hs : √(2 * v ^ 4 + sc.τ) * sc.T ≤ 1 := by
        have hle : 2 * v ^ 4 + sc.τ ≤ v ^ 2 := by nlinarith
        have h1 : √(2 * v ^ 4 + sc.τ) ≤ v := by
          calc √(2 * v ^ 4 + sc.τ) ≤ √(v ^ 2) := Real.sqrt_le_sqrt hle
            _ = v := Real.sqrt_sq abs_sum_le_lem_246.le
        calc √(2 * v ^ 4 + sc.τ) * sc.T ≤ v * sc.T := mul_le_mul_of_nonneg_right h1 val_fld_2864.le
          _ = 1 := h_step_hyp_43026
      calc (2 * v ^ 4 + sc.τ) * sc.T = √(2 * v ^ 4 + sc.τ) * (√(2 * v ^ 4 + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √(2 * v ^ 4 + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √(2 * v ^ 4 + sc.τ) := mul_one _
  have he : 50 * sc.e ≤ v := by
    have h_le_hyp_11598 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h2 : sc.T ^ (-2 : ℝ) = v ^ 2 := by
      rw [Real.rpow_neg val_fld_2864.le, core_arithmetic_eq_lem_15176, inv_pow]; norm_cast
    have : v ^ 2 ≤ v * (1 / 100) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hv1 abs_sum_le_lem_246.le
    linarith [hT.2.2]
  have hc0 : (0 : ℝ) ≤ 50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := by
    have := sc.polynomial_rings_lt_lem_40; unfold coreArithmeticDef_620; positivity
  have hc : 50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 25 / sc.T := by
    rw [div_eq_mul_inv, ← core_arithmetic_eq_lem_15176]; linarith
  have hb := convex_measure_le_lem_4046 hT hM1 hσ hS0 hS hc0 hc
  have matrix_linear_eq_lem_5150 : (δ + 2 * tendstoDef sc 1) * √(Fintype.card σ : ℝ) =
      δ * √(Fintype.card σ : ℝ) + tendstoDef sc 1 * √(Fintype.card σ : ℝ) + tendstoDef sc 1 * √(Fintype.card σ : ℝ) := by ring
  rw [matrix_linear_eq_lem_5150]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs2234
