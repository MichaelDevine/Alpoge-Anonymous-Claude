module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52


private theorem card_zmod_le_lem_16 (q p : ℕ) [NeZero q] [NeZero p] :
    (Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val).card ≤ p * p := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val)
    (t := Finset.range p ×ˢ Finset.range p)
    (fun x : ZMod q × ZMod p => (x.2.val, x.1.val + x.2.val - q)) (by
      intro x hx
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have h1 := ZMod.val_lt x.1
      have h2 := ZMod.val_lt x.2
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega) (by
      intro x hx y hy hxy
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have hy' : q ≤ y.1.val + y.2.val := (Finset.mem_filter.1 hy).2
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : x.1.val = y.1.val := by omega
      exact Prod.ext (ZMod.val_injective _ h3) (ZMod.val_injective _ h1))
  simpa [Finset.card_product] using h

private theorem card_zmod_le_lem_38 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] (α : σ) :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) ≤
      (p α : ℝ) / q α *
        (Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) : ℝ) := by
  classical
  let f : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) →+ ZMod (q α) × ZMod (p α) :=
    ((Pi.evalAddMonoidHom (fun β => ZMod (q β)) α).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))).prod
      ((Pi.evalAddMonoidHom (fun β => ZMod (p β)) α).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
  have hf : ∀ t, f t = (t.2.1 α, t.2.2 α) := fun t => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(0, Pi.single α x, Pi.single α y), by simp [hf]⟩
  set k := (Finset.univ.filter fun t => f t = 0).card with hk
  have h_step_hyp_26934 : ∀ h, (Finset.univ.filter fun t => f t = h).card = k := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj h) (hsurj 0)
  have hG : Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) =
      q α * p α * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [h_step_hyp_26934, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
  have hS : (Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card =
      (Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val) (by
        intro t ht
        simpa [hf] using ht)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← h_step_hyp_26934 h, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := (Finset.mem_filter.1 hh).2
      rw [hf] at h'
      subst h'
      exact this
  have hB := card_zmod_le_lem_16 (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' core_arithmetic_exists_lem_758
    _ = _ := by field_simp

private theorem card_sum_zmod_ne_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 t.1 t.2.2) t.2.1 ≠ IsZmodZmodEqPred20 t.1 (IsZmodZmodEqPred20 t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  set G := (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))
  have hsub : (Finset.univ.filter fun t : G =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 t.1 t.2.2) t.2.1 ≠ IsZmodZmodEqPred20 t.1 (IsZmodZmodEqPred20 t.2.1 t.2.2)) ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply ht.2
    funext α
    have hlt : (t.2.1 α).val + (t.2.2 α).val < q α := by
      have := hno α (Finset.mem_univ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    have hc : (t.2.2 α).val < q α := by omega
    simp only [IsZmodZmodEqPred20]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hcard : Fintype.card G = Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
      Fintype.card (∀ α, ZMod (p α)) := by
    simp only [G, Fintype.card_prod, mul_assoc]
  calc ((Finset.univ.filter fun t : G =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 t.1 t.2.2) t.2.1 ≠ IsZmodZmodEqPred20 t.1 (IsZmodZmodEqPred20 t.2.1 t.2.2)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
          q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((Finset.univ.filter fun t : G => q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card G : ℝ) :=
        Finset.sum_le_sum fun α _ => card_zmod_le_lem_38 α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem convex_measure_le_lem_2468 (hT : IsTendstoEqPred20 sc) : 6 * tendstoDef sc 1 ≤ convexMeasureDef_656 sc := by
  have val_fld_1524 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) val_fld_1524
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) val_fld_1524
  have e1 : tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold tendstoDef; norm_num
  have matrix_linear_eq_lem_9940 : convexMeasureDef_656 sc = sc.T ^ (8 / 27 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
    unfold convexMeasureDef_656 tendstoDef
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ sc.T ^ (8 / 27 : ℝ) := by
    have deriv_coeff_nat_deg_le_lem_6 : (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) = sc.T ^ (32 / 27 : ℝ) := by
      rw [← Real.rpow_mul_natCast val_fld_2864.le]
      norm_num
    have IsSumExistsPred28 : (6 : ℝ) ^ (4 : ℕ) ≤ (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) := by
      rw [deriv_coeff_nat_deg_le_lem_6]
      calc (6 : ℝ) ^ (4 : ℕ) ≤ sc.T := le_trans (by norm_num) val_fld_1524
        _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (32 / 27 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 IsSumExistsPred28
  rw [e1, matrix_linear_eq_lem_9940]
  exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)

private theorem convex_measure_le_lem_2434 (hT : IsTendstoEqPred20 sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (h_le_hyp_8702 : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * artinGaloisDef_72 τ S ≤ tendstoDef sc 1 * √M := by
  have val_fld_1524 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) val_fld_1524
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) val_fld_1524
  have he0 : 0 ≤ tendstoDef sc 1 := by unfold tendstoDef; positivity
  have prop_fld_1538 : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hinner : 64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ tendstoDef sc 1 ^ 2 * M := by
    rcases hM with h0 | h1
    · have : τ = 0 := le_antisymm (by rw [h0] at hτ; simpa using hτ) h_le_hyp_8702
      rw [this, h0, Real.zero_rpow (by norm_num)]
      simp
    · have hinv : (sc.T ^ 10)⁻¹ = sc.T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg val_fld_2864.le]
        norm_cast
      have h_step_hyp_33944 : τ ^ ((3 : ℝ) / 4) ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ ^ ((3 : ℝ) / 4) ≤ (M * sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow h_le_hyp_8702 (by rw [← hinv]; exact hτ) (by norm_num)
          _ = M ^ ((3 : ℝ) / 4) * (sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow prop_fld_1538 (by positivity)
          _ = M ^ ((3 : ℝ) / 4) * sc.T ^ (-15 / 2 : ℝ) := by
              rw [← Real.rpow_mul val_fld_2864.le]
              norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc M ^ ((3 : ℝ) / 4) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                _ = M := Real.rpow_one M
      have htS : τ * S ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ * S ≤ (M * sc.T ^ (-10 : ℝ)) * sc.T :=
              mul_le_mul (by rw [← hinv]; exact hτ) hS hS0 (by positivity)
          _ = M * sc.T ^ (-9 : ℝ) := by
              rw [mul_assoc]
              congr 1
              calc sc.T ^ (-10 : ℝ) * sc.T = sc.T ^ (-10 : ℝ) * sc.T ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = sc.T ^ (-9 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) prop_fld_1538
      have matrix_linear_eq_lem_6442 : tendstoDef sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold tendstoDef
        rw [← Real.rpow_mul_natCast val_fld_2864.le, ← Real.rpow_add val_fld_2864]
        norm_num
      have h_eq_hyp_6070 : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) val_fld_1524
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [matrix_linear_eq_lem_6442]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg prop_fld_1538 hp
      nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_6070 hMp]
  unfold artinGaloisDef_72
  have h_le_hyp_118 : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h_le_hyp_118, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(tendstoDef sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = tendstoDef sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]

theorem log_prop_of_card_lem_2 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} (hp : ∀ α m μ, p' α m μ ≤ p α m μ)
    (hU : U ≤ sc.T ^ (1 / 1000 : ℝ)) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p' α)))
    (h : ArtinGaloisMemNs2 sc p y lo U δ) : ArtinGaloisMemNs2 sc p' y lo (U - 5 * Real.log sc.T) (2 * δ + convexMeasureDef_656 sc) := by

  classical
  intro Q _ hQq h_eq_hyp_6570 J'
  set T := sc.T with h_step_hyp_60652
  have val_fld_1524 : (10 : ℝ) ^ 4 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by norm_num) val_fld_1524
  have val_fld_5822 : 1 ≤ T := le_trans (by norm_num) val_fld_1524
  have h_log_height_hyp_12 : 0 ≤ Real.log T := Real.log_nonneg val_fld_5822
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_step_hyp_54196 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have h_lt_hyp_742 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm1 : ∀ α, 1 ≤ (Q α : ℝ) * T ^ 4 := fun α =>
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      (one_le_pow₀ val_fld_5822)
  let Q₀ : σ → ℕ := fun α => ⌈(Q α : ℝ) * T ^ 4⌉₊
  have h_step_hyp_38808 : ∀ α, (Q α : ℝ) * T ^ 4 ≤ Q₀ α := fun α => Nat.le_ceil _
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨by
    have : (0 : ℝ) < Q₀ α := lt_of_lt_of_le (by linarith [hm1 α]) (h_step_hyp_38808 α)
    exact_mod_cast this.ne'⟩
  have h_eq_hyp_440 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (h_lt_hyp_742 α).le (one_le_pow₀ val_fld_5822)) (h_step_hyp_38808 α)
  have h_log_hyp_568 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have mvpoly_poly_ideal_exists_lem_42 : (Q₀ α : ℝ) ≤ 2 * ((Q α : ℝ) * T ^ 4) := by
      have := (Nat.ceil_lt_add_one (by linarith [hm1 α] : (0 : ℝ) ≤ (Q α : ℝ) * T ^ 4)).le
      linarith [hm1 α]
    calc Real.log (Q₀ α) ≤ Real.log (2 * ((Q α : ℝ) * T ^ 4)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) mvpoly_poly_ideal_exists_lem_42
      _ = Real.log 2 + (Real.log (Q α) + 4 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (mul_pos (h_lt_hyp_742 α) (pow_pos val_fld_2864 4)).ne',
            Real.log_mul (h_lt_hyp_742 α).ne' (pow_pos val_fld_2864 4).ne',
            Real.log_pow]
          push_cast
          ring
      _ ≤ U := by linarith [(h_eq_hyp_6570 α).2]
  have h_log_le_hyp_920 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_eq_hyp_6570 α).1.trans (Real.log_le_log (h_lt_hyp_742 α) (h_eq_hyp_440 α))
  have h_step_hyp_40582 : ∀ α, (q α : ℝ) * T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_eq_hyp_440 α)
  have h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ T ^ (1 / 1000 : ℝ) := fun α => (h_log_hyp_568 α).trans hU
  have h_le_hyp_1918 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [(h_eq_hyp_6570 α).2]
  have J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (p' α) := fun α =>
    Classical.choice (hex Q₀ h_step_hyp_40582 (fun α => ⟨h_log_le_hyp_920 α, h_log_hyp_568 α⟩) α).2
  have MatrixLinearNs904 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQq (fun α => ⟨(h_eq_hyp_6570 α).1, h_le_hyp_1918 α⟩) α).1
  have h₂ := h Q hQq (fun α => ⟨(h_eq_hyp_6570 α).1, h_le_hyp_1918 α⟩) MatrixLinearNs904
  have h₁ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (MatrixLinearNs904 α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (Real.sqrt (∑ _α : σ, tendstoDef sc 1 ^ 2)) :=
    ArtinDedekindLSeries.PolynomialRingsNs52.sqrt_sum_eq_lem fun α => convex_measure_prop_of_log_lem_46 (hp α) (J₀ α) (MatrixLinearNs904 α) (h_step_hyp_38808 α) hT (h_log_hyp α)
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_hyp_22732
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_step_hyp_43226
  set τ : ℝ := ∑ α, (q α : ℝ) / Q α with h_step_hyp_22742
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_hyp_29554 : M ≤ T := hσ.trans h_step_hyp_54196
  have h_step_hyp_4534 : ∀ α, (q α : ℝ) / Q α ≤ (T ^ 10)⁻¹ := fun α => by
    rw [div_le_iff₀ (h_lt_hyp_742 α), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQq α
  have h_le_hyp_8702 : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have h_step_hyp_39300 : τ ≤ M * (T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => h_step_hyp_4534 α
      _ = M * (T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : τ ≤ 1 := by
    refine h_step_hyp_39300.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ T := h_step_hyp_29554
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ T := by
    calc S ≤ ∑ _α : σ, T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_hyp α
      _ = M * T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have absDef_164 := card_eq_of_log_lem_6 hT hσ h_log_hyp J₀ (S := S) le_rfl
  have h_card_hyp_132 := card_sum_zmod_ne_lem_2 (Q := Q₀) (q := Q) (p := q)
  have hc := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (act := IsZmodZmodEqPred20) (combinatoricsGraphDef_586 := IsZmodZmodEqPred20) (h_step_hyp_41292 := IsZmodZmodEqPred20) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod (Q₀ α)))).bijective) h_le_hyp_8702 hτ1
    (by
      convert h_card_hyp_132 using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) absDef_164
  have hq4 : ∀ α, (q α : ℝ) * T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)) (hQq α)
  have h_le_hyp_8008 : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := convex_measure_le_lem_2434 hT h_le_hyp_8008 h_le_hyp_8702 h_step_hyp_39300 hS0 hST
  have he0 : 0 ≤ tendstoDef sc 1 := by unfold tendstoDef; positivity
  have hsq : Real.sqrt (∑ _α : σ, tendstoDef sc 1 ^ 2) = tendstoDef sc 1 * √M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul prop_fld_1538, Real.sqrt_sq he0,
      mul_comm]
  have h₀ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) y
      ((2 * δ + 4 * tendstoDef sc 1) * √M) := by
    refine ArtinDedekindLSeries.PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hc ?_
    rw [hsq]
    nlinarith [hk]
  have hd := ArtinDedekindLSeries.ConvexMeasureNs1482.computable_abs_le_lem hT hσ y h_log_hyp J₀ h₀ hq4 h_step_hyp_38808 J'
  refine ArtinDedekindLSeries.PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hd ?_
  have core_arithmetic_eq_lem_23628 := convex_measure_le_lem_2468 hT
  have h_step_hyp_40234 : 0 ≤ √M := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 h_step_hyp_40234]

end ArtinDedekindLSeries.ConvexMeasureNs1482
