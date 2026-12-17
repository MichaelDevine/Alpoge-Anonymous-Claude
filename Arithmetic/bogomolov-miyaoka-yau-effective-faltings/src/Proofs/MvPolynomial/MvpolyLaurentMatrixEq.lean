import Proofs.General.AuxLemmas912
import Proofs.LaurentSeries.LaurentComplexNorm
import Proofs.LaurentSeries.LaurentComplexDerivEq
import Proofs.LaurentSeries.LaurentFinsetCoeffEq
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq4
import Proofs.LaurentSeries.LaurentAlgHomSubalgebra
import Proofs.Measure.MeasureIntegralMvpolyEq6

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

open AuxNs3344.AuxNs4633.LaurentAlgHomNs

private theorem aeval_eval_eq_of_mvpoly_lem_10 {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ laurentSubalgebraComplexDef) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ laurentSubalgebraComplexDef ∧ aux_sym_636 (aeval W P) s = eval (fun j => aux_sym_636 (W j) s) P := by
  let W' : Fin k → laurentSubalgebraComplexDef := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = laurentSubalgebraComplexDef.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := eq_of_complex_norm_lem_4 s hs hs1 (aeval W' P)
  have h3 : (fun i => aux_sym_6692 s hs hs1 (W' i)) = fun j => aux_sym_636 (W j) s :=
    funext fun j => eq_of_complex_norm_lem_4 s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem complex_eventually_ne_zero_of_laurent_lem {f : ℂ⸨X⸩} (hf : f ∈ laurentSubalgebraComplexDef) (aux_sym_706 : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), aux_sym_636 f s ≠ 0 := by
  have ht := AuxNs3344.AuxNs4633.LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have aux_sym_8036 : f.coeff f.order ≠ 0 := fun h => aux_sym_706 (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne aux_sym_8036] with s hs h0
  exact hs (by simp only [aux_sym_636] at h0; rw [h0, zero_mul])

private theorem norm_ne_zero_of_complex_eventually_lem {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, aux_sym_4074, h_step_49251⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, h_step_49251, hs1, aux_sym_4074⟩

private theorem aux_eq_lem_3116 {a b : ℂ⸨X⸩} (ha : a ∈ laurentSubalgebraComplexDef) (hb : b ∈ laurentSubalgebraComplexDef) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : aux_sym_636 (a * b) s = aux_sym_636 a s * aux_sym_636 b s := by
  have := map_mul (aux_sym_6692 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [eq_of_complex_norm_lem_4, eq_of_complex_norm_lem_4, eq_of_complex_norm_lem_4] at this

private theorem aux_eq_lem_16108 {a b : ℂ⸨X⸩} (ha : a ∈ laurentSubalgebraComplexDef) (hb : b ∈ laurentSubalgebraComplexDef) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : aux_sym_636 (a - b) s = aux_sym_636 a s - aux_sym_636 b s := by
  have := map_sub (aux_sym_6692 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [eq_of_complex_norm_lem_4, eq_of_complex_norm_lem_4, eq_of_complex_norm_lem_4] at this

private theorem aux_eq_lem_3929 {a : ℂ⸨X⸩} (ha : a ∈ laurentSubalgebraComplexDef) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : aux_sym_636 (a ^ k) s = aux_sym_636 a s ^ k := by
  have := map_pow (aux_sym_6692 s hs hs1) ⟨a, ha⟩ k
  rwa [eq_of_complex_norm_lem_4, eq_of_complex_norm_lem_4] at this

private theorem eq_of_laurent_complex_lem_9 {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ laurentSubalgebraComplexDef)
    (aux_sym_6589 : ∀ j, v j ∈ laurentSubalgebraComplexDef) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ laurentSubalgebraComplexDef) ∧
      (fun j => aux_sym_636 ((u ⨯₃ v) j) s) = (fun j => aux_sym_636 (u j) s) ⨯₃ (fun j => aux_sym_636 (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (aux_sym_6589 _)) (mul_mem (hu _) (aux_sym_6589 _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [aux_eq_lem_16108 (mul_mem (hu _) (aux_sym_6589 _)) (mul_mem (hu _) (aux_sym_6589 _)) hs hs1,
        aux_eq_lem_3116 (hu _) (aux_sym_6589 _) hs hs1]

private theorem aeval_eval_eq_of_mvpoly_lem_2 {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem eq_zero_of_complex_lem_40 (s : ℂ) : aux_sym_636 0 s = 0 := by simp [aux_sym_636]

theorem aux_lem_7782 : auxDef_8553 := by
  intro _ h_step_1965 δ a n G H H' x X ρ c y z m hδ hG h_step_22058 hx h_step_42392 hy hz hyw hzw hc h_step_31711 hH h_step_47210 aux_sym_2871 h_step_6536 h_step_31858
  obtain ⟨h_step_9071, h_step_54353, h_step_24523, h_step_81, h_step_9400⟩ := h_step_42392
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at h_step_31858 ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have h_step_14769 : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (h_step_54353 j).2 n hn
  have hyc : y ∈ laurentSubalgebraComplexDef := of_laurent_complex_lem y hyw
  have aux_sym_1439 : z ∈ laurentSubalgebraComplexDef := of_laurent_complex_lem z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with h_step_33335
  have h_step_16388 : ∀ j, W j ∈ laurentSubalgebraComplexDef := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (h_step_31711 j)
  have h_step_2235 : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ laurentSubalgebraComplexDef := fun j => by
    have := h_step_16388 j
    rw [iff_of_laurent_complex_lem_2] at this ⊢
    exact fun s hs hs1 => AuxNs3344.AuxNs4633.LaurentComplexNs.laurent_complex_lem this hs hs1
  have h_step_30533 : aeval W G = 0 := by
    rw [h_step_33335, AuxNs3344.AuxNs4633.AuxNs70.aeval_eq_of_mvpoly_lem_114 hG, h_step_9071, mul_zero]
  have h_step_38099 : y * aeval W H' = z * aeval W H := by
    rw [h_step_33335, AuxNs3344.AuxNs4633.AuxNs70.aeval_eq_of_mvpoly_lem_114 hH,
      AuxNs3344.AuxNs4633.AuxNs70.aeval_eq_of_mvpoly_lem_114 h_step_47210]
    linear_combination c ^ n * h_step_6536
  have h_step_26662 : aeval W H' ≠ 0 := by
    rw [h_step_33335, AuxNs3344.AuxNs4633.AuxNs70.aeval_eq_of_mvpoly_lem_114 h_step_47210]
    exact mul_ne_zero (pow_ne_zero _ hc) aux_sym_2871
  have h_step_52758 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [h_step_33335, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact AuxNs3344.AuxNs4633.LaurentFinsetNs.laurent_lem c (X j)
  have h_step_30330 : aux_sym_5438 G W = c ^ (e + 2) • aux_sym_5438 G X := by
    funext j
    simp only [aux_sym_5438, h_step_33335, Pi.smul_apply, smul_eq_mul]
    rw [AuxNs3344.AuxNs4633.AuxNs70.aeval_eq_of_mvpoly_lem_114 (hG.pderiv (i := j))]
    rfl
  have h_step_44907 : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • aux_sym_5438 G X := by
    rw [h_step_52758, h_step_33335]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, h_step_9400, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with h_step_55035
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with h_step_45036
  have hPQ : ∀ j, P j = σ * aux_sym_5438 G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * aux_sym_5438 G W j
    rw [h_step_44907, h_step_30330]
    simp only [h_step_33335, Pi.smul_apply, smul_eq_mul, h_step_55035]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [h_step_55035]
  have h_step_35635 : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact h_step_24523 n hn
    · exact h_step_14769 i n hn
  have h_step_43413 : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact AuxNs3344.AuxNs4633.AuxNs70.coeff_aeval_eq_zero_of_mvpoly_lem_4 _ _ h_step_35635 hn
  have h_step_41279 : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, AuxNs3344.AuxNs4633.AuxNs70.coeff_aeval_eq_of_mvpoly_lem_19 _ _ h_step_35635]
    simp [(h_step_54353 i).1]
  have h_step_23457 : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have h_step_35294 : σ.coeff 0 ≠ 0 := by
    rw [h_step_41279]; exact mul_ne_zero h_step_81.ne_zero (pow_ne_zero _ h_step_23457)
  have h_step_20038 : σ ≠ 0 := fun h => h_step_35294 (by rw [h, HahnSeries.coeff_zero])
  have h_step_14948 : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h_step_35294) (le_of_not_gt fun h => ?_)
    exact h_step_20038 (HahnSeries.coeff_order_eq_zero.mp (h_step_43413 _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (h_step_54353 j).1
  have h_step_50430 : eval x G = 0 := by
    have := AuxNs3344.AuxNs4633.AuxNs70.coeff_aeval_eq_of_mvpoly_lem_19 G X h_step_14769
    rw [h_step_9071, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (h_step_22058 ℂ (RingHom.id ℂ) x h_step_50430 hcon)
  have h_step_48992 : (aux_sym_5438 G X j).coeff 0 ≠ 0 := by
    have := AuxNs3344.AuxNs4633.AuxNs70.coeff_aeval_eq_of_mvpoly_lem_19 (pderiv j G) X h_step_14769
    rw [hfx] at this
    simp only [aux_sym_5438]
    rw [this]
    exact hj
  have h_step_42869 : aux_sym_5438 G W j ≠ 0 := by
    rw [h_step_30330, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => h_step_48992 (by rw [h, HahnSeries.coeff_zero])
  have h_step_17065 : (aux_sym_5438 G W j).coeff (aux_sym_5438 G W j).order ≠ 0 := fun h =>
    h_step_42869 (HahnSeries.coeff_order_eq_zero.mp h)
  have h_step_22978 : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero h_step_20038 h_step_42869
  have h_step_54360 : (P j).order = (aux_sym_5438 G W j).order := by
    rw [hPQ, HahnSeries.order_mul h_step_20038 h_step_42869, h_step_14948, zero_add]
  have h_step_13890 : (P j).coeff (aux_sym_5438 G W j).order = σ.coeff 0 * (aux_sym_5438 G W j).coeff (aux_sym_5438 G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (aux_sym_5438 G W j)
    rw [h_step_14948, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_14948, ← hPQ] at this
    exact this
  have h_step_6520 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h_step_9856 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h_step_17227 := (eq_of_laurent_complex_lem_9 h_step_16388 h_step_2235 h_step_6520 h_step_9856).1
  have h_step_30683 : ∀ k, aux_sym_5438 G W k ∈ laurentSubalgebraComplexDef := fun k => (aeval_eval_eq_of_mvpoly_lem_10 (pderiv k G) h_step_16388 h_step_6520 h_step_9856).1
  have h_step_1237 : ∀ k, P k ∈ laurentSubalgebraComplexDef := fun k => mul_mem (h_step_17227 k) (pow_mem (h_step_16388 i) e)
  set aux_sym_7879 : ℂ → Fin 3 → ℂ := fun s k => aux_sym_636 (W k) s with h_step_30768
  have h_step_11389 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => aux_sym_636 (W k) t)
      (aux_sym_636 (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => AuxNs3344.AuxNs4633.LaurentComplexNs.laurent_complex_of_norm_lem (h_step_16388 k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv aux_sym_7879 s = fun k => aux_sym_636 (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (h_step_11389 s hs hs1 k).differentiableAt]
    funext k; exact (h_step_11389 s hs hs1 k).deriv
  have h_step_25944 : DifferentiableOn ℂ aux_sym_7879 {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (h_step_11389 s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have h_step_54740 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, aux_sym_5438 G (aux_sym_7879 s) k = aux_sym_636 (aux_sym_5438 G W k) s := by
    intro s hs hs1 k
    show aeval (aux_sym_7879 s) (pderiv k G) = aux_sym_636 (aeval W (pderiv k G)) s
    rw [(aeval_eval_eq_of_mvpoly_lem_10 (pderiv k G) h_step_16388 hs hs1).2]
    exact aeval_eval_eq_of_mvpoly_lem_2 _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (aux_sym_7879 s ⨯₃ deriv aux_sym_7879 s) k * aux_sym_7879 s i ^ e = aux_sym_636 (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (eq_of_laurent_complex_lem_9 h_step_16388 h_step_2235 hs hs1).2]
    simp only [h_step_45036]
    rw [aux_eq_lem_3116 (h_step_17227 k) (pow_mem (h_step_16388 i) e) hs hs1, aux_eq_lem_3929 (h_step_16388 i) e hs hs1]
  have h_step_34152 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (aux_sym_7879 s) G = 0 := by
    intro s hs hs1
    rw [← (aeval_eval_eq_of_mvpoly_lem_10 G h_step_16388 hs hs1).2, h_step_30533, eq_zero_of_complex_lem_40]
  have h_step_1732 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (aux_sym_7879 s ⨯₃ deriv aux_sym_7879 s) k * aux_sym_7879 s i ^ (e + 3 - 3) * aux_sym_5438 G (aux_sym_7879 s) l =
        (aux_sym_7879 s ⨯₃ deriv aux_sym_7879 s) l * aux_sym_7879 s i ^ (e + 3 - 3) * aux_sym_5438 G (aux_sym_7879 s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, h_step_54740 s hs hs1, h_step_54740 s hs hs1,
      ← aux_eq_lem_3116 (h_step_1237 k) (h_step_30683 l) hs hs1, ← aux_eq_lem_3116 (h_step_1237 l) (h_step_30683 k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (aux_sym_7879 s ⨯₃ deriv aux_sym_7879 s) j * aux_sym_7879 s i ^ (e + 3 - 3) / aux_sym_5438 G (aux_sym_7879 s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have aux_sym_799 := AuxNs3344.AuxNs4633.LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem (h_step_1237 j) (aux_sym_5438 G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (h_step_54360 ▸ hn))
    have aux_sym_4050 := AuxNs3344.AuxNs4633.LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem (h_step_30683 j) (aux_sym_5438 G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := aux_sym_799.div aux_sym_4050 h_step_17065
    rw [h_step_13890, mul_div_cancel_right₀ _ h_step_17065] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, h_step_54740 s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have h_step_881 : aeval W H' ∈ laurentSubalgebraComplexDef := (aeval_eval_eq_of_mvpoly_lem_10 H' h_step_16388 h_step_6520 h_step_9856).1
  have h_step_22721 : aeval W H ∈ laurentSubalgebraComplexDef := (aeval_eval_eq_of_mvpoly_lem_10 H h_step_16388 h_step_6520 h_step_9856).1
  have h_step_43960 : DifferentiableOn ℂ (aux_sym_636 (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (AuxNs3344.AuxNs4633.LaurentComplexNs.laurent_complex_of_norm_lem h_step_881 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have aux_sym_8602 := norm_ne_zero_of_complex_eventually_lem (complex_eventually_ne_zero_of_laurent_lem h_step_881 h_step_26662)
  have h_step_36966 : W i ≠ 0 := by
    simp only [h_step_33335, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => h_step_23457 ?_
    rw [← (h_step_54353 i).1, h, HahnSeries.coeff_zero]
  have h_step_19053 : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ aux_sym_7879 s ≠ 0 := by
    obtain ⟨s, hs, hs1, h_step_12165⟩ := norm_ne_zero_of_complex_eventually_lem (complex_eventually_ne_zero_of_laurent_lem (h_step_16388 i) h_step_36966)
    exact ⟨s, hs, hs1, fun h => h_step_12165 (congrFun h i)⟩
  have h_step_30751 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      aux_sym_636 y s * eval (aux_sym_7879 s) H' = aux_sym_636 z s * eval (aux_sym_7879 s) H := by
    intro s hs hs1
    rw [← (aeval_eval_eq_of_mvpoly_lem_10 H' h_step_16388 hs hs1).2, ← (aeval_eval_eq_of_mvpoly_lem_10 H h_step_16388 hs hs1).2,
      ← aux_eq_lem_3116 hyc h_step_881 hs hs1, ← aux_eq_lem_3116 aux_sym_1439 h_step_22721 hs hs1, h_step_38099]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      aux_sym_636 (aeval W H') s ≠ 0 → aux_sym_636 (aeval W H') t ≠ 0 →
      aux_sym_7879 s ≠ 0 → aux_sym_7879 t ≠ 0 → aux_sym_7879 s ⨯₃ aux_sym_7879 t = 0 → s = t := by
    intro s t hs h_step_15819 ht h_step_32704 h_step_7629 h_step_43670 hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have aux_sym_799 : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := AuxNs3344.AuxNs4633.AuxNs70.aux_eq_lem_7073 hWs hst
    rw [(aeval_eval_eq_of_mvpoly_lem_10 H' h_step_16388 hs hs1).2] at h_step_7629
    rw [(aeval_eval_eq_of_mvpoly_lem_10 H' h_step_16388 ht aux_sym_799).2] at h_step_43670
    have e1 := h_step_30751 s hs hs1
    have e2 := h_step_30751 t ht aux_sym_799
    have aux_sym_9897 : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (aux_sym_7879 t) Q = τ ^ n * eval (aux_sym_7879 s) Q := by
      intro Q hQ
      rw [hτ, ← aeval_eval_eq_of_mvpoly_lem_2, ← aeval_eval_eq_of_mvpoly_lem_2,
        AuxNs3344.AuxNs4633.AuxNs70.aeval_eq_of_mvpoly_lem_114 hQ]
    rw [aux_sym_9897 H' h_step_47210, aux_sym_9897 H hH] at e2
    rw [aux_sym_9897 H' h_step_47210] at h_step_43670
    have h_step_8245 : τ ^ n ≠ 0 := left_ne_zero_of_mul h_step_43670
    have aux_sym_7858 : aux_sym_636 y t * eval (aux_sym_7879 s) H' = aux_sym_636 z t * eval (aux_sym_7879 s) H := by
      apply mul_left_cancel₀ h_step_8245
      linear_combination e2
    refine AuxNs3344.AuxNs4633.LaurentComplexNs2.aux_eq_lem_5972 hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs h_step_15819 ht h_step_32704 ?_
    apply mul_right_cancel₀ h_step_7629
    change aux_sym_636 y s * aux_sym_636 z t * _ = aux_sym_636 y t * aux_sym_636 z s * _
    linear_combination aux_sym_636 z t * e1 - aux_sym_636 z s * aux_sym_7858
  have hb := AuxNs3344.AuxNs4633.MeasureIntegralNs40.norm_le_of_complex_deriv_lem (e + 3) hδ G hG h_step_22058 m hm h_step_31858 aux_sym_7879 h_step_25944
    h_step_34152 h_step_19053 i (σ.coeff 0) h_step_1732 j hlim (aux_sym_636 (aeval W H')) h_step_43960 aux_sym_8602 hinj h_step_1965
  rw [h_step_41279, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have aux_sym_2439 : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have aux_sym_5010 : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end aux_sym_5167.aux_sym_7962.AuxNs1513
