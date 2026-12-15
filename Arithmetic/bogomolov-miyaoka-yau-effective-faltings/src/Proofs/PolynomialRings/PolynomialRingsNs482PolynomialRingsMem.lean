import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs670CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs1240CoeffNormNe
import Proofs.CoreArithmetic.CoreArithmeticNs3570DerivCoeffEq
import Proofs.PolynomialRings.Homogeneous2PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs588AbelianHeights36
import Proofs.ComplexAnalytic.ComplexAnalyticNs178MvpolyPolyEq

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

open ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs588

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_26 {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ coreArithmeticDef_76) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ coreArithmeticDef_76 ∧ abelianHeightsDef_36 (aeval W P) s = eval (fun j => abelianHeightsDef_36 (W j) s) P := by
  let W' : Fin k → coreArithmeticDef_76 := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = coreArithmeticDef_76.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := core_arithmetic_eq_of_norm_lem s hs hs1 (aeval W' P)
  have h3 : (fun i => IsMvpolyPolyMemPred6 s hs hs1 (W' i)) = fun j => abelianHeightsDef_36 (W j) s :=
    funext fun j => core_arithmetic_eq_of_norm_lem s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem polynomial_rings_eventually_lem_2 {f : ℂ⸨X⸩} (hf : f ∈ coreArithmeticDef_76) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), abelianHeightsDef_36 f s ≠ 0 := by
  have ht := ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have coeff_ne_zero_of_val_lem : f.coeff f.order ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne coeff_ne_zero_of_val_lem] with s hs h0
  exact hs (by simp only [abelianHeightsDef_36] at h0; rw [h0, zero_mul])

private theorem norm_exists_lem_88 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, det_eq_lem_132, h_le_hyp_13608⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, h_le_hyp_13608, hs1, det_eq_lem_132⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_234 {a b : ℂ⸨X⸩} (ha : a ∈ coreArithmeticDef_76) (hb : b ∈ coreArithmeticDef_76) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : abelianHeightsDef_36 (a * b) s = abelianHeightsDef_36 a s * abelianHeightsDef_36 b s := by
  have := map_mul (IsMvpolyPolyMemPred6 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [core_arithmetic_eq_of_norm_lem, core_arithmetic_eq_of_norm_lem, core_arithmetic_eq_of_norm_lem] at this

private theorem polynomial_rings_eq_of_norm_lem_16 {a b : ℂ⸨X⸩} (ha : a ∈ coreArithmeticDef_76) (hb : b ∈ coreArithmeticDef_76) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : abelianHeightsDef_36 (a - b) s = abelianHeightsDef_36 a s - abelianHeightsDef_36 b s := by
  have := map_sub (IsMvpolyPolyMemPred6 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [core_arithmetic_eq_of_norm_lem, core_arithmetic_eq_of_norm_lem, core_arithmetic_eq_of_norm_lem] at this

private theorem polynomial_rings_eq_of_norm_lem_2 {a : ℂ⸨X⸩} (ha : a ∈ coreArithmeticDef_76) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : abelianHeightsDef_36 (a ^ k) s = abelianHeightsDef_36 a s ^ k := by
  have := map_pow (IsMvpolyPolyMemPred6 s hs hs1) ⟨a, ha⟩ k
  rwa [core_arithmetic_eq_of_norm_lem, core_arithmetic_eq_of_norm_lem] at this

private theorem polynomial_rings_mem_of_norm_lem_8 {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ coreArithmeticDef_76)
    (core_arithmetic_eq_lem_15176 : ∀ j, v j ∈ coreArithmeticDef_76) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ coreArithmeticDef_76) ∧
      (fun j => abelianHeightsDef_36 ((u ⨯₃ v) j) s) = (fun j => abelianHeightsDef_36 (u j) s) ⨯₃ (fun j => abelianHeightsDef_36 (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (core_arithmetic_eq_lem_15176 _)) (mul_mem (hu _) (core_arithmetic_eq_lem_15176 _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [polynomial_rings_eq_of_norm_lem_16 (mul_mem (hu _) (core_arithmetic_eq_lem_15176 _)) (mul_mem (hu _) (core_arithmetic_eq_lem_15176 _)) hs hs1,
        polynomial_rings_eq_of_mvpoly_poly_lem_234 (hu _) (core_arithmetic_eq_lem_15176 _) hs hs1]

private theorem mvpoly_poly_eq_lem_18 {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem polynomial_rings_eq_zero_lem_160 (s : ℂ) : abelianHeightsDef_36 0 s = 0 := by simp [abelianHeightsDef_36]

theorem polynomial_rings_eq_lem_1666 : IsCoreArithmeticEqPred1834 := by
  intro _ h_step_hyp_2292 δ a n G H H' x X ρ c y z m hδ hG h_le_hyp_6126 hx h_step_hyp_47926 hy hz hyw hzw hc h_subset_hyp_160 hH h_lt_hyp_1960 prop_fld_520 h_step_hyp_7452 h_log_height_hyp_54
  obtain ⟨h_eq_hyp_1560, h_step_hyp_61424, h_step_hyp_27742, h_step_hyp_108, h_step_hyp_10702⟩ := h_step_hyp_47926
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at h_log_height_hyp_54 ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have h_lt_hyp_552 : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (h_step_hyp_61424 j).2 n hn
  have hyc : y ∈ coreArithmeticDef_76 := core_arithmetic_prop_of_coeff_norm_lem y hyw
  have deriv_card_coeff_prop_lem : z ∈ coreArithmeticDef_76 := core_arithmetic_prop_of_coeff_norm_lem z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with h_eq_hyp_5796
  have h_cont_hyp_88 : ∀ j, W j ∈ coreArithmeticDef_76 := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (h_subset_hyp_160 j)
  have h_nat_deg_eq_hyp : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ coreArithmeticDef_76 := fun j => by
    have := h_cont_hyp_88 j
    rw [has_sum_coeff_norm_iff_lem] at this ⊢
    exact fun s hs hs1 => ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs1240.deriv_coeff_norm_eq_lem this hs hs1
  have h_eq_hyp_5290 : aeval W G = 0 := by
    rw [h_eq_hyp_5796, ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_of_mvpoly_poly_lem_662 hG, h_eq_hyp_1560, mul_zero]
  have h_log_height_hyp_58 : y * aeval W H' = z * aeval W H := by
    rw [h_eq_hyp_5796, ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_of_mvpoly_poly_lem_662 hH,
      ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_of_mvpoly_poly_lem_662 h_lt_hyp_1960]
    linear_combination c ^ n * h_step_hyp_7452
  have h_ne_zero_hyp_956 : aeval W H' ≠ 0 := by
    rw [h_eq_hyp_5796, ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_of_mvpoly_poly_lem_662 h_lt_hyp_1960]
    exact mul_ne_zero (pow_ne_zero _ hc) prop_fld_520
  have h_deriv_eq_hyp_32 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [h_eq_hyp_5796, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs3570.deriv_eq_lem_4 c (X j)
  have h_step_hyp_34402 : deriv_sum_eq_lem_42 G W = c ^ (e + 2) • deriv_sum_eq_lem_42 G X := by
    funext j
    simp only [deriv_sum_eq_lem_42, h_eq_hyp_5796, Pi.smul_apply, smul_eq_mul]
    rw [ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hG.pderiv (i := j))]
    rfl
  have h_step_hyp_50724 : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • deriv_sum_eq_lem_42 G X := by
    rw [h_deriv_eq_hyp_32, h_eq_hyp_5796]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, h_step_hyp_10702, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with h_step_hyp_62168
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with h_step_hyp_50862
  have hPQ : ∀ j, P j = σ * deriv_sum_eq_lem_42 G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * deriv_sum_eq_lem_42 G W j
    rw [h_step_hyp_50724, h_step_hyp_34402]
    simp only [h_eq_hyp_5796, Pi.smul_apply, smul_eq_mul, h_step_hyp_62168]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [h_step_hyp_62168]
  have h_step_hyp_40368 : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact h_step_hyp_27742 n hn
    · exact h_lt_hyp_552 i n hn
  have h_coeff_lt_hyp_6 : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.coeff_eq_zero_of_mvpoly_poly_lem_24 _ _ h_step_hyp_40368 hn
  have h_le_hyp_11494 : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.coeff_eq_of_mvpoly_poly_lem_302 _ _ h_step_hyp_40368]
    simp [(h_step_hyp_61424 i).1]
  have h_log_height_eq_hyp_8 : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have h_ne_zero_hyp_1266 : σ.coeff 0 ≠ 0 := by
    rw [h_le_hyp_11494]; exact mul_ne_zero h_step_hyp_108.ne_zero (pow_ne_zero _ h_log_height_eq_hyp_8)
  have h_step_hyp_22660 : σ ≠ 0 := fun h => h_ne_zero_hyp_1266 (by rw [h, HahnSeries.coeff_zero])
  have h_step_hyp_16956 : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h_ne_zero_hyp_1266) (le_of_not_gt fun h => ?_)
    exact h_step_hyp_22660 (HahnSeries.coeff_order_eq_zero.mp (h_coeff_lt_hyp_6 _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (h_step_hyp_61424 j).1
  have h_step_hyp_56972 : eval x G = 0 := by
    have := ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.coeff_eq_of_mvpoly_poly_lem_302 G X h_lt_hyp_552
    rw [h_eq_hyp_1560, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (h_le_hyp_6126 ℂ (RingHom.id ℂ) x h_step_hyp_56972 hcon)
  have h_le_hyp_13556 : (deriv_sum_eq_lem_42 G X j).coeff 0 ≠ 0 := by
    have := ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.coeff_eq_of_mvpoly_poly_lem_302 (pderiv j G) X h_lt_hyp_552
    rw [hfx] at this
    simp only [deriv_sum_eq_lem_42]
    rw [this]
    exact hj
  have h_step_hyp_48448 : deriv_sum_eq_lem_42 G W j ≠ 0 := by
    rw [h_step_hyp_34402, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => h_le_hyp_13556 (by rw [h, HahnSeries.coeff_zero])
  have h_coeff_mem_hyp_6 : (deriv_sum_eq_lem_42 G W j).coeff (deriv_sum_eq_lem_42 G W j).order ≠ 0 := fun h =>
    h_step_hyp_48448 (HahnSeries.coeff_order_eq_zero.mp h)
  have h_ne_hyp_196 : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero h_step_hyp_22660 h_step_hyp_48448
  have h_step_hyp_61434 : (P j).order = (deriv_sum_eq_lem_42 G W j).order := by
    rw [hPQ, HahnSeries.order_mul h_step_hyp_22660 h_step_hyp_48448, h_step_hyp_16956, zero_add]
  have h_mem_hyp_1110 : (P j).coeff (deriv_sum_eq_lem_42 G W j).order = σ.coeff 0 * (deriv_sum_eq_lem_42 G W j).coeff (deriv_sum_eq_lem_42 G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (deriv_sum_eq_lem_42 G W j)
    rw [h_step_hyp_16956, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_hyp_16956, ← hPQ] at this
    exact this
  have h_le_hyp_1738 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h_norm_hyp_26 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h_eq_hyp_3000 := (polynomial_rings_mem_of_norm_lem_8 h_cont_hyp_88 h_nat_deg_eq_hyp h_le_hyp_1738 h_norm_hyp_26).1
  have h_eq_hyp_5318 : ∀ k, deriv_sum_eq_lem_42 G W k ∈ coreArithmeticDef_76 := fun k => (polynomial_rings_mem_of_mvpoly_poly_lem_26 (pderiv k G) h_cont_hyp_88 h_le_hyp_1738 h_norm_hyp_26).1
  have h_step_hyp_1450 : ∀ k, P k ∈ coreArithmeticDef_76 := fun k => mul_mem (h_eq_hyp_3000 k) (pow_mem (h_cont_hyp_88 i) e)
  set CoreArithmeticNs2910 : ℂ → Fin 3 → ℂ := fun s k => abelianHeightsDef_36 (W k) s with h_step_hyp_34900
  have h_step_hyp_12902 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => abelianHeightsDef_36 (W k) t)
      (abelianHeightsDef_36 (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs1240.has_deriv_deriv_eq_of_norm_lem (h_cont_hyp_88 k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv CoreArithmeticNs2910 s = fun k => abelianHeightsDef_36 (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (h_step_hyp_12902 s hs hs1 k).differentiableAt]
    funext k; exact (h_step_hyp_12902 s hs hs1 k).deriv
  have h_diff_on_diff_hyp_22 : DifferentiableOn ℂ CoreArithmeticNs2910 {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (h_step_hyp_12902 s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have h_step_hyp_61846 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, deriv_sum_eq_lem_42 G (CoreArithmeticNs2910 s) k = abelianHeightsDef_36 (deriv_sum_eq_lem_42 G W k) s := by
    intro s hs hs1 k
    show aeval (CoreArithmeticNs2910 s) (pderiv k G) = abelianHeightsDef_36 (aeval W (pderiv k G)) s
    rw [(polynomial_rings_mem_of_mvpoly_poly_lem_26 (pderiv k G) h_cont_hyp_88 hs hs1).2]
    exact mvpoly_poly_eq_lem_18 _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (CoreArithmeticNs2910 s ⨯₃ deriv CoreArithmeticNs2910 s) k * CoreArithmeticNs2910 s i ^ e = abelianHeightsDef_36 (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (polynomial_rings_mem_of_norm_lem_8 h_cont_hyp_88 h_nat_deg_eq_hyp hs hs1).2]
    simp only [h_step_hyp_50862]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_234 (h_eq_hyp_3000 k) (pow_mem (h_cont_hyp_88 i) e) hs hs1, polynomial_rings_eq_of_norm_lem_2 (h_cont_hyp_88 i) e hs hs1]
  have h_step_hyp_38674 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (CoreArithmeticNs2910 s) G = 0 := by
    intro s hs hs1
    rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_26 G h_cont_hyp_88 hs hs1).2, h_eq_hyp_5290, polynomial_rings_eq_zero_lem_160]
  have h_step_hyp_2004 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (CoreArithmeticNs2910 s ⨯₃ deriv CoreArithmeticNs2910 s) k * CoreArithmeticNs2910 s i ^ (e + 3 - 3) * deriv_sum_eq_lem_42 G (CoreArithmeticNs2910 s) l =
        (CoreArithmeticNs2910 s ⨯₃ deriv CoreArithmeticNs2910 s) l * CoreArithmeticNs2910 s i ^ (e + 3 - 3) * deriv_sum_eq_lem_42 G (CoreArithmeticNs2910 s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, h_step_hyp_61846 s hs hs1, h_step_hyp_61846 s hs hs1,
      ← polynomial_rings_eq_of_mvpoly_poly_lem_234 (h_step_hyp_1450 k) (h_eq_hyp_5318 l) hs hs1, ← polynomial_rings_eq_of_mvpoly_poly_lem_234 (h_step_hyp_1450 l) (h_eq_hyp_5318 k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (CoreArithmeticNs2910 s ⨯₃ deriv CoreArithmeticNs2910 s) j * CoreArithmeticNs2910 s i ^ (e + 3 - 3) / deriv_sum_eq_lem_42 G (CoreArithmeticNs2910 s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have core_arithmetic_eq_lem_1284 := ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem (h_step_hyp_1450 j) (deriv_sum_eq_lem_42 G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (h_step_hyp_61434 ▸ hn))
    have polynomial_rings_eq_lem_2624 := ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem (h_eq_hyp_5318 j) (deriv_sum_eq_lem_42 G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := core_arithmetic_eq_lem_1284.div polynomial_rings_eq_lem_2624 h_coeff_mem_hyp_6
    rw [h_mem_hyp_1110, mul_div_cancel_right₀ _ h_coeff_mem_hyp_6] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, h_step_hyp_61846 s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have h_mem_hyp_78 : aeval W H' ∈ coreArithmeticDef_76 := (polynomial_rings_mem_of_mvpoly_poly_lem_26 H' h_cont_hyp_88 h_le_hyp_1738 h_norm_hyp_26).1
  have h_le_hyp_6318 : aeval W H ∈ coreArithmeticDef_76 := (polynomial_rings_mem_of_mvpoly_poly_lem_26 H h_cont_hyp_88 h_le_hyp_1738 h_norm_hyp_26).1
  have h_mem_hyp_3378 : DifferentiableOn ℂ (abelianHeightsDef_36 (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs1240.has_deriv_deriv_eq_of_norm_lem h_mem_hyp_78 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have infPlaceFinPlaceDiscrDef := norm_exists_lem_88 (polynomial_rings_eventually_lem_2 h_mem_hyp_78 h_ne_zero_hyp_956)
  have h_ne_zero_hyp_1328 : W i ≠ 0 := by
    simp only [h_eq_hyp_5796, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => h_log_height_eq_hyp_8 ?_
    rw [← (h_step_hyp_61424 i).1, h, HahnSeries.coeff_zero]
  have h_nonempty_hyp_16 : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ CoreArithmeticNs2910 s ≠ 0 := by
    obtain ⟨s, hs, hs1, h_step_hyp_13802⟩ := norm_exists_lem_88 (polynomial_rings_eventually_lem_2 (h_cont_hyp_88 i) h_ne_zero_hyp_1328)
    exact ⟨s, hs, hs1, fun h => h_step_hyp_13802 (congrFun h i)⟩
  have h_step_hyp_34878 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      abelianHeightsDef_36 y s * eval (CoreArithmeticNs2910 s) H' = abelianHeightsDef_36 z s * eval (CoreArithmeticNs2910 s) H := by
    intro s hs hs1
    rw [← (polynomial_rings_mem_of_mvpoly_poly_lem_26 H' h_cont_hyp_88 hs hs1).2, ← (polynomial_rings_mem_of_mvpoly_poly_lem_26 H h_cont_hyp_88 hs hs1).2,
      ← polynomial_rings_eq_of_mvpoly_poly_lem_234 hyc h_mem_hyp_78 hs hs1, ← polynomial_rings_eq_of_mvpoly_poly_lem_234 deriv_card_coeff_prop_lem h_le_hyp_6318 hs hs1, h_log_height_hyp_58]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      abelianHeightsDef_36 (aeval W H') s ≠ 0 → abelianHeightsDef_36 (aeval W H') t ≠ 0 →
      CoreArithmeticNs2910 s ≠ 0 → CoreArithmeticNs2910 t ≠ 0 → CoreArithmeticNs2910 s ⨯₃ CoreArithmeticNs2910 t = 0 → s = t := by
    intro s t hs h_le_hyp_4312 ht h_le_hyp_9176 h_step_hyp_8682 h_eq_hyp_7622 hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have core_arithmetic_eq_lem_1284 : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_lem_3160 hWs hst
    rw [(polynomial_rings_mem_of_mvpoly_poly_lem_26 H' h_cont_hyp_88 hs hs1).2] at h_step_hyp_8682
    rw [(polynomial_rings_mem_of_mvpoly_poly_lem_26 H' h_cont_hyp_88 ht core_arithmetic_eq_lem_1284).2] at h_eq_hyp_7622
    have e1 := h_step_hyp_34878 s hs hs1
    have e2 := h_step_hyp_34878 t ht core_arithmetic_eq_lem_1284
    have mvpoly_poly_supp_mem_lem_114 : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (CoreArithmeticNs2910 t) Q = τ ^ n * eval (CoreArithmeticNs2910 s) Q := by
      intro Q hQ
      rw [hτ, ← mvpoly_poly_eq_lem_18, ← mvpoly_poly_eq_lem_18,
        ConvexMeasureNs1032.CoreArithmeticNs2700.Homogeneous2.polynomial_rings_eq_of_mvpoly_poly_lem_662 hQ]
    rw [mvpoly_poly_supp_mem_lem_114 H' h_lt_hyp_1960, mvpoly_poly_supp_mem_lem_114 H hH] at e2
    rw [mvpoly_poly_supp_mem_lem_114 H' h_lt_hyp_1960] at h_eq_hyp_7622
    have h_ne_zero_hyp_266 : τ ^ n ≠ 0 := left_ne_zero_of_mul h_eq_hyp_7622
    have matrix_linear_eq_lem_9940 : abelianHeightsDef_36 y t * eval (CoreArithmeticNs2910 s) H' = abelianHeightsDef_36 z t * eval (CoreArithmeticNs2910 s) H := by
      apply mul_left_cancel₀ h_ne_zero_hyp_266
      linear_combination e2
    refine ConvexMeasureNs1032.CoreArithmeticNs2700.CombinatoricsGraphNs670.schemes_curves_eq_of_ideal_lem_188 hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs h_le_hyp_4312 ht h_le_hyp_9176 ?_
    apply mul_right_cancel₀ h_step_hyp_8682
    change abelianHeightsDef_36 y s * abelianHeightsDef_36 z t * _ = abelianHeightsDef_36 y t * abelianHeightsDef_36 z s * _
    linear_combination abelianHeightsDef_36 z t * e1 - abelianHeightsDef_36 z s * matrix_linear_eq_lem_9940
  have hb := ConvexMeasureNs1032.CoreArithmeticNs2700.ComplexAnalyticNs178.complex_analytic_prop_of_diff_on_diff_lem_2 (e + 3) hδ G hG h_le_hyp_6126 m hm h_log_height_hyp_54 CoreArithmeticNs2910 h_diff_on_diff_hyp_22
    h_step_hyp_38674 h_nonempty_hyp_16 i (σ.coeff 0) h_step_hyp_2004 j hlim (abelianHeightsDef_36 (aeval W H')) h_mem_hyp_3378 infPlaceFinPlaceDiscrDef hinj h_step_hyp_2292
  rw [h_le_hyp_11494, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have polynomial_rings_eq_lem_1442 : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have norm_le_lem_540 : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end Arithmetic2.MilnorWood.PolynomialRingsNs482
