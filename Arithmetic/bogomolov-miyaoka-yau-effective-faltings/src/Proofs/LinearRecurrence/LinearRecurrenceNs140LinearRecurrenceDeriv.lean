import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.LinearRecurrence.LinearRecurrenceNs144NatDegLt
import Proofs.CoreArithmetic.CoreArithmeticNs1840CoreArithmeticSum
import Proofs.LinearRecurrence.LinearRecurrenceNs28CoreArithmeticSum
import Proofs.LinearRecurrence.LinearRecurrenceNs112NatDegEq

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open LinearRecurrenceNs144 CoreArithmeticNs1840 LinearRecurrenceNs28 LinearRecurrenceNs112

variable {k d : ℕ}

private theorem linear_recurrence_prop_of_deriv_sum_lem (u : Plane k d) (T Y : ℂ) : (derivative (u.F T)).eval Y =
    k * Y ^ (k - 1) + ∑ p : CoreArithmeticNs30 k, u.1 p * T ^ (p.1.1 : ℕ) * ((p.1.2 : ℕ) * Y ^ ((p.1.2 : ℕ) - 1)) := by
  have h0 : ∀ n : ℕ, derivative (C T ^ n) = 0 := fun n => by rw [← C_pow, derivative_C]
  simp [Plane.F, derivative_X_pow, eval_finsetSum, mul_assoc, h0]

private theorem separable_abs_eq_lem (hk : 0 < k) :
    IsCoveringMapOn (fun z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable} := by
  apply (core_arithmetic_eq_of_closed_lem_6 hk).isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w _
    have coeff_ne_zero_of_val_lem : w.1.F w.2 ≠ 0 := (nat_deg_lt_lem_42 hk w.1 w.2).1.ne_zero
    refine Set.Finite.of_finite_image (f := fun z => z.1.2) ((Polynomial.finite_setOfPred_isRoot coeff_ne_zero_of_val_lem).subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hz
      have := z.2
      rw [hz] at this
      exact this
    · intro z hz z' hz' h
      simp only [mem_preimage, mem_singleton_iff] at hz hz'
      exact Subtype.ext (Prod.ext (hz.trans hz'.symm) h)
  · rintro ⟨⟨w₀, Y₀⟩, hr⟩ hw
    obtain ⟨S, V, g, hS, hV, h_step_hyp_48054, h_step_hyp_41798, hg, -, hgV, huniq⟩ := cont_eventually_of_separable_lem hw hr
    classical
    refine ⟨{ toFun := fun z => z.1.1
              invFun := fun w => if h : w ∈ V then ⟨(w, g w), (hgV w h).2⟩ else ⟨(w₀, Y₀), hr⟩
              source := {z | z.1 ∈ S}
              target := V
              map_source' := fun z hz => (huniq z.1 hz z.2).1
              map_target' := fun w hw => by simp [hw, (hgV w hw).1]
              left_inv' := fun z hz => by
                obtain ⟨h1, h2⟩ := huniq z.1 hz z.2
                apply Subtype.ext
                simp [h1, h2]
              right_inv' := fun w hw => by simp [hw]
              open_source := hS.preimage continuous_subtype_val
              open_target := hV
              continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
              continuousOn_invFun := ?_ }, h_step_hyp_48054, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    apply Topology.IsInducing.subtypeVal.continuous_iff.2
    refine (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.1 hg)).congr fun w => ?_
    simp [Set.domRestrict]
    rfl

private theorem cont_deriv_separable_eq_lem (hk : 0 < k) : IsOpen {w : Plane k d × ℂ | (w.1.F w.2).Separable} := by
  have hcont : Continuous fun z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} =>
      (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 := by
    simp only [linear_recurrence_prop_of_deriv_sum_lem]
    fun_prop
  have hC := core_arithmetic_eq_of_closed_lem_6 (d := d) hk {z | (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 = 0}
    (isClosed_eq hcont continuous_const)
  convert hC.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Subtype.exists, exists_prop]
  rw [← not_iff_not, not_not, deriv_separable_iff_lem]
  constructor
  · rintro ⟨Y, h1, h2⟩
    exact ⟨(w, Y), h1, h2, rfl⟩
  · rintro ⟨z, h1, h2, rfl⟩
    exact ⟨z.2, h1, h2⟩

theorem linear_recurrence_eq_lem_308 : IsCoreArithmeticEqPred1686 := by
  intro _ convexMeasureDef_844 k d hk
  obtain ⟨ρ, W, hρ, -, hinf⟩ := convexMeasureDef_844 k d hk
  have hopen := cont_deriv_separable_eq_lem (d := d) hk
  refine ⟨separable_abs_eq_lem hk, hopen, fun u => ⟨nat_deg_lt_lem_42 hk u, ?_, ?_, ?_, ?_⟩⟩
  · refine separable_abs_not_lem hk u ⟨((|ρ u| + 1 : ℝ) : ℂ) ^ k, (hinf u _ ?_).2.1⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self (ρ u)]
  · set R := max (ρ u + 1) 1
    refine ⟨R ^ k, ?_⟩
    filter_upwards [hρ.continuousAt.eventually (gt_mem_nhds (lt_add_one (ρ u)))] with u' hu' T hT
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq T hk
    refine (hinf u' t ?_).2.1
    rw [norm_pow] at hT
    have : R < ‖t‖ := lt_of_pow_lt_pow_left₀ k (norm_nonneg t) hT
    linarith [le_max_left (ρ u + 1) 1]
  · exact fun β hβ => linear_recurrence_prop_of_separable_abs_lem hk (separable_abs_eq_lem hk) hopen u β hβ
  · intro O Y hO hY h_mem_hyp_2010 T₀ hT₀
    obtain ⟨-, hs, hr⟩ := h_mem_hyp_2010 T₀ hT₀
    obtain ⟨S, V, g, hS, -, h_step_hyp_48054, -, -, hgd, -, huniq⟩ := cont_eventually_of_separable_lem (w₀ := (u, T₀)) hs hr
    have h_exists_hyp_348 : ContinuousAt Y T₀ := hY.continuousAt (hO.mem_nhds hT₀)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ T in 𝓝 T₀, ((u, T), Y T) ∈ S :=
      (continuousAt_const.prodMk continuousAt_id |>.prodMk h_exists_hyp_348).eventually (hS.mem_nhds h_step_hyp_48054)
    have heq : (fun T => g (u, T)) =ᶠ[𝓝 T₀] Y := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hO.mem_nhds hT₀] with T h1 h2
      exact (huniq _ h1 (h_mem_hyp_2010 T h2).2.2).2
    have hd : DifferentiableAt ℂ (fun T => g (u, T)) T₀ :=
      hgd.comp T₀ (differentiableAt_const _ |>.prodMk differentiableAt_id)
    exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
