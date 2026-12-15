import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology Complex

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open CoreArithmeticNs52 LinearRecurrenceNs140

theorem core_arithmetic_eq_lem_13600 : IsCoreArithmeticEqPred930 := by
  intro core_arithmetic_eq_lem_7248 h_step_hyp_21286 h_step_hyp_56292 h_step_hyp_26662 h_step_hyp_55638 h_step_hyp_3648 h_eq_hyp_9768 h_step_hyp_26684 k d n Q A Ω v hR u₀ h_ne_zero_hyp_810
  obtain ⟨η, L, a, β, h_eq_hyp_4572⟩ := h_step_hyp_55638 k (d + 2) n u₀ Q.pos
  obtain ⟨O₁, h_step_hyp_29690, hcols⟩ := h_eq_hyp_9768 k d n Q _ L a β h_eq_hyp_4572
  obtain ⟨O₂, h_step_hyp_32062, hclosed⟩ := h_step_hyp_26684 k d n Q _ L a β h_eq_hyp_4572
  have mvpoly_poly_supp_mem_lem_114 : Continuous fun w : ℂ × LinearRecurrenceNs90 k (d + 2) n => w.2.tensorLiouvilleDef_6 w.1 :=
    continuousOn_univ.1 (h_step_hyp_21286 k (d + 2) n).1.continuousOn
  have h_le_hyp_5262 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (u₀.tensorLiouvilleDef_6 (exp (η * I))).PolynomialRingsNs74 :=
    (((h_step_hyp_21286 k (d + 2) n).2 u₀ _).2.2.1 h_le_hyp_5262).1.2 h_ne_zero_hyp_810
  refine ⟨(fun u : LinearRecurrenceNs90 k (d + 2) n => u.tensorLiouvilleDef_6 (exp (η * I))) ⁻¹' (O₁ ∩ O₂), ?_, ?_⟩
  · exact ((mvpoly_poly_supp_mem_lem_114.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds
      (inter_mem h_step_hyp_29690 h_step_hyp_32062)
  intro x g hx0 h_eq_hyp_5250 h_eq_hyp_1346
  obtain ⟨γ, hγ, hπ, h_step_hyp_56298⟩ := h_eq_hyp_1346
  have h_ideal_hyp_106 : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact h_ideal_hyp_106.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, h_step_hyp_56298, A.principal.inv]
  let H : ℝ × ℝ → ConvexMeasureNs1206 k (d + 2) n := fun p =>
    ⟨(x p.1).1.tensorLiouvilleDef_6 (exp (η * p.2 * I)),
      (((h_step_hyp_21286 k (d + 2) n).2 (x p.1).1 _).2.2.1 (exp_ne_zero _)).2.1.2 (x p.1).2⟩
  have h_ne_zero_hyp_124 : Continuous H := by
    refine Continuous.subtype_mk (mvpoly_poly_supp_mem_lem_114.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have h_ne_zero_hyp_280 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((h_step_hyp_21286 k (d + 2) n).2 (x θ).1 1).1
  have h_step_hyp_3160 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → ConvexMeasureNs1206 k (d + 2) n := fun θ => H (θ, 1)
  have h_step_hyp_30546 : Continuous x' := h_ne_zero_hyp_124.comp (Continuous.prodMk continuous_id continuous_const)
  have h_step_hyp_49042 : ∀ θ, (x' θ).1 = (x θ).1.tensorLiouvilleDef_6 (exp (η * I)) := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have h_eq_hyp_7022 : IsContExistsPred A x' g :=
    (core_arithmetic_eq_lem_7248.val_fld_586 (ConvexMeasureNs1206 k (d + 2) n) A g).2 H h_ne_zero_hyp_124 h_step_hyp_3160 (h_ne_zero_hyp_280 ▸ ⟨γ, hγ, hπ, h_step_hyp_56298⟩)
  have h_log_height_le_hyp_4 : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := h_ne_zero_hyp_124.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun h_ne_zero_hyp_280 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O₁ ∩ O₂ := fun θ => by rw [h_step_hyp_49042]; exact h_eq_hyp_5250 θ
  have h_cont_hyp_260 : Continuous (Q.all ∘ x') := (h_step_hyp_56292 k d n Q).1.comp h_step_hyp_30546
  obtain ⟨φ, hφ⟩ := ((core_arithmetic_eq_lem_7248.val_fld_3700 _ _ Q.R'.K Q.R'.cocycle).1 _ h_cont_hyp_260).1.exists
  rw [(hR.2 x' φ g h_step_hyp_30546 h_log_height_le_hyp_4 hφ h_eq_hyp_7022).1]
  obtain ⟨col, h_le_hyp_146⟩ := (hcols (x' 0) (hmem 0).1).1
  have hfix := h_step_hyp_3648 _ Q.R' (Q.all ∘ x') L a col φ h_eq_hyp_4572.1.1 h_cont_hyp_260
    (fun θ => (hcols (x' θ) (hmem θ).1).1) h_le_hyp_146 hφ
  have h_step_hyp_55576 : CoreArithmeticNs3616 φ (Q.ε' (x' 0)) (Q.ε' (x' 0)) := by
    have h := (h_step_hyp_26662 k d n Q).2 x' φ h_step_hyp_30546 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := h_step_hyp_3160 1
    rwa [h2] at h
  exact core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.flat (d + n) (Fin k) (Q.ε' (x' 0)) φ col h_step_hyp_55576 fun i =>
    ⟨(hfix (col i)).2, fun w => (hclosed (x' 0) (hmem 0).2 col h_le_hyp_146).1 hnorm i w⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
