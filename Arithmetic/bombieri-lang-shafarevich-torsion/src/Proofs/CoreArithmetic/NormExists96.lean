import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.MatrixLinearNs992MatrixLinearEq
set_option autoImplicit false

open Metric Filter Topology in
theorem ProjectiveVarieties.norm_exists_lem_96 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred → ProjectiveVarieties.IsEuclidEqPred := by
  intro absSumDef_22 N n d a b J c R θ G m MatrixLinearNs1918 f
  obtain ⟨e, he, e1⟩ : ∃ e : Fin 1 → ℂ, (fun _ => 1) = e ∧ ‖e‖ = 1 := ⟨_, rfl, (pi_norm_const (1 : ℂ)).trans norm_one⟩
  have v : ∀ y, ProjectiveVarieties.convex_measure_eq_lem_7024 d θ G y = ‖ProjectiveVarieties.mvpolyPolyDef_720 d θ G y e‖ ^ 2 := fun y => (ProjectiveVarieties.MatrixLinearNs992.mvpoly_poly_eq_lem _).trans (congrArg (fun u => ‖ProjectiveVarieties.mvpolyPolyDef_720 d θ G y u‖ ^ 2)
    ((funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same]).trans he))
  have mt : ∀ t ∈ ball (0 : ℂ) R, t • e ∈ ball (0 : Fin 1 → ℂ) R := fun t h => by rwa [mem_ball_zero_iff, norm_smul, e1, mul_one, ← mem_ball_zero_iff]
  have matrix_linear_le_lem_368 : ContinuousOn (fun t : ℂ => ProjectiveVarieties.convex_measure_eq_lem_7024 d θ G (t • e)) (ball 0 R) :=
    (Complex.continuous_re.comp_continuousOn ((m.cont 1 _ G f e e).comp (continuous_id.smul continuous_const).continuousOn mt)).congr fun t _ =>
      (v _).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have q := absSumDef_22 (fun t => ProjectiveVarieties.convex_measure_eq_lem_7024 d θ G (t • e)) 0 R c m.pos matrix_linear_le_lem_368 (fun t h p => by
    obtain ⟨g, C, g1, g2, coreArithmeticDef_2204⟩ := m.support 1 _ G f _ (mt t h) p e
    have s : Tendsto (fun s : ℂ => s - t) (𝓝 t) (𝓝 0) := (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
    refine ⟨fun s => g (s - t), C, g1.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t), ?_, (s.eventually coreArithmeticDef_2204).mono fun z k => ?_⟩
    · simpa only [sub_self, zero_smul, add_zero] using g2
    · simpa only [sub_zero, ← add_smul, add_sub_cancel, ← v] using k) 0 (mem_ball_self MatrixLinearNs1918)
  simp only [zero_smul, v, sub_zero, norm_zero, zero_pow two_ne_zero] at q
  rw [he]
  refine q.trans_eq ?_
  rw [sq (R ^ 2), mul_div_mul_right _ _ (pow_pos MatrixLinearNs1918 2).ne']
