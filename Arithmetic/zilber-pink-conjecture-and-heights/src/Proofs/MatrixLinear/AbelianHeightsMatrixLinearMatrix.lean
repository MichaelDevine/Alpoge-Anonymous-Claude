module
public import Proofs.MatrixLinear.AbelianHeightsMatrixAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma matrix_linear_prop_of_matrix_lem_32 (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma matrix_linear_mem_of_matrix_lem_46 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ matrixAbsDef g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ matrixAbsDef g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have h_step_hyp_34548 : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((h_step_hyp_34548.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      ∀ᶠ p : ℂ × (Fin g → ℝ) in 𝓝 ((0 : ℂ), x), 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < x ⬝ᵥ (A 0 *ᵥ x) := by
      have := (show ((τ + τᵀ).map Complex.im).PosDef from hτ).dotProduct_mulVec_pos hx0
      simpa [hA] using this
    exact (isOpen_lt continuous_const hQ).mem_nhds h0
  have core_arithmetic_eq_lem_7230 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [core_arithmetic_eq_lem_7230] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (matrix_linear_prop_of_matrix_lem_32 _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem matrix_linear_eq_lem_5558 : IsMatrixLinearEqPred480 := by
  intro h_step_hyp_4060 h_step_hyp_4118 h_step_hyp_8452 g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => matrixDef_668 M τ c) = fun τ => mvpolyPolyDef_1416 M 1 τ c :=
      funext fun τ => (h_step_hyp_4118 g M τ c).1
    rw [hconst]
    exact ⟨(h_step_hyp_4060 g M 1 c).1, (h_step_hyp_4060 g M 1 c).2.1⟩
  · let F : Option (matrixDef_580 g) × Option (matrixDef_580 g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (mvpolyPolyDef_1416 M 1 τ (f st.1))
        fun p => mvpolyPolyDef_1416 M (X p.1.1 * X p.1.2) τ (f st.1)
    have h_step_hyp_14062 : ∀ st, IsDiffMatrixMatrixMemPred (F st) ∧ ContinuousOn (F st) (matrixAbsDef g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(h_step_hyp_4060 g M 1 (f s)).1, (h_step_hyp_4060 g M 1 (f s)).2.1⟩
      · exact ⟨(h_step_hyp_4060 g M _ (f s)).1, (h_step_hyp_4060 g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := h_step_hyp_8452 g _ F h_step_hyp_14062 (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ matrixAbsDef g,
        matrixDetMatrixDef_8 M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, matrixDetMatrixDef_8]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (h_step_hyp_4118 g M τ (f s)).1]
      · simp [F, mvPolynomialX, (h_step_hyp_4118 g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [matrix_linear_mem_of_matrix_lem_46 hτ D] with t ht using heq _ ht

end Arithmetic2.AbelianHeights
