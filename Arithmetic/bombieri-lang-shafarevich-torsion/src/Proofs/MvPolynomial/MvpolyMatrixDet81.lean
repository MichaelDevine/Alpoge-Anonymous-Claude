module
public import Proofs.Convex.ConvexMvpolyPoly7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma complex_of_matrix_lem_15 (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma complex_eventually_mem_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ matrixComplexDef_18 g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ matrixComplexDef_18 g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have h_step_30459 : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((h_step_30459.comp continuous_fst).matrix_mulVec continuous_snd)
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
  have aux_sym_3246 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [aux_sym_3246] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (complex_of_matrix_lem_15 _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem aux_lem_13221 : auxDef_3872 := by
  intro h_step_3579 h_step_3627 h_step_7441 g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => matrixComplexDef_138 M τ c) = fun τ => mvpolyMatrixComplexDef_55 M 1 τ c :=
      funext fun τ => (h_step_3627 g M τ c).1
    rw [hconst]
    exact ⟨(h_step_3579 g M 1 c).1, (h_step_3579 g M 1 c).2.1⟩
  · let F : Option (auxDef_8359 g) × Option (auxDef_8359 g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (mvpolyMatrixComplexDef_55 M 1 τ (f st.1))
        fun p => mvpolyMatrixComplexDef_55 M (X p.1.1 * X p.1.2) τ (f st.1)
    have h_step_12403 : ∀ st, matrixComplexDerivDef_11 (F st) ∧ ContinuousOn (F st) (matrixComplexDef_18 g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(h_step_3579 g M 1 (f s)).1, (h_step_3579 g M 1 (f s)).2.1⟩
      · exact ⟨(h_step_3579 g M _ (f s)).1, (h_step_3579 g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := h_step_7441 g _ F h_step_12403 (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ matrixComplexDef_18 g,
        auxDef_8630 M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, auxDef_8630]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (h_step_3627 g M τ (f s)).1]
      · simp [F, mvPolynomialX, (h_step_3627 g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [complex_eventually_mem_of_matrix_lem hτ D] with t ht using heq _ ht

end aux_sym_5167.aux_sym_6953
