import Proofs.Matrix.MatrixSubmoduleLinIndep19
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace aux_sym_6671.N.MatrixComplexNs6
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 NormedSpace aux_sym_6671.L
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem aux_sym_5695 (A : aux_sym_5046 n ℝ) : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℝ) • A ^ k) (exp A) := exp_series_hasSum_exp' (𝕂 := ℝ) A
theorem exp_lem_8 (A : aux_sym_5046 n ℝ) (v : aux_sym_3583 n ℝ) : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℝ) • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  have := (aux_sym_5695 A).map (mulVec.addMonoidHomLeft v) (continuous_id.matrix_mulVec continuous_const)
  simp only [← smul_mulVec]
  exact this
theorem aux_decl_296 (D : AuxStruct54) : Continuous (ad D.L ℝ) := (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional

theorem aux_lem_21744 : submoduleContinuousExpDef := by
  refine ⟨fun n A => ⟨fun c v h => ?_, fun S h v aux_sym_6589 => ?_, exp_eq_lem_88 A⟩, fun D => ⟨?_, fun Z h => ?_⟩⟩
  · have e : ∀ k : ℕ, A ^ k *ᵥ v = c ^ k • v := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
    refine (exp_lem_8 A v).unique ?_
    rw [Real.exp_eq_exp_ℝ]
    simpa only [e, smul_assoc] using (exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const v
  · refine S.closed_of_finiteDimensional.mem_of_tendsto (exp_lem_8 A v).tendsto_sum_nat
      (.of_forall fun m => sum_mem fun k _ => S.smul_mem _ ?_)
    induction k with
    | zero => simpa using aux_sym_6589
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact h _ (ih (Finset.mem_range.2 (by simp at *; omega)))
  · exact (exp_continuous (𝔸 := aux_sym_5046 D.n ℝ)).comp (aux_decl_296 D)
  · rw [(aux_sym_5695 _).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun k hk => by
      rw [pow_eq_zero_of_le (by simpa using hk) h, smul_zero]), e2, complex_eq_lem_106]
    ext i j
    simp [Finset.sum_range_succ, pow_two, Matrix.mul_apply, one_apply, apply_ite]

theorem aux_sym_6532 : auxDef_8225 := by
  intro D K hK cp
  have := aux_decl_296 D
  obtain ⟨c, c0, h⟩ := (cp.prod (isCompact_sphere (0 : aux_sym_3583 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.aux_sym_6532 p.1 *ᵥ p.2) (continuous_snd.dotProduct (((continuous_const.matrix_mul (continuous_const.add
      (((this.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg).matrix_mulVec continuous_snd)).continuousOn (a := 0)
    fun p hp => (connectedComponentIn_subset _ _ (hK hp.1)).2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨_, hp.2⟩)
  refine ⟨c, c0, fun x hx v => ?_⟩
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  have n0 := norm_pos_iff.2 v0
  have := h (x, ‖v‖⁻¹ • v) ⟨hx, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm v0)⟩
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, ← mul_inv, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at this
  rwa [pow_two]

end aux_sym_6671.N.MatrixComplexNs6
