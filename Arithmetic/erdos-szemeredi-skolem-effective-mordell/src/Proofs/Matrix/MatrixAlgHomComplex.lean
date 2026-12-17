import Proofs.Matrix.MatrixRingHomAlgHomEq5

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_9917 aux_sym_4240 Matrix AuxNs4304 AuxNs2637

theorem aux_lem_22018 : matrixAlgHomComplexDef_3 := by
  intro _ g Ω c ε θ aux_sym_5355
  refine ⟨aux_sym_5355.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : aux_sym_9092 (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := complex_ne_zero_lem_57 (M := M) aux_sym_5355.sg (aux_sym_152 a)
  have val (b) : aux_sym_317 M Ω (aux_sym_152 ((M : ℚ)⁻¹ • a)) b = c * algebraMap aux_sym_7787 ℂ (aux_sym_10744 M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← aux_sym_4814.aux_eq_lem_11672, aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, aux_sym_5355.ex, aux_sym_5355.aux_sym_5344, mul_left_comm]
  have sc : (M : ℝ) • aux_sym_152 ((M : ℚ)⁻¹ • a) = aux_sym_152 a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [aux_sym_152] <;> field_simp
  choose r hr using fun b : aux_sym_6119 (Fin g) M => aux_eq_lem_4191 b
  refine ⟨fun b => ε (r b) * aux_sym_10744 M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have aux_sym_2167 : aux_sym_296 M Ω (aux_sym_152 a) b = aux_sym_317 M Ω (aux_sym_152 ((M : ℚ)⁻¹ • a)) b := by
    rw [aux_eq_lem_13289 aux_sym_5355.sg, ← sc]
    rfl
  rw [← eq_of_matrix_complex_lem_215, hκ, aux_sym_2167, val, hr, ← aux_sym_5355.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end aux_sym_5167.aux_sym_6953.Dual
