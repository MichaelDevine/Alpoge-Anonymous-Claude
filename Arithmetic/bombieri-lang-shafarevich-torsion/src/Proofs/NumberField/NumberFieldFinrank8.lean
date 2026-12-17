import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe
import Proofs.NumberField.NumberFieldMatrixSubmoduleLe
set_option autoImplicit false

namespace aux_sym_7646.E
open NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037

theorem aux_lem_8471 : AuxStruct3 → AuxStruct338 → numberFieldFinrankIdealDef_21 → numberFieldFinrankDef_21 := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.fld_1204 id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g aux_sym_1531 hg => ?_⟩
  have d := MeasureIntermediateFieldNs2.aux_decl_247 K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast aux_sym_1531
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos aux_sym_1531)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ aux_sym_2926 c r x := (zero_le_one.trans d).trans (e.aux_sym_9467 c 0 r 0 0 x 0 r1 d).1
  have aux_sym_4684 := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := NumberFieldMatrixNs2.aux_decl_21 o.aux_sym_10284 g aux_sym_1531 (AuxNs211 ((D ^ 2 : ℕ) * aux_sym_2926 c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.aux_sym_9467 c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.aux_sym_9467 (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.aux_sym_9467 0 0 r 0 2 (D * x) 0 r1 aux_sym_4684
  have aux_sym_5336 : (D : ℝ) ^ 2 ≤ aux_sym_2926 (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have aux_sym_5555 := (e.aux_sym_9467 c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul aux_sym_5336 aux_sym_5555 p ((sq_nonneg _).trans aux_sym_5336)).trans ((e.aux_sym_9467 (0 + 2) c r 0 0 (D * x) 0 r1 aux_sym_4684).2.2.2.1.trans
    ((e.aux_sym_9467 (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 aux_sym_4684).2.2.1 (by omega) le_rfl le_rfl))

end aux_sym_7646.E
