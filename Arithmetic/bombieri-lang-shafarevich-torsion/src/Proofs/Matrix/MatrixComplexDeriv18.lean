import Proofs.Matrix.MatrixComplexDerivEq8
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701
open aux_sym_4884 in
theorem aux_lem_21264 : AuxStruct12 → auxDef_5323 := fun _ n r X Y π hp => by
  have aux_sym_6106 : ∀ y, aux_sym_5976 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.aux_sym_6106
  refine ⟨fun c => ⟨⟨_, aux_lem_32716 π c⟩, fun c' h hc => ⟨aux_sym_5811 aux_sym_6106 h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => aux_sym_7739 fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(aux_eq_lem_12503 aux_sym_6106 h hc hy).1, (aux_eq_lem_12503 aux_sym_6106 h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : aux_sym_5976 π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.aux_sym_208.2 fun i => (hl i).2.1
    refine ⟨aux_sym_5811 aux_sym_6106 h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : auxDef_3530 (fun y => aux_sym_7739 fun i => ν (π y i)) c' (c' x) = aux_sym_7739 fun i => auxDef_3530 ν (c i) (c i (π x i)) := by
      unfold auxDef_3530
      rw [(aux_eq_lem_12503 aux_sym_6106 h hc hx).1, (aux_eq_lem_12503 aux_sym_6106 h hc hx).2, c'.left_inv hx, aux_eq_lem_11577, aux_eq_lem_11577]
      exact congrArg aux_sym_7739 (funext fun i => by rw [(c i).left_inv (h.aux_sym_208.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨aux_lem_16189 fun i => (q i).1, ?_⟩
    have f := (deriv_lem_38 (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg aux_sym_19 f).symm
    rw [aux_eq_lem_9468, aux_eq_lem_9468, funext fun i => (q i).2]
  · rw [hp.g, hp.g, aux_eq_lem_9468, aux_eq_lem_305, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [aux_eq_lem_333]; exact ha _ _
end aux_sym_7646.aux_sym_8701
