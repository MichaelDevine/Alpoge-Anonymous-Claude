import Proofs.NumberField.NumberFieldPlaceMvpoly38

noncomputable section
namespace aux_sym_5167.AuxNs1036
namespace AuxNs984

variable {F : Type} [Field F] {s r : ℕ}

theorem matrix_injective_lem_4 (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (matrixDef_226 x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, matrixDef_226, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem matrix_eq_lem_15 (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (matrixDef_226 x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, matrixDef_226, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end AuxNs984

open AuxNs984 in
theorem aux_lem_24076 : AuxNs984 := by
  intro aux_sym_2099 F _ _ k s r x V Φ S J _ hx hV h_step_51169 hns
  obtain ⟨C, L, hC, hmono, aux_sym_7917, hsum, h_step_39932⟩ := aux_sym_2099 F (Fin s ⊕ Fin r) s (matrixDef_226 x V) Φ S
    (matrix_injective_lem_4 x V hx hV) fun w => ⟨(h_step_51169 w).1, (h_step_51169 w).2.1, (h_step_51169 w).2.2.1⟩
  refine ⟨matrixDef_226 x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, aux_sym_7917, hsum, h_step_39932⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (h_step_51169 w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have h_step_55675 : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (matrixDef_226 x V * C) l a := funext (matrix_eq_lem_15 x V C a)
    rw [h_step_55675]
    exact (aux_sym_7917 l a).1 w
  · rw [matrix_eq_lem_15]
    exact ((aux_sym_7917 l a).2 w).trans (Real.exp_le_exp.mpr hle)

end aux_sym_5167.AuxNs1036
