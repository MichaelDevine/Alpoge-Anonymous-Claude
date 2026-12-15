import Proofs.MatrixLinear.MatrixLinearNs718
import Proofs.MatrixLinear.MatrixLinearNs950MatrixLinearEq
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718

theorem polynomial_rings_prop_of_matrix_det_lem_6 : IsDetExistsPred26 := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC matrix_eq_zero_lem_168
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * matrix_linear_eq_lem_128 D h) / matrix_linear_eq_lem_128 D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * matrix_linear_eq_lem_128 D h) / matrix_linear_eq_lem_128 D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff matrix_eq_zero_lem_168]
    exact MatrixLinearNs950.matrix_det_prod_eq_lem_24 hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨MatrixLinearNs950.sum_prod_eq_lem_152 hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ matrix_eq_zero_lem_168]⟩

end MatrixLinearNs2160.MatrixLinearNs718
