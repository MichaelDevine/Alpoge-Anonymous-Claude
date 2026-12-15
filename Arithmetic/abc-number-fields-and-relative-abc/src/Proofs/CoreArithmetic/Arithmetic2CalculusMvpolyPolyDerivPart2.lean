import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2

section

noncomputable section
namespace Arithmetic2
open WittSubspaceNs70

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem mvpoly_poly_deriv_exists_lem_52 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem matrix_det_eq_zero_lem_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_eq_lem (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_eq_lem_58 (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end Arithmetic2
