import Proofs.NumberField.NumberFieldCard4

section

noncomputable section
namespace aux_sym_5167
open aux_sym_349

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem aux_sym_10502 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem aux_sym_828 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem aux_lem_67 (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem aux_sym_435 (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end aux_sym_5167
