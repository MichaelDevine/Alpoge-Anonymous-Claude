import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_10314.aux_sym_5701
variable [Sc] {S : AuxStruct232} {i n : ℕ} {a : ℝ}
instance h_step_4385 {b : ℕ → ℝ} [aux_sym_5701 S (aux_sym_4373 b fun X => X * n) i] : aux_sym_5701 S (aux_sym_4373 b (HMul.hMul n)) i := aux_lem_27162 (v := fun X => X * n) fun X => (mul_comm n X).le
instance h_step_47200 {b : ℕ → ℝ} [aux_sym_5701 S (aux_sym_4373 b fun X => X + n) i] : aux_sym_5701 S (aux_sym_4373 b (HAdd.hAdd n)) i := aux_lem_27162 (v := fun X => X + n) fun X => (add_comm n X).le
instance h_step_3529 {b : ℝ → ℝ} [aux_sym_5701 S (aux_sym_123 b fun X => X * a) i] : aux_sym_5701 S (aux_sym_123 b (HMul.hMul a)) i := aux_lem_26863 (g := fun X => X * a) fun X => mul_comm a X
instance h_step_10944 {b : ℝ → ℝ} [aux_sym_5701 S (aux_sym_123 b fun X => X + a) i] : aux_sym_5701 S (aux_sym_123 b (HAdd.hAdd a)) i := aux_lem_26863 (g := fun X => X + a) fun X => add_comm a X
end aux_sym_4729.aux_sym_10314.aux_sym_5701
