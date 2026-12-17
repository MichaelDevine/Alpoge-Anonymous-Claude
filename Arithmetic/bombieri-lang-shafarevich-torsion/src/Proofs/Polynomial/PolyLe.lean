import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldValuationDerivation
set_option autoImplicit false

namespace AuxNs6005.AuxNs6554
attribute [local irreducible] AuxNs3482.aux_sym_8248
open AuxNs3482
theorem aux_le_lem_7944 (g : ℕ) : aux_sym_2926 g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.aux_decl_256 (aux_le_lem_4708 0 g)
  aux_decl_769 9 0 (Le.mul (Le.mul Le.aux_sym_373 (Le.mul (Le.mul a a) (Le.add a Le.aux_sym_373))) (Le.add (Le.pow (Le.add a Le.aux_sym_373) a) Le.aux_sym_373))
theorem aux_sym_10745 : auxDef_9092 := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, aux_sym_4257, aux_sym_9620⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, aux_sym_1252⟩ := aux_sym_216 f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (aux_sym_4257.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := aux_sym_1252 a m (mul_comm a _ ▸ (aux_sym_9620.up (Nat.le_mul_self g)).aux_sym_1573)
  exact ⟨p, q, t1.trans (aux_le_lem_7944 g), r1.trans (aux_le_lem_7944 g), r2, t2⟩
theorem aux_decl_305 : auxDef_9754 := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, aux_sym_1252⟩ := aux_sym_216 f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, aux_decl_548 (r1.trans (aux_le_lem_7944 g)), r2, fun γ m e e0 h => (aux_sym_1252 γ m (aux_sym_8711 f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (aux_sym_8743.aux_sym_5331 d1) d2 e0 h)).imp
    fun _ p => ⟨aux_decl_548 (p.1.trans (aux_le_lem_7944 g)), p.2⟩⟩
end AuxNs6005.AuxNs6554
