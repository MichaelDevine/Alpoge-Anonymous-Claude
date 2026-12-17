module
public import Proofs.ZMod.ZmodFinsetCard11

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs305.AuxNs4125
open aux_sym_4249 aux_sym_1256 aux_sym_9833.Field

theorem aux_eq_lem_3493 {O : Type} [CommRing O] {D : Type} [Fintype D] {aux_sym_3147 v' q : ℕ} [NeZero aux_sym_3147] [NeZero v']
    [NeZero q] (hq : q = aux_sym_3147 * v') (b : Module.Basis D ℤ O) (x : aux_sym_8728 D q) :
    aux_sym_1850 b x = aux_sym_1850 b (zmodDef_18 aux_sym_3147 x) + (aux_sym_3147 : O) * aux_sym_1850 b (auxDef_9061 aux_sym_3147 v' x) := by
  classical
  simp only [aux_sym_1850, zmodDef_18, auxDef_9061, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / aux_sym_3147 < v' := by
    have h1 : (x c).val < aux_sym_3147 * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero aux_sym_3147)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % aux_sym_3147 : ℕ) : O) + (aux_sym_3147 : O) * (((x c).val / aux_sym_3147 : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end aux_sym_9833.Field.AuxNs305.AuxNs4125
