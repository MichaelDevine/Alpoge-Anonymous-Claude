module

public import Proofs.ZMod.ZmodFinsetCardLe6

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_10207.AuxNs3964.AuxNs6675.AuxNs4931
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem aux_eq_lem_9834 (b : Module.Basis D ℤ O) {n : ℕ} (x : aux_sym_8728 D n) (j : D) :
    b.repr (aux_sym_9833.Field.aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  unfold aux_sym_9833.Field.aux_sym_1850
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem aux_eq_lem_2846 (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : aux_sym_8728 D n) :
    zmodDef_268 b a (aux_sym_9833.Field.aux_sym_1850 b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [zmodDef_268, aux_eq_lem_9834]
  push_cast
  rfl

theorem aux_le_lem_1090 (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : aux_sym_8728 D s) : finsetDef_86 b (aux_sym_9833.Field.aux_sym_1850 b x) ≤ s := by
  unfold finsetDef_86
  refine Finset.sup_le fun k _ => ?_
  rw [aux_eq_lem_9834, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end aux_sym_10207.AuxNs3964.AuxNs6675.AuxNs4931

end
