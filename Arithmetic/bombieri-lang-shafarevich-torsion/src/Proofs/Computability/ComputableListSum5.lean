import Proofs.NumberField.NumberFieldFinrankList

namespace AuxNs4304.AuxNs237

open AuxNs5712 AuxNs5799 AuxNs4254
open private computable_lem_799 from Proofs.Matrix.MatrixSubringNorm

attribute [local irreducible] Computable

attribute [local fun_prop] computable_lem_507 computable_lem_25 computable_lem_555
  computable_lem_600 computable_lem_475 computable_lem_154 computable_lem_799

@[fun_prop] theorem computable_lem_480 : Computable sumDef_48 :=
  AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd))

@[fun_prop] theorem computable_lem_510 : Computable auxDef_6014 := by
  unfold auxDef_6014
  fun_prop

@[fun_prop] theorem computable_lem_186 : Computable auxDef_5965 := by
  unfold auxDef_5965
  fun_prop

@[fun_prop] theorem computable_lem_623 : Computable auxDef_743 := by
  unfold auxDef_743
  fun_prop

@[fun_prop] theorem computable_lem_61 : Computable auxDef_3089 := by
  unfold auxDef_3089
  fun_prop

@[fun_prop] theorem computable_lem_29 : Computable auxDef_2851 := by
  unfold auxDef_2851
  fun_prop

@[fun_prop] theorem computable_lem_621 : Computable auxDef_2535 := by
  unfold auxDef_2535
  fun_prop

@[fun_prop] theorem computable_lem_98 : Computable aux_decl_505 := by
  unfold aux_decl_505
  fun_prop

@[fun_prop] theorem computable_lem_113 : Computable aux_sym_8016 := by
  unfold aux_sym_8016
  fun_prop

@[fun_prop] theorem computable_lem_43 : Computable auxDef_1604 := by
  unfold auxDef_1604
  fun_prop

@[fun_prop] theorem computable_lem_81 : Computable auxDef_10994 := by
  unfold auxDef_10994
  fun_prop

@[fun_prop] theorem computable_lem_794 : Computable auxDef_2691 := by
  unfold auxDef_2691
  fun_prop

@[fun_prop] theorem computable_lem_716 : Computable auxDef_8678 := by
  unfold auxDef_8678
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_lem_607 : Computable fun a => auxDef_12525 (b a) (S a) := by
  unfold auxDef_12525
  fun_prop

@[fun_prop] theorem computable_lem_256 : Computable fun a => auxDef_1742 (b a) (S a) := by
  unfold auxDef_1742
  fun_prop

@[fun_prop] theorem computable_lem_528 : Computable fun a => aux_decl_888 (b a) (S a) := by
  unfold aux_decl_888
  fun_prop

@[fun_prop] theorem computable_lem_536 : Computable fun a => auxDef_9565 (b a) (S a) := by
  unfold auxDef_9565
  fun_prop

@[fun_prop] theorem computable_lem_102 : Computable fun a => auxDef_9525 (b a) (S a) := by
  unfold auxDef_9525 auxDef_3869
  fun_prop

@[fun_prop] theorem computable_lem_49 (hk : Computable k) : Computable fun a => auxDef_3945 (b a) (S a) (k a) := by
  unfold auxDef_3945 auxDef_8602
  fun_prop

@[fun_prop] theorem computable_lem_419 (hk : Computable k) : Computable fun a => listSumDef_2 (b a) (S a) (k a) := by
  simp only [listSumDef_2, ← sumDef_48.eq_1]
  fun_prop

@[fun_prop] theorem computable_lem_196 (hk : Computable k) :
    Computable fun a => sumDef_70 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [sumDef_70, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_lem_20 : Computable fun a => auxDef_5756 (b a) (n a) (S a) := by
  simp only [auxDef_5756]
  fun_prop

@[fun_prop] theorem computable_lem_687 (hk : Computable k) :
    Computable fun a => auxDef_6211 (b a) (n a) (k a) (S a) := by
  unfold auxDef_6211
  fun_prop

@[fun_prop] theorem computable_lem_765 (hk : Computable k) :
    Computable fun a => auxDef_5032 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + aux_sym_8016 B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (auxDef_5311 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => auxDef_3945 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [auxDef_5032] using u.comp (AuxNs1944.aux_sym_7783.add (AuxNs1944.aux_sym_7783.add (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_lem_623.comp (AuxNs1944.aux_sym_7783.add hb hk))))) w)

theorem computable_lem_882 : Computable fun a => auxDef_12437 (b a) (n a) (S a) := by
  unfold auxDef_12437
  fun_prop

theorem computable_lem_686 : Computable fun a => auxDef_13821 (b a) (n a) (S a) := by
  have k := AuxNs1944.aux_sym_7783.aux_decl_18 (computable_lem_102 hb hS)
  have l := computable_lem_536 hb k
  have B := computable_lem_765 hb hS hn l
  have D := AuxNs1944.aux_sym_7783.add (AuxNs1944.aux_sym_7783.add (computable_lem_687 hb B hn k)
    (AuxNs1944.aux_sym_7783.mul (AuxNs1944.aux_sym_7783.mul hn B) (AuxNs1944.aux_sym_7783.mul (.const 2) (AuxNs1944.aux_sym_7783.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [auxDef_13821] using
    AuxNs1944.aux_sym_7783.add (u.comp (AuxNs1944.aux_sym_7783.pow (.const 3) (AuxNs1944.aux_sym_7783.mul D D))) (AuxNs1944.aux_sym_7783.add (AuxNs1944.aux_sym_7783.add k D) D)

theorem computable_lem_44 : Computable fun a => auxDef_137 (b a) (n a) (S a) := by
  unfold auxDef_137
  fun_prop

end AuxNs4304.AuxNs237
