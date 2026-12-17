import Proofs.NumberField.NumberFieldMvpolyFinrank139
import Proofs.Scheme.SchemeNumberFieldMvpoly9
import Proofs.NumberField.NumberFieldFinrankAlgHom12

set_option autoImplicit false

namespace AuxNs893.G
open aux_sym_9078 aux_sym_3620 aux_sym_3620.G

theorem aux_lem_14000 (p1 : aux_sym_3096.aux_sym_918) : H.numberFieldPlaceMvpolyDef_36 (aux_sym_8248 20) :=
  aux_lem_5176 p1 (aux_sym_5167.AuxNs395.aux_lem_31764 aux_sym_5167.aux_sym_10058.aux_sym_5681.aux_lem_21760 _ aux_sym_5167.AuxNs395.aux_lem_10243) fun Z aux_sym_5944 => by
    have e : ∀ x, aux_sym_4157.aux_sym_8097 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) aux_sym_5944
    beta_reduce
    rw [e]
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_lem_32078 (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) : H.numberFieldFinrankComplexDef_5 := fun g M l R f =>
  have hM : M ≤ R := (aux_le_lem_6896 95 M).trans f.1
  (AuxNs1741.aux_lem_8532 h0 (l.aux_decl_868.mono hM) f.2 l.1 hM (l.aux_lem_104 (N.aux_lt_lem_1172 _ g)
    (up (aux_le_lem_9424 aux_lem_17254 (AuxNs34.aux_sym_7269 g) (Nat.le_add_right _ _) (aux_le_lem_107 (AuxNs34.aux_sym_7269 g)))))).mono (up le_rfl)

theorem aux_lem_26548 (h : aux_sym_2832.aux_sym_7288.sumProdDef_6 7) : H.auxDef_10987 := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end AuxNs893.G
