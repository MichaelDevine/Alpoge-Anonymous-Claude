import Proofs.Complex.ComplexDefs
import Proofs.General.AuxLemmas1465
import Proofs.Complex.ComplexMod22

set_option autoImplicit false
namespace AuxNs6871
open aux_sym_4729 aux_sym_4729.J ComplexNs
theorem aux_sym_226 (h : AuxNs3007.AuxNs4553) {P : Prop} (k : ∀ F, (∀ i ≤ 99, AuxStruct123 (aux_sym_8270^[i] F) ∧ auxDef_12687 (aux_sym_8270^[i] F) ∧ auxDef_13442 (aux_sym_8270^[i] F)) → P) : P :=
  have o : AuxNs372 := ⟨h⟩
  (aux_exists_lem_475 (aux_lem_1852 o)).elim fun S n => use 14 fun F e g l => k (aux_sym_8270^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨aux_lem_4387.at g l _ (by decide) (by omega), aux_le_lem_1804 e _ (by decide) (by omega)⟩, aux_lem_1852 o,
      (aux_lem_28935 o).at g l _ (by decide) (by omega), (aux_lem_30248 o S n).at g l _ (by decide) (by omega),
      (aux_lem_13103 o S n).at g l _ (by decide) (by omega)⟩, (aux_lem_29933 o).at g l _ (by decide) (by omega),
      (aux_lem_23134 o).at g l _ (by decide) (by omega)⟩
theorem aux_lem_103 (h : AuxNs3007.AuxNs4553) : AuxNs108 := aux_sym_226 h fun _ k => AuxNs6332.aux_lem_103 (aux_sym_6542 h) _ (k 0 (by decide)).1
theorem aux_sym_1793 (o : AuxNs3604.AuxNs372) : B.aux_sym_7322 :=
  have v := U.AuxNs366.aux_decl_410 o
  B.AuxNs6209.aux_sym_1793 v.n1 (AuxNs3604.aux_lem_7713 o) (AuxNs3604.aux_lem_13765 o) v.aux_sym_6806 v.p2 v.lv v.aux_sym_10256 v.aux_sym_6849 v.al v.aux_sym_10622 v.aux_sym_9982 v.ho v.aux_sym_6886 v.aux_sym_4243 v.sp v.aux_sym_10261
theorem aux_lem_106 (h : AuxNs3007.AuxNs4553) : AuxNs237 :=
  have o := aux_sym_6542 h
  aux_sym_226 h fun F k => Q.aux_lem_5511 (AuxNs3604.aux_lem_24715 o) (AuxNs3604.aux_lem_5194 o) (AuxNs3604.aux_lem_16371 o) (AuxNs3604.aux_lem_28796 o) (AuxNs3604.aux_lem_16239 o)
    (AuxNs3604.aux_lem_3175 o) (AuxNs3604.aux_lem_6879 o) (AuxNs3604.aux_lem_20745 o) (AuxNs3604.aux_lem_24004 o) (AuxNs3604.aux_lem_25270 o) (aux_sym_1793 o) (AuxNs3604.aux_lem_18369 o)
    (aux_sym_4729.F.AuxNs366.aux_sym_251 o) (aux_sym_4729.F.AuxNs366.aux_sym_53 o) F (k 0 (by decide)).1.aux_sym_8744.1 (aux_sym_5959 F ▸ (k 3 (by decide)).2.1) (aux_sym_6145 F ▸ (k 4 (by decide)).1)
end AuxNs6871
