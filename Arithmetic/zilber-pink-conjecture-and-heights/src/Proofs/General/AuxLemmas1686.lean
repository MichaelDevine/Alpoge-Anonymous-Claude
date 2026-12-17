import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly159
import Proofs.General.AuxLemmas1497
import Proofs.NumberField.NumberFieldFinrank18

set_option autoImplicit false
namespace aux_sym_2832.aux_sym_1874
open aux_sym_9078 aux_sym_2832.aux_sym_7288 AuxNs893

theorem aux_lem_7160 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (c0 : aux_sym_5475.AuxNs195) (ci : aux_sym_5475.complexAnalyticDerivDef_5) (c2 : aux_sym_5475.auxDef_11752) (p1 : aux_sym_3096.aux_sym_918)
    (aux_sym_6249 : aux_sym_3096.auxDef_10730) (h3 : aux_sym_3096.aux_sym_5587) (re : aux_sym_6091.auxDef_10561) (aux_sym_2835 : aux_sym_6091.mvpolyPolyRingHomDef_14) (op : aux_sym_6091.auxDef_13882) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (aux_sym_1654 : aux_sym_3620.finrankDef_29)
    (f2 : aux_sym_2859.aux_sym_4354) (c1 : aux_sym_2859.AuxNs335) (X : B.aux_sym_190) (aux_sym_629 : auxDef_5463) (aux_sym_7426 : auxDef_9242) (hq : ∀ g M, 0 < M → ∀ U, U ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 U)
    (aux_sym_6174 : mvpolyComplexFinsetDef_9) (lc : AuxNs893.L.numberFieldFinrankDef_91) :
    ∀ g M, AuxNs34 8 g M → ∀ r R, aux_sym_9622 g r M R → AuxNs2428 g r M (aux_sym_3620.E 42 R) := fun g M lv r R aux_sym_8806 => by
  have aux_sym_6523 : AuxNs34 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by norm_num) _)).trans lv.2⟩
  have hR : aux_sym_3620.aux_sym_6058 R := (aux_sym_7426 g M aux_sym_6523).pure.1.1.aux_sym_7269.mono aux_sym_8806.1
  refine aux_lem_19213 aux_sym_4350 h_step_14905 aux_sym_725 c0 ci c2 p1 aux_sym_6249 h3 re aux_sym_2835 op aux_sym_10718 aux_sym_1654 f2 c1 X aux_sym_629 (aux_sym_7426 g M aux_sym_6523) (hq g M lv.1) aux_sym_6174 aux_sym_6523 aux_sym_8806 ?_
  rw [← aux_sym_3620.aux_eq_lem_9873 40 1]
  exact lc _ M lv.aux_decl_394 _ _ ⟨aux_sym_3620.aux_sym_8093 1 aux_sym_8806.1, (add_add_add_comm g g r r).trans_le (AuxNs893.R.aux_sym_5847 hR aux_sym_8806.2 aux_sym_8806.2)⟩
end aux_sym_2832.aux_sym_1874
