import Proofs.General.AuxDefs66
import Proofs.General.AuxLemmas81
import Proofs.General.AuxLemmas1464
import Proofs.General.AuxLemmas1484
import Proofs.General.AuxLemmas1615
import Proofs.NumberField.NumberFieldMvpolyFinrankLe70
import Proofs.MvPolynomial.MvpolyPolyIdeal53
import Proofs.Finrank.FinrankFinset
import Proofs.General.AuxLeLemmas205
import Proofs.MvPolynomial.MvpolyMatrix5
import Proofs.Matrix.MatrixTraceSubmodule25

set_option autoImplicit false

namespace AuxNs893.J
open aux_sym_9078 AuxNs3166

theorem aux_lem_24820 : G.auxDef_6421 :=
  G.aux_lem_1718 (AuxNs4663.aux_lem_31696 ⟨⟩) (AuxNs4663.aux_lem_4039 ⟨⟩) (AuxNs4663.aux_lem_5190 ⟨⟩) (AuxNs4663.aux_lem_2382 ⟨⟩)
    (AuxNs4663.aux_lem_12496 ⟨⟩) (AuxNs4663.aux_lem_14031 ⟨⟩) (AuxNs4663.aux_lem_25948 ⟨⟩) (AuxNs4663.aux_lem_19956 ⟨⟩)

theorem aux_lem_23196 : auxDef_9242 :=
  G.aux_lem_19952 (AuxNs4663.aux_lem_31696 ⟨⟩) (AuxNs4663.aux_lem_4039 ⟨⟩) (AuxNs4663.aux_lem_5190 ⟨⟩) (AuxNs4663.aux_lem_2382 ⟨⟩)
    (AuxNs4663.aux_lem_12496 ⟨⟩) (AuxNs4663.aux_lem_14031 ⟨⟩) (AuxNs4663.aux_lem_25948 ⟨⟩) (AuxNs4663.aux_lem_19956 ⟨⟩) (aux_sym_3620.J.aux_sym_6055)
    (aux_sym_7320.aux_lem_21747 aux_sym_3620.J.aux_lem_28558 aux_sym_3620.aux_sym_5108.aux_sym_3550) (aux_sym_3620.aux_sym_5108.eqn (AuxNs4663.aux_lem_27176 ⟨⟩) aux_sym_3620.aux_sym_5108.cut) (aux_sym_3620.J.aux_sym_1982)

theorem aux_lem_53 {n : ℕ} (hn : 5 ≤ n) : G.AuxStruct299 (n + 1) :=
  have aux_sym_10943 := aux_lem_6567 ⟨⟩
  have l := aux_lem_10203 ⟨⟩
  have b := aux_lem_16103 ⟨⟩
  have go := G.aux_lem_16063 aux_lem_24820 (hn.trans n.le_succ)
  have al := aux_sym_2832.C.aux_lem_31861 aux_sym_10943 l b.hB1 go b.aux_sym_9596 b.fld_2635 b.aux_sym_1388 b.aux_sym_7630 b.aux_sym_7773 b.aux_sym_10487
  have fa := aux_sym_2832.aux_sym_5475.aux_lem_23208 aux_sym_2832.aux_sym_5475.aux_sym_6674 (aux_lem_11346 ⟨⟩) go
  have ju := aux_sym_2832.aux_lem_5334 aux_sym_10943 l (aux_lem_12905 ⟨⟩) b (aux_lem_30045 ⟨⟩) go al fa.1
  have aux_sym_7230 := aux_sym_2832.aux_lem_4042 aux_sym_10943 l b go al
  ⟨go, aux_sym_2832.C.aux_lem_19997 aux_sym_10943 l b.hB1 go b.aux_sym_9596 b.aux_sym_7773, al, aux_sym_2832.C.aux_lem_11537 aux_sym_10943 l b.hB1 (G.aux_lem_16063 aux_lem_24820 hn) b.aux_sym_9596 b.aux_sym_1388 b.aux_sym_7773,
    fa.1, fa.2, ju, aux_sym_7230, aux_sym_2832.aux_lem_18383 aux_sym_10943 l b go ju aux_sym_7230, aux_sym_2832.aux_sym_7288.K.aux_lem_31315 _⟩

theorem aux_sym_2362 : G.AuxStruct299 6 := aux_lem_53 le_rfl
theorem aux_sym_6272 : G.AuxStruct299 7 := aux_lem_53 (by norm_num)
theorem aux_sym_1203 : G.AuxStruct299 8 := aux_lem_53 (by norm_num)
theorem aux_sym_8625 : G.AuxStruct299 9 := aux_lem_53 (by norm_num)
theorem aux_lem_14725 : H.numberFieldPlaceMvpolyDef_36 (aux_sym_3620.aux_sym_8248 20) := G.aux_lem_14000 (AuxNs4663.aux_lem_19956 ⟨⟩)
theorem aux_sym_2717 : H.numberFieldFinrankComplexDef_5 := G.aux_lem_32078 (aux_lem_28594 ⟨⟩)
theorem aux_decl_130 : H.auxDef_10987 := G.aux_lem_26548 aux_sym_6272.aux_sym_7633
theorem aux_lem_10976 : L.numberFieldFinrankDef_91 := L.aux_lem_10976 (aux_lem_7133 ⟨⟩) (aux_lem_10810 ⟨⟩) aux_lem_23196
theorem aux_decl_299 (g M : ℕ) (l : AuxNs34 8 g M) : aux_sym_2832.aux_sym_7288.Lw g M := G.aux_lem_25843 aux_lem_24820 aux_sym_3620.J.aux_sym_6055 (l.mono (by norm_num) le_rfl)
  (L.aux_lem_27587 (aux_lem_7133 ⟨⟩) (aux_lem_10810 ⟨⟩) aux_lem_23196 (l.aux_decl_394.mono (by norm_num) le_rfl))
theorem aux_lem_8299 : aux_sym_2832.auxDef_723 :=
  aux_sym_2832.aux_sym_6390.aux_lem_8299 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_28737 ⟨⟩) (aux_lem_5158 ⟨⟩) (aux_lem_30094 ⟨⟩) (aux_lem_4016 ⟨⟩) (aux_lem_6609 ⟨⟩)
    (aux_lem_27558 ⟨⟩) (aux_lem_32742 ⟨⟩) (aux_lem_24674 ⟨⟩) (aux_lem_10436 ⟨⟩) (aux_lem_6168 ⟨⟩)
theorem aux_lem_23676 : aux_sym_2832.traceSubmoduleComplexDef_2 :=
  aux_sym_2832.aux_sym_6390.aux_lem_23676 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_28737 ⟨⟩) (aux_lem_5158 ⟨⟩) (aux_lem_30094 ⟨⟩) (aux_lem_4016 ⟨⟩) (aux_lem_6609 ⟨⟩)
    (aux_lem_27558 ⟨⟩) (aux_lem_32742 ⟨⟩) (aux_lem_24674 ⟨⟩) (aux_lem_10436 ⟨⟩) (aux_lem_6168 ⟨⟩)

structure aux_sym_1782 : Prop where
  iso : auxDef_388
  aux_sym_6174 : mvpolyComplexFinsetDef_9
  aux_sym_4293 : mvpolyComplexDistDef_10
  aux_sym_7872 : finsetCardDef_3
  hb : auxDef_2190
  aux_sym_6549 : auxDef_4151
  aux_sym_6787 : auxDef_7592
  sl : auxDef_2530
  pair : mvpolyComplexAevalDef_10
  aux_sym_4329 : auxDef_13760
  aux_sym_8578 : auxDef_5764
  size : ∀ g M r 𝔲 (D : aux_sym_2832.AuxNs462 g r M 𝔲) R, AuxNs34 9 g M → aux_sym_9622 g r M R → D.AuxStruct232 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_3620.E 9 R)

theorem aux_lem_5606 (c : mvpolyComplexDistDef_10) : auxDef_13382 :=
  S.aux_lem_5606 aux_sym_3620.aux_decl_371 (aux_lem_6567 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_16103 ⟨⟩) N.aux_lem_17742 aux_lem_23196 c aux_sym_2362.alg aux_lem_23676

theorem aux_lem_32984 (o : aux_sym_1782) : auxDef_2178 :=
  aux_lem_13642 (aux_lem_23295 ⟨⟩) (G.aux_lem_29455 aux_sym_8625.alg o.size)
    (o.aux_sym_8578 K.aux_sym_1573 o.iso o.aux_sym_6174 o.aux_sym_7872 o.aux_sym_6787 (o.aux_sym_4329 o.aux_sym_7872 o.hb o.aux_sym_6549) o.sl o.pair) (aux_lem_5606 o.aux_sym_4293)
    (A.all aux_sym_3620.aux_decl_371 (aux_lem_27564 ⟨⟩))

theorem aux_lem_19710 (o : aux_sym_1782) : mvpolySubgroupComplexDef_4 ∧ mvpolySubgroupComplexDef_10 :=
  aux_sym_2832.aux_sym_220.aux_lem_483 (aux_lem_6567 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_12905 ⟨⟩) (aux_lem_16103 ⟨⟩) (aux_lem_16498 ⟨⟩) aux_lem_23196 aux_sym_2362.alg aux_sym_2362.aux_sym_3079
    (aux_lem_32984 o)

end AuxNs893.J
