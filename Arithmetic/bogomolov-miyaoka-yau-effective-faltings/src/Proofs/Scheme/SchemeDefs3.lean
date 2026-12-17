import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs3
import Proofs.General.AuxModule65
import Proofs.General.AuxLemmas901
import Proofs.General.AuxModule63
import Proofs.General.Nnreal15
import Proofs.General.AuxLemmas799
import Proofs.Scheme.SchemeIntermediateFieldNumberField13
import Proofs.Valuation.ValuationMatrixDetLe2
import Proofs.Scheme.SchemeIntermediateFieldNumberField18
import Proofs.Submodule.FinrankSubmoduleLinearMapLe4
import Proofs.Scheme.SchemeMod7

namespace aux_sym_5167.aux_sym_7037
open AuxNs6225 AuxNs6291

structure AuxNs5867 : Prop where
  aux_sym_4657 : auxDef_9651
  aux_sym_1446 : auxDef_13115
  aux_sym_8453 : auxDef_4809
  aux_sym_10439 : auxDef_12469
  aux_sym_5840 : AuxNs1850
  aux_sym_6293 : AuxNs2313
  aux_sym_3154 : auxDef_7107
  aux_sym_5978 : AuxNs3396
  aux_sym_4743 : auxDef_6080
  aux_sym_1996 : auxDef_5017
  aux_sym_7612 : auxDef_3922
  aux_sym_9154 : auxDef_3898
  aux_sym_3916 : auxDef_6894
  aux_sym_1017 : auxDef_1532
  aux_sym_9576 : auxDef_2289
  aux_sym_10617 : auxDef_5535
  aux_sym_1809 : auxDef_11073
  aux_sym_2972 : auxDef_11624
  aux_sym_732 : auxDef_9753
  aux_sym_7214 : auxDef_2540
  aux_sym_4095 : auxDef_12224
  aux_sym_8580 : auxDef_5689
  aux_sym_9027 : auxDef_7290
  aux_sym_2677 : auxDef_10084
  aux_sym_562 : auxDef_5986
  aux_sym_10483 : auxDef_1275
  aux_sym_7185 : AuxNs2010
  aux_sym_9356 : auxDef_1221
  aux_sym_8727 : AuxNs2592
  aux_sym_6893 : auxDef_4231
  aux_sym_6582 : auxDef_13556
  aux_sym_8550 : auxDef_10573
  aux_sym_7751 : auxDef_1625
  aux_sym_7959 : auxDef_11948
  aux_sym_6113 : auxDef_1778
  aux_sym_10010 : auxDef_11641
  aux_sym_9496 : auxDef_12496
  aux_sym_10085 : auxDef_7688
  aux_sym_3523 : auxDef_5829
  aux_sym_8169 : auxDef_7400
  aux_sym_5383 : auxDef_11795
  aux_sym_8645 : auxDef_10112
  aux_sym_3694 : auxDef_403
  aux_sym_6654 : auxDef_9084
  aux_sym_10602 : auxDef_923
  aux_sym_2086 : AuxNs3760
  aux_sym_2614 : auxDef_9716
  aux_sym_9986 : auxDef_5435
  aux_sym_2095 : auxDef_6214
  aux_sym_5347 : auxDef_1325
  aux_sym_8504 : auxDef_10303
  aux_sym_5604 : auxDef_11564
  aux_sym_6533 : AuxNs6397
  aux_sym_10298 : auxDef_5375
  aux_sym_9396 : AuxNs2042
  aux_sym_10640 : auxDef_9948
  aux_sym_1313 : auxDef_1492
  aux_sym_2790 : computableDef_43
  aux_sym_4846 : auxDef_5073
  aux_sym_4907 : auxDef_10988
  aux_sym_1939 : AuxNs1478
  aux_sym_7384 : AuxNs884
  aux_sym_8778 : auxDef_3987
  aux_sym_4808 : auxDef_12704
  aux_sym_7656 : auxDef_5768
  aux_sym_8173 : auxDef_2159
  aux_sym_3951 : auxDef_7202
  aux_sym_4927 : auxDef_2143
  aux_sym_9089 : auxDef_10926
  aux_sym_5886 : auxDef_8508
  aux_sym_2036 : auxDef_13366
  aux_sym_5358 : auxDef_10467
  aux_sym_4675 : auxDef_943
  aux_sym_7927 : auxDef_3792
  aux_sym_2266 : auxDef_11528
  aux_sym_4885 : auxDef_8691
  aux_sym_10042 : auxDef_3506

theorem AuxNs5867.aux_decl_74 (h : AuxNs5867) (t : AuxNs210) (o : AuxStruct3) (u : AuxNs727.Dual) : aux_decl_471 :=
  have c := o.aux_sym_6199.aux_sym_5632
  have a := o.aux_sym_6199.fld_761
  have p := o.place
  have ty := h.aux_sym_1446 t
  have co := h.aux_sym_4657 t ty
  have ou := h.aux_sym_8453 t ty co
  have cm := h.aux_sym_5840 t co ou (h.aux_sym_10439 t ty ou)
  have aux_sym_3644 := h.aux_sym_6293 t co cm
  have aux_sym_2891 := h.aux_sym_3154 t
  have li := h.aux_sym_5978 t ty aux_sym_2891 co cm aux_sym_3644
  have al := h.aux_sym_4743 t aux_sym_2891 cm
  have aux_sym_3724 := h.aux_sym_1996 ty aux_sym_2891 al
  have tr := h.aux_sym_7612 t aux_sym_3724
  have pd := h.aux_sym_6582 c
  have aux_sym_6762 := h.aux_sym_8550 c pd
  have aux_sym_2030 := h.aux_sym_7751 c pd
  have aux_sym_6979 := h.aux_sym_7959 c aux_sym_3724 tr
  have re := h.aux_sym_6113 c pd aux_sym_2030 aux_sym_6979
  have aux_sym_1168 := h.aux_sym_10010 c pd aux_sym_6979
  have kl := h.aux_sym_10085 c aux_sym_3724 tr pd aux_sym_6762 aux_sym_2030 aux_sym_1168 (h.aux_sym_9496 aux_sym_3724 tr pd aux_sym_2030 aux_sym_6979 re)
  have aux_sym_4870 := h.aux_sym_4095 aux_sym_3724 tr
  have aux_sym_1403 := h.aux_sym_8580 aux_sym_4870
  have ce := h.aux_sym_1017 t aux_sym_2891
  have aux_sym_7413 := h.aux_sym_2972 t cm
  have aux_sym_6786 := AuxStruct29.aux_lem_28959 o.val.aux_sym_8556 p
  have pb := h.aux_sym_2677 (aux_sym_170.aux_lem_14791 a u aux_sym_170.aux_lem_9934 o.term.aux_sym_5298)
    (aux_sym_170.aux_lem_6178 (aux_sym_170.aux_lem_9991 o.aux_sym_6199.fld_405 o.val.aux_sym_8326 o.val.poly) aux_sym_170.aux_lem_30970) ce
  have de := h.aux_sym_7214 t ty aux_sym_2891 cm aux_sym_3644 ce (h.aux_sym_10617 c a ce) h.aux_sym_1809 aux_sym_7413
    (h.aux_sym_732 t ty li ce pb (h.aux_sym_9576 c a ce) aux_sym_7413)
  have aux_sym_9766 := h.aux_sym_9356 p (AuxStruct29.aux_lem_10118 p aux_sym_6786) aux_sym_3724 tr (h.aux_sym_3916 t aux_sym_2891 li al aux_sym_3724 tr) (h.aux_sym_7185 p aux_sym_6786)
  ⟨aux_sym_3724, tr, h.aux_sym_9154 t aux_sym_2891 li al aux_sym_3724, pd, aux_sym_6762, aux_sym_2030, aux_sym_6979, kl, h.aux_sym_8169 c aux_sym_3724 tr pd aux_sym_6762 aux_sym_2030 kl (h.aux_sym_3523 c aux_sym_3724 tr pd aux_sym_6762 re aux_sym_1168 kl),
    h.aux_sym_5383 aux_sym_3724 tr aux_sym_6979, aux_sym_4870, aux_sym_1403, h.aux_sym_9027 aux_sym_4870 aux_sym_1403, aux_sym_9766, h.aux_sym_8727 p (aux_sym_170.aux_lem_16411 p) aux_sym_4870 aux_sym_9766,
    h.aux_sym_6893 a p aux_sym_6786 aux_sym_3724 tr aux_sym_4870 (h.aux_sym_10483 p al aux_sym_3724 tr de ce (h.aux_sym_562 p aux_sym_6786 ce)) aux_sym_9766⟩

open AuxStruct29 in
theorem AuxNs5867.aux_decl_135 (h : AuxNs5867) (o : AuxStruct3) (n : aux_decl_471) (l : Loc.AuxNs210) (f : derivationLinearMapAlgHomDef) :
    numberFieldMvpolyDef_14 ∧ AuxNs1402.AuxNs1238 :=
  have c := o.aux_sym_6199.aux_sym_5632
  have wo := h.aux_sym_8645 o n
  have aux_sym_4077 := h.aux_sym_3694 o n
  have en := h.aux_sym_10602 o n
  have li := h.aux_sym_2086 o
  have mm := h.aux_sym_2614 n.alg n.mon
  have st := h.aux_sym_5347 o n wo aux_sym_4077 (h.aux_sym_6654 o n wo li) en li mm.1 mm.2
  ⟨h.aux_sym_4885 (h.aux_sym_2266 l) (aux_decl_928 o.term o.aux_sym_10485 (aux_lem_11596 c o.val.aux_sym_3699)
      (aux_lem_879 o.term (aux_lem_10065 o.term)) (aux_lem_12040 c o.val.aux_sym_3699 o.term.aux_sym_6674)) st
      (h.aux_sym_8504 o n (Loc.aux_lem_18124 l) f wo aux_sym_4077 en li (h.aux_sym_9986 n.alg n.mon n.trop mm.1 mm.2)),
    h.aux_sym_5604 o n (Loc.aux_lem_18124 l).2.1 (AuxNs1402.aux_lem_23805 o.aux_sym_6199 o.aux_sym_3263) (AuxNs1402.aux_sym_7010 c) (AuxNs1402.index l) wo aux_sym_4077 en li
      (h.aux_sym_2095 n.alg n.mon n.trop mm.1 mm.2) st⟩

open AuxNs9 in
theorem AuxNs5867.aux_sym_3494 (h : AuxNs5867) (g : aux_sym_3661.AuxStruct184) (sp : AuxNs96.AuxNs263) (s : AuxNs112.auxDef_12058) (f : numberFieldDef_9)
    (pl : numberFieldMvpolyFinrankDef_83) (d : numberFieldPlaceMvpolyDef_34) (a : numberFieldMvpolyDef_14) (mv : AuxNs1402.AuxNs1238) :
    AuxNs2938 ∧ numberFieldFinrankIdealDef_11 ∧ numberFieldFinrankIdealDef_44 :=
  have p := g.place
  have v := g.val
  have k := g.fld_2074
  have m := aux_lem_11025 p
  have sl := h.aux_sym_10298 p
  have aux_sym_10261 := h.aux_sym_10640 p sl
  have pi := h.aux_sym_7384 v k.form k.eq
  have lo := h.aux_sym_9089 g (h.aux_sym_4927 g)
  have aux_sym_4494 := (aux_sym_3661.done g).1
  have ce := h.aux_sym_4808 p v k.form
    (aux_lem_4205 v m.pole (aux_lem_25734 p v (aux_lem_20709 v)) (aux_lem_26836 v k.form) (AuxNs1522 p g.rat))
    (aux_lem_32947 p k.form (aux_lem_27883 v) (aux_lem_3682 v (aux_lem_20709 v)) (aux_lem_15821 v) (aux_lem_15709 v))
    (aux_lem_26382 v g.rat k.form (aux_lem_12375 v)) (h.aux_sym_6533 p)
  have aux_sym_9191 := h.aux_sym_3951 p k.form (h.aux_sym_1939 (h.aux_sym_4907 p sl (h.aux_sym_4846 d)) h.aux_sym_9396 m.coords)
    (h.aux_sym_8173 p m k.form (aux_lem_24016 p) (aux_lem_12187 p (aux_lem_17146 p)) (h.aux_sym_1313 p m aux_sym_10261)
      (h.aux_sym_8778 p k g.fld_1256 pi) (h.aux_sym_7656 p m aux_sym_10261 ce)) a
  h.aux_sym_10042 f (AuxNs99.done g.aux_sym_6791 g.aux_sym_5632 s)
    (h.aux_sym_2036 g (Scheme.aux_lem_31699 g.aux_sym_6791 g.aux_sym_5632) aux_sym_4494 (h.aux_sym_5886 g lo) pl aux_sym_9191)
    (h.aux_sym_7927 g aux_sym_4494 (AuxNs1402.aux_lem_22821 g.aux_sym_6791 g.aux_sym_5632 s) pl mv (h.aux_sym_5358 g) (h.aux_sym_4675 g sp pi lo))

end aux_sym_5167.aux_sym_7037
