import Proofs.MvPolynomial.MvpolyComplexComputable7
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial AuxNs1537

theorem aux_sym_1996 : auxDef_5017 := by
  rintro aux_sym_2321 SL ⟨G, hG, L⟩
  exact {
    pure := aux_lem_2977 L
    not := aux_lem_31557 hG L
    and := aux_lem_1119 hG L
    or := aux_lem_27582 hG L
    imp := aux_lem_17832 hG L
    iff := aux_iff_lem_1816 hG L
    fld_1068 := fun aux_sym_5952 h => aux_lem_23120 hG L aux_sym_5952 (h _ (Hom.auxDef_240 _ _) fun p => p.2)
    fld_1718 := fun aux_sym_5952 h => aux_exists_lem_261 hG L aux_sym_5952 (h _ (Hom.auxDef_240 _ _) fun p => p.2)
    fld_994 := fun hn h => aux_le_lem_6460 hG L hn (h _ (Hom.auxDef_240 _ fun π => Fin (_ + 1)) (fun p => p.2.val) (aux_lem_25152 hn))
    fld_1824 := fun hn h => aux_le_lem_3888 hG L hn (h _ (Hom.auxDef_240 _ fun π => Fin (_ + 1)) (fun p => p.2.val) (aux_lem_25152 hn))
    fld_2082 := exists_of_complex_lem_27 hG L
    complex_fld_10 := of_complex_lem_137
    complex_fld_20 := fun h => exists_of_complex_lem_7 hG L (h _ (Hom.auxDef_9289 _ _) (fun _ x => x.2) (aux_lem_26400 L _))
    complex_fld_5 := fun h => of_complex_lem_497 hG L (h _ (Hom.auxDef_9289 _ _) (fun _ x => x.2) (aux_lem_26400 L _))
    fld_628 := fun h => exists_of_complex_lem_16 hG L (h _ (Hom.auxDef_9289 _ fun _ => Unit) (fun _ x => x.2 ()) (aux_lem_9462 L))
    fld_2540 := fun h => of_complex_lem_474 hG L (h _ (Hom.auxDef_9289 _ fun _ => Unit) (fun _ x => x.2 ()) (aux_lem_9462 L))
    given := aux_exists_lem_245 hG L
    fld_28 := aux_lem_1795 hG L
    var := aux_lem_26400 L
    zero := aux_decl_696 hG L
    subst := of_complex_lem_68 hG L SL
    aux_sym_1626 := of_complex_lem_851 aux_sym_2321 }

end aux_sym_5167.aux_sym_7037
