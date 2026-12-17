import Proofs.MvPolynomial.MvpolyComplexAeval4
import Proofs.MvPolynomial.MvpolyComplex6
namespace aux_sym_5167.aux_sym_7037

theorem aux_sym_9496 : auxDef_12496 := fun hD hT h_step_28935 _ hP hR =>
  { el := fun hC aux_sym_8498 hy => AuxNs1076.of_complex_lem_332 hD hT hP hR hC aux_sym_8498 hy
    eq := fun hC hφ hψ => AuxNs1076.aux_eq_lem_11448 hD hT hP hR hC hφ hψ
    const := fun hC ha => AuxNs1076.alg_hom_complex_lem_2 hD hT hP hR hC ha
    gen := fun j hC => AuxNs1076.aux_lem_7291 hD hT hP hR hC j
    add := fun hC hφ hψ => AuxNs1076.aux_lem_14275 hD hT h_step_28935 hP hR hC hφ hψ
    mul := fun hC hφ hψ => AuxNs1076.aux_lem_9560 hD hT h_step_28935 hP hR hC hφ hψ
    inv := fun hC hφ => AuxNs1076.aux_lem_13933 hD hT h_step_28935 hP hR hC hφ
    graph := fun hC aux_sym_7413 he h => AuxNs1076.of_complex_lem_697 hD hT hP hR hC aux_sym_7413 he h
    ex := fun e hC aux_sym_7413 hb h => AuxNs1076.exists_of_complex_lem_17 hD hT hP hR hC e aux_sym_7413 hb h }

end aux_sym_5167.aux_sym_7037

