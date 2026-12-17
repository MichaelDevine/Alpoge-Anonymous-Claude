module

public import Proofs.FourPlaquetteInapproximability
public import Proofs.General.AuxModule26
public import Proofs.Measure.MeasureCoprimeFilter
public import Proofs.Topology.PrimeEventuallyFilterLt
public import Proofs.MvPolynomial.MvpolyMatrixFinrank31
public import Proofs.Measure.MeasureZmodPrime160
public import Proofs.Measure.MeasureFilterNnrealNonempty

@[expose] public section

namespace aux_sym_4249

theorem aux_lem_22445 (h : auxDef_520) : coprimeDef_4 := AuxNs4096.aux_sym_3819 AuxNs4096.aux_sym_299 AuxNs4096.aux_sym_3798 (AuxNs4096.aux_sym_1049 h)

theorem aux_lem_29483 : coprimeDef_4 :=
  let ⟨c⟩ := AuxNs385.four_plaquette_inapproximable.aux_nonempty_lem_60
  aux_lem_22445 (AuxNs65.aux_decl_200 c)

end aux_sym_4249
