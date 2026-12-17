module

public import Proofs.Measure.MeasureMatrixTendstoDefs5
public import Proofs.Measure.MeasureMatrixTendsto2

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs5059
universe u
open aux_sym_3844
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → aux_sym_3844.{u} R} {N N' : aux_sym_3844.{u} R}
  (U : AuxNs398 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_eventually_filter_lem_8 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.aux_sym_205 S ≤ U.aux_sym_205 T) :
    U'.aux_sym_205 (fun i => (φ i).app ι (S i)) ≤ U'.aux_sym_205 fun i => (φ i).app ι (T i) :=
  (U'.auxDef_7650 ι).tendsto_nhds_iff_lem_5.2 <| ((U.auxDef_7650 ι).tendsto_nhds_iff_lem_5.1 l).congr' <|
    h.mono fun i hi => (hi.aux_eq_lem_10572 (S i) (T i)).symm

theorem eq_of_eventually_filter_lem_18 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.aux_sym_205 S = U.aux_sym_205 T) :
    U'.aux_sym_205 (fun i => (φ i).app ι (S i)) = U'.aux_sym_205 fun i => (φ i).app ι (T i) :=
  le_antisymm (le_of_eventually_filter_lem_8 U U' h e.le) (le_of_eventually_filter_lem_8 U U' h e.ge)

end aux_sym_4249.AuxNs5059
