module

public import Proofs.Measure.MeasureMatrixTendstoDefs8
public import Proofs.Measure.MeasureMatrixTendsto10

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs5059
universe u
open aux_sym_3844
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → aux_sym_3844.{u} R}
  {N N' : aux_sym_3844.{u} R}
  (U : AuxNs398 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem eq_of_eventually_filter_lem_9 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) (S : ∀ i, (M i).Sub ι) :
    aux_sym_6360 (U'.aux_sym_205 fun i => (φ i).app ι (S i)) = aux_sym_6360 (U.aux_sym_205 S) := by
  rw [U'.aux_sym_3656, U.aux_sym_3656]
  exact aux_eq_lem_694 (h.mono fun i hi => hi ι (S i))

theorem le_of_eventually_filter_lem_8 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.aux_sym_205 S ≤ U.aux_sym_205 T) :
    U'.aux_sym_205 (fun i => (φ i).app ι (S i)) ≤ U'.aux_sym_205 fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (aux_sym_4351 hlt).ne ?_
  rw [← U'.aux_sym_4040, eq_of_eventually_filter_lem_9 U U' h, ← inf_eq_left.2 l, ← U.aux_sym_4040, ← eq_of_eventually_filter_lem_9 U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem eq_of_eventually_filter_lem_18 (U' : AuxNs398 𝒰 M' N') {φ : ∀ i, (M i).toAuxStruct26.Hom (M' i).toAuxStruct26}
    (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs2400 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.aux_sym_205 S = U.aux_sym_205 T) :
    U'.aux_sym_205 (fun i => (φ i).app ι (S i)) = U'.aux_sym_205 fun i => (φ i).app ι (T i) :=
  le_antisymm (le_of_eventually_filter_lem_8 U U' h e.le) (le_of_eventually_filter_lem_8 U U' h e.ge)

end aux_sym_4249.AuxNs5059
