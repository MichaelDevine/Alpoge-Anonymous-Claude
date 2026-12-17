module

public import Proofs.Measure.MeasureMatrixTendstoDefs5
public import Proofs.General.AuxModule21

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {I : Type} {M : I → AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def iInfDef (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem aux_iff_lem_2000 {S : ∀ i, (M i).Sub ι} {x} : x ∈ iInfDef S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def auxDef_2461 (S : ∀ i, (M i).Sub ι) : (AuxStruct26.aux_decl_151 M).Sub ι := ⟨iInfDef S, S, fun _ => aux_iff_lem_2000⟩
omit [Fintype ι] in
theorem aux_iff_lem_449 {S : ∀ i, (M i).Sub ι} {x} : x ∈ (auxDef_2461 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := aux_iff_lem_2000
end AuxStruct26

namespace aux_sym_3844.AuxNs398
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{u} R} {N : aux_sym_3844.{u} R}
  (U : AuxNs398 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def auxDef_779 (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.aux_sym_205
  map_sup' := U.aux_sym_7061
  map_inf' := U.aux_sym_4040
  map_top' := U.aux_sym_3237
  map_bot' := U.aux_eq_lem_16212
theorem i_inf_eq_lem_13 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.aux_sym_205 (fun i => ⨅ j, S j i) = ⨅ j, U.aux_sym_205 (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.auxDef_779 ι) _ S
theorem i_sup_eq_lem_40 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.aux_sym_205 (fun i => ⨆ j, S j i) = ⨆ j, U.aux_sym_205 (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.auxDef_779 ι) _ S
def auxDef_1457 {C : ℝ} (hC : ∀ i, (M i).aux_sym_127 ≤ C) : aux_sym_7861.AuxNs398 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.auxDef_779 Unit).toLatticeHom
  surj := U.aux_surjective_lem_46
  fld_534 := U.aux_sym_3656
  bdd := ⟨C, .of_forall hC⟩
end aux_sym_3844.AuxNs398

end aux_sym_4249
