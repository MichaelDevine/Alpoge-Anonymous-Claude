module

public import Proofs.Measure.MeasurePolyMatrixEq3
public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Polynomial.PolySubmoduleFinsetLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), AuxStruct26.AuxNs457 𝒰 ι S → AuxStruct26.AuxNs457 𝒰' κ T →
    aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : AuxStruct29 M k)
    (hE : ∀ v a, AuxStruct26.AuxNs457 𝒰 Unit ((E.z v).step a)) (h_step_42058 : ∀ v a, AuxStruct26.AuxNs457 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.aux_sym_228.aux_sym_347 p = E.aux_sym_228.aux_sym_347 p ⊞₂ E'.aux_sym_228.aux_sym_347 p := by
  let D : AuxStruct29 M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p := by
    simpa [aux_sym_6440.aux_eq_lem_6083] using sum_eq_lem_482 D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, aux_sym_6440.aux_eq_lem_6083]) (by simp) p 1 one_ne_zero
  exact ranges.trans (AuxNs4932.AuxNs1802.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, h_step_42058, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end aux_sym_10033
end aux_sym_4249
