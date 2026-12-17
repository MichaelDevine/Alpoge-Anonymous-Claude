module

public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Matrix.MatrixSubmoduleFinsetIff

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

inductive AuxNs362 {M : aux_sym_3844.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → AuxNs362 B ι (⨆ k, AuxStruct26.Sub.aux_sym_139 (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      AuxNs362 B ι ((⨆ i, AuxStruct26.Sub.aux_sym_139 (Pi.single i 1) (U i)) ⊓ AuxStruct26.Sub.aux_sym_254 v ⊥)

section
variable {M : aux_sym_3844.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem i_sup_eq_of_matrix_lem_6 (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_151 U).map t = (⨆ j, AuxStruct26.Sub.aux_sym_139 (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (aux_sym_3844.matrix_i_sup_lem (fun i j => t i ((), j)) U).symm

private theorem of_matrix_lem_112 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    AuxNs362 B ρ ((AuxStruct26.Sub.aux_decl_151 U).map t) :=
  i_sup_eq_of_matrix_lem_6 t U ▸ AuxNs362.sum (fun i j => t i ((), j)) U hU

private theorem of_matrix_lem_364 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    AuxNs362 B (Unit × J) (AuxStruct26.Sub.aux_decl_151 U ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, AuxStruct26.Sub.aux_sym_139 (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = AuxStruct26.Sub.aux_decl_151 U := by
    rw [← AuxStruct26.Sub.aux_lem_78 (AuxStruct26.Sub.aux_decl_151 U), i_sup_eq_of_matrix_lem_6, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (AuxStruct26.Sub.aux_sym_139 · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ AuxNs362.ker t (fun i => U i.2) fun i => hU i.2

private theorem aux_lem_32261 {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), AuxNs362 B ρ S → MatrixSubmoduleNs6.auxDef_235 T S) {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 B ι S) :
    MatrixSubmoduleNs6.auxDef_235 T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.aux_lem_415
  exact MatrixSubmoduleNs6.of_matrix_lem_271 (fun t => h _ (of_matrix_lem_112 hU t)) (fun t => h _ (of_matrix_lem_364 hU t)) k p

end

theorem aux_eq_lem_1699 {M : aux_sym_3844.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), AuxNs362 B ι S → AuxNs362 B' κ T →
      aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : AuxStruct26.AuxNs457 B ι S)
    (hT : AuxStruct26.AuxNs457 B' κ T) : aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), AuxNs362 B' ρ T → MatrixSubmoduleNs6.auxDef_235 S T := fun T hT => by
    have : MatrixSubmoduleNs6.auxDef_235 T S := aux_lem_32261 (fun A hA => h A T hA hT) hS
    rw [MatrixSubmoduleNs6.auxDef_235, MatrixSubmoduleNs6.aux_eq_lem_13407, this, mul_comm]
  rw [MatrixSubmoduleNs6.aux_eq_lem_13407, aux_lem_32261 left hT, mul_comm]

end aux_sym_4249.AuxNs65
