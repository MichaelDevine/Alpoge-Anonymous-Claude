module

public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Matrix.MatrixSubmoduleFinsetIff2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

inductive AuxNs362 {M : aux_sym_3844.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → AuxNs362 B ι (⨆ k, AuxStruct26.Sub.aux_sym_139 (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ)
      (U : ι → M.Sub Unit) : (∀ i, U i ∈ B ∨ U i = ⊤) →
      AuxNs362 B ι ((⨆ i, AuxStruct26.Sub.aux_sym_139 (Pi.single i 1) (U i)) ⊓ AuxStruct26.Sub.aux_sym_254 v ⊥)

section
variable {M : aux_sym_3844.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ]
  {U : J → M.Sub Unit}

private theorem i_sup_eq_of_matrix_lem_6 (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_151 U).map t = (⨆ j, AuxStruct26.Sub.aux_sym_139 (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (aux_sym_3844.matrix_i_sup_lem (fun i j => t i ((), j)) U).symm

private theorem of_matrix_lem_364 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    AuxNs362 B (Unit × J) (AuxStruct26.Sub.aux_decl_151 U ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) := by
  classical
  have e : AuxStruct26.Sub.aux_decl_151 U = ⨆ p : Unit × J, AuxStruct26.Sub.aux_sym_139 (Pi.single p 1) (U p.2) := by
    rw [iSup_prod, iSup_unique, ← AuxStruct26.Sub.aux_lem_78 (AuxStruct26.Sub.aux_decl_151 U), i_sup_eq_of_matrix_lem_6]
    simp only [Matrix.one_apply, ← Pi.single_apply]
  rw [e]
  exact .ker t (fun p => U p.2) fun p => hU p.2

private theorem aux_lem_32261 {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), AuxNs362 B ρ S → MatrixSubmoduleNs6.auxDef_235 T S)
    {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 B ι S) :
    MatrixSubmoduleNs6.auxDef_235 T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.aux_lem_415
  exact MatrixSubmoduleNs6.of_matrix_lem_271 (fun t => by rw [i_sup_eq_of_matrix_lem_6]; exact h _ (.sum _ U hU))
    (fun t => h _ (of_matrix_lem_364 hU t)) k p

end

theorem aux_eq_lem_1699 {M : aux_sym_3844.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), AuxNs362 B ι S →
      AuxNs362 B' κ T → aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : AuxStruct26.AuxNs457 B ι S)
    (hT : AuxStruct26.AuxNs457 B' κ T) : aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  have h1 : ∀ {ρ : Type} [Fintype ρ] (T' : M.Sub ρ), AuxNs362 B' ρ T' →
      MatrixSubmoduleNs6.auxDef_235 S T' := fun T' hT' => by
    rw [MatrixSubmoduleNs6.auxDef_235, MatrixSubmoduleNs6.aux_eq_lem_13407, mul_comm]
    exact aux_lem_32261 (fun S' hS' => h S' T' hS' hT') hS
  rw [← MatrixSubmoduleNs6.aux_eq_lem_13407, mul_comm]
  exact aux_lem_32261 h1 hT

end aux_sym_4249.AuxNs65
