module
public import Proofs.Measure.MeasureMatrixTendstoDefs3
import Proofs.Matrix.MatrixSubmoduleEnnrealIff3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace AuxNs5589
variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

theorem le_of_matrix_lem_159 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  AuxNs2187.le_of_matrix_lem_159 τ φ v l

theorem aux_nonempty_lem_110 : Nonempty τ.AuxNs1614 := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => AuxNs2187.matrix_ennreal_le_of_finset_lem τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have aux_sym_7269 : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := aux_sym_3844.tendsto_nhds_exists_of_i_inter_lem 𝒰 (fun i => (M i).toAuxStruct318)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (aux_sym_7269 (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (AuxStruct26.submoduleLinearMapComapDef_3 fun i => U i t),
    fun a b h => ψ.mono (AuxStruct26.aux_iff_lem_490.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← AuxNs2187.eq_of_matrix_lem_703 ψ v (fun k => AuxStruct26.submoduleLinearMapComapDef_3 fun i => U i (l k)), AuxNs2187.eq_of_matrix_lem_639, ← ψ.aux_eq_lem_1114,
    AuxNs2187.aux_eq_lem_1971]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (aux_sym_7269 (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end AuxNs5589

end aux_sym_4249
