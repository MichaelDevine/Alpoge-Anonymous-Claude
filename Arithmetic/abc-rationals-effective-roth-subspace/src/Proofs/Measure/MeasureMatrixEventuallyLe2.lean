module

public import Proofs.Measure.MeasureMatrixTendstoDefs3
import Proofs.Matrix.MatrixSubmoduleEnnrealEq5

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
  choose M U mono level using fun p : Finset T × ℕ => AuxNs2187.matrix_ennreal_le_of_finset_lem τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := aux_sym_3844.tendsto_nhds_exists_of_i_inter_lem 𝒰 (fun p => (M p).toAuxStruct318)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (AuxStruct26.submoduleLinearMapComapDef_3 fun p => U p l),
    fun l l' h => ψ.mono (AuxStruct26.aux_iff_lem_490.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← AuxNs2187.eq_of_matrix_lem_703, ← ψ.aux_eq_lem_1114, AuxNs2187.eq_of_matrix_lem_639, AuxNs2187.aux_eq_lem_1971]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end AuxNs5589

end aux_sym_4249
