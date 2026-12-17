module
public import Proofs.Measure.MeasureMatrixZmod34
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Cone.AuxNs3089
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_eq_lem_13345 {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) :
    ∃ aux_sym_991 : ℕ → aux_sym_1797 → Γ, aux_sym_991 0 = E ∧ AuxNs1266.AuxNs1144 aux_sym_991 := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset aux_sym_247 => AuxNs4126.finset_exists_lem_20 Γ I
  choose F J hdisj hunif h_step_32633 using fr
  let acc : ℕ → Finset aux_sym_247 := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let aux_sym_991 : ℕ → aux_sym_1797 → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset aux_sym_247 := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (aux_sym_991 k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact h_step_32633 (acc k)
  have hu : ∀ k, AuxNs2909 (aux_sym_991 k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨aux_sym_991, rfl, ?_⟩
  intro σ _ _ i
  refine aux_iff_lem_1763.2 ⟨fun α => hu (i α),
    aux_sym_1069.of_finset_lem_367 (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end aux_sym_9833.Cone.AuxNs3089
