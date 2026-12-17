module
public import Proofs.Topology.FilterEnnrealEq
public import Proofs.Matrix.MatrixEnnrealNnreal17

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace FilterEnnrealNs2

theorem aux_le_lem_4067 (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.aux_sym_6126 C) (A'.aux_sym_6126 C') ≤ T.rel A A' + T.rel C C' := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, AuxStruct26.Sub.aux_eq_lem_12568]
  refine (aux_le_lem_6889 _ _ _).trans (add_le_add ?_ ?_)
  · exact (aux_le_lem_6658 inf_le_left _).trans (AuxStruct318.le_of_matrix_lem_122 _ _ _ _)
  · exact (aux_le_lem_6658 inf_le_right _).trans (AuxStruct318.le_of_matrix_lem_122 _ _ _ _)

open Classical in
theorem aux_eq_lem_9497 {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} (h_step_21536 : AuxNs5775 T ω f) (B : AuxNs3670 T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).aux_sym_6126 (B.u κ)).map (matrixDef_300 (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← h_step_21536.aux_eq_lem_9649 B (ι ⊕ κ), AuxNs1697.aux_eq_lem_568, h_step_21536.fld_2359, h_step_21536.aux_eq_lem_9649, h_step_21536.aux_eq_lem_9649]

end FilterEnnrealNs2

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} {h_step_21536 : AuxNs5775 T ω f} {B : AuxNs3670 T ω f}

theorem aux_mem_lem_1737 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ aux_sym_2308 h_step_21536 B ι, ∀ S' ∈ aux_sym_2308 h_step_21536 B κ,
    S.aux_sym_6126 S' ∈ aux_sym_2308 h_step_21536 B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_step_21536.fld_2359]
  · exact T.matrix_fld_28 _ _ (T.fld_1739 _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [FilterEnnrealNs2.aux_eq_lem_9497 h_step_21536 B ι κ, aux_sym_223.aux_sym_10593 _ _ (T.fld_1739 _ B.aux_lem_7351 _ B.aux_lem_7351),
      aux_sym_223.aux_eq_lem_5407 _ B.aux_lem_7351 B.aux_lem_7351]
    exact (AuxStruct318.aux_le_lem_1306 _ _ _ _).trans (FilterEnnrealNs2.aux_le_lem_4067 T _ _ _ _)

theorem aux_mem_lem_485 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ aux_sym_2153 h_step_21536 B ι, ∀ A' ∈ aux_sym_2153 h_step_21536 B κ,
    A.aux_sym_6126 A' ∈ aux_sym_2153 h_step_21536 B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨aux_mem_lem_1737 A hA.1 A' hA'.1, ?_⟩
  rw [h_step_21536.fld_2359, FilterEnnrealNs2.aux_eq_lem_9497 h_step_21536 B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((AuxStruct318.aux_le_lem_1306 _ _ _ _).trans (FilterEnnrealNs2.aux_le_lem_4067 T _ _ _ _))

end AuxNs1813

end aux_sym_9833.Field
