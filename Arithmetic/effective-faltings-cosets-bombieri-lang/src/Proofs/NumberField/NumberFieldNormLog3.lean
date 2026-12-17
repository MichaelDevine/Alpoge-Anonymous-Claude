module
public import Proofs.Scheme.SchemeSheafNumberField10
import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs416
open NumberField

namespace AuxNs1316
variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}

private def auxDef_14122 (𝒜 : V.AuxStruct20 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.AuxStruct13 F) (w : aux_sym_9762 F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.aux_sym_42 (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem norm_le_of_number_field_lem_4 (𝒜 : V.AuxStruct20 q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ auxDef_14122 𝒜 P w i := by
  unfold auxDef_14122
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem aux_le_lem_4884 (𝒜 : V.AuxStruct20 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.AuxStruct13 F) (w : aux_sym_9762 F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ B) : auxDef_14122 𝒜 P w i ≤ B := by
  unfold auxDef_14122
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem aux_sym_4372 (𝒜 : V.AuxStruct20 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.AuxStruct13 F) (w : aux_sym_9762 F) : ∃ i, 𝒜.auxDef_13083 P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, aux_sym_2099⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (auxDef_14122 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (norm_le_of_number_field_lem_4 𝒜 P w i j).trans
    ((aux_sym_2099 i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (aux_le_lem_4884 𝒜 P w i' hB h))

end AuxNs1316

open AuxNs1316 in
theorem aux_lem_4095 : AuxNs1316 := by
  intro h_step_42853 h_step_32577 k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := h_step_42853 k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.aux_sym_42 (f (aux_sym_4372 𝒜 P w).choose))),
    ?_⟩
  exact h_step_32577 k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (aux_sym_4372 𝒜 P w).choose_spec, rfl⟩

end aux_sym_5167.AuxNs416
