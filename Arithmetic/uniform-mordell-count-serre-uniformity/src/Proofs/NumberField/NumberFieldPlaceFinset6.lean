module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace85

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_5258
open NumberField aux_sym_5167.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def aux_decl_59 (z : AuxStruct13 L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma iff_of_place_finset_lem {z : AuxStruct13 L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ aux_decl_59 z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold aux_decl_59
  rw [Finset.mem_filter]

private lemma nonempty_of_place_finset_lem {z : AuxStruct13 L F} {S Ξ : Finset L} {w : FinitePlace F} (h_step_53136 : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (aux_decl_59 z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, iff_of_place_finset_lem.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := h_step_53136
    exact ⟨u, iff_of_place_finset_lem.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem aux_lem_20701 : numberFieldPlaceDerivationDef := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E h_step_53136 aux_sym_6647 hunit h_step_41736
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (h_step_53136 i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (nonempty_of_place_finset_lem (z := z) (S := S) (w := w) (h_step_53136 i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have h_step_52258 : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have h_step_8802 : ∀ i w, b i w ∈ Ξ i := fun i w => (iff_of_place_finset_lem.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, h_step_52258 i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (aux_sym_6647 i _ (h_step_52258 i v))
  · exact (AbsoluteValue.pos_iff _).2 (aux_sym_6647 i _ (h_step_8802 i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (aux_sym_6647 i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (h_step_8802 i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (iff_of_place_finset_lem.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact h_step_41736 a b h_step_52258 h_step_8802 fun w hS i => (iff_of_place_finset_lem.1 (hb i w).1).2 hS

end aux_sym_5167.aux_sym_9420.aux_sym_5258
