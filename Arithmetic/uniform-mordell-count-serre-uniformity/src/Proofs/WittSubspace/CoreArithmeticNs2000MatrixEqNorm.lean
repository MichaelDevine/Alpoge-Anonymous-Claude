module
public import Proofs.WittSubspace.CoreArithmeticNs2000InfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000
open NumberField Arithmetic2.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def matrix_eq_of_norm_lem (z : CoreArithmeticNs62 L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma witt_subspace_iff_of_fin_place_lem {z : CoreArithmeticNs62 L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ matrix_eq_of_norm_lem z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold matrix_eq_of_norm_lem
  rw [Finset.mem_filter]

private lemma witt_subspace_nonempty_of_fin_place_lem {z : CoreArithmeticNs62 L F} {S Ξ : Finset L} {w : FinitePlace F} (h_step_hyp_60028 : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (matrix_eq_of_norm_lem z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, witt_subspace_iff_of_fin_place_lem.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := h_step_hyp_60028
    exact ⟨u, witt_subspace_iff_of_fin_place_lem.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem inf_place_fin_place_eq_lem_2 : InfPlaceFinPlaceStruct4 := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E h_step_hyp_60028 witt_subspace_eq_zero_lem_174 hunit h_step_hyp_47216
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (h_step_hyp_60028 i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (witt_subspace_nonempty_of_fin_place_lem (z := z) (S := S) (w := w) (h_step_hyp_60028 i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have h_step_hyp_59042 : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have h_step_hyp_10012 : ∀ i w, b i w ∈ Ξ i := fun i w => (witt_subspace_iff_of_fin_place_lem.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, h_step_hyp_59042 i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (witt_subspace_eq_zero_lem_174 i _ (h_step_hyp_59042 i v))
  · exact (AbsoluteValue.pos_iff _).2 (witt_subspace_eq_zero_lem_174 i _ (h_step_hyp_10012 i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (witt_subspace_eq_zero_lem_174 i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (h_step_hyp_10012 i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (witt_subspace_iff_of_fin_place_lem.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact h_step_hyp_47216 a b h_step_hyp_59042 h_step_hyp_10012 fun w hS i => (witt_subspace_iff_of_fin_place_lem.1 (hb i w).1).2 hS

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000
