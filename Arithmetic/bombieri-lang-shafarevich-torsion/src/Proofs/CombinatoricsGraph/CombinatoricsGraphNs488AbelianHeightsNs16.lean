module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs488CoreArithmeticNs1548
public import Proofs.CombinatoricsGraph.PlaquetteModelsSum8
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {I J J' WittSubspaceNs754 Kv h_step_hyp_46564 : Type}

def AbelianHeightsNs16 [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def combinatoricsGraphDef_24 (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def IsWittSubspaceLtPred2 (e : J → J') (f : h_step_hyp_46564 → Kv) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) (p : J' × ((Bool ⊕ WittSubspaceNs754) ⊕ h_step_hyp_46564)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma inj_eq_lem_486 [Nonempty J] (e : J → J') (f : h_step_hyp_46564 → Kv) (p : J' × ((Bool ⊕ WittSubspaceNs754) ⊕ h_step_hyp_46564)) : LinearRecurrenceNs152 (IsWittSubspaceLtPred2 e f · p) :=
  LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => .polynomialRingsDef_42 _) fun _ => .const _

lemma combinatorics_graph_eq_of_inj_lem_8 {e : J → J'} (he : e.Injective) (f : h_step_hyp_46564 → Kv) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) (j k) :
    IsWittSubspaceLtPred2 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [IsWittSubspaceLtPred2, dite_eq_left o, he o.choose_spec]

lemma combinatorics_graph_eq_of_inj_surj_lem {e : J → J'} (he : e.Injective) {f : h_step_hyp_46564 → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) :
    CoreArithmeticInjNs2 y = CoreArithmeticInjNs2 (IsWittSubspaceLtPred2 e f y) := by
  have h1 : CoreArithmeticInjNs2 y = CoreArithmeticInjNs2 fun p : J × ((Bool ⊕ WittSubspaceNs754) ⊕ h_step_hyp_46564) => y (p.1, p.2.map id f) := by
    simp only [CoreArithmeticInjNs2, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, core_arithmetic_prop_lem_2592 (K := Unit) (fun _ (p : J × ((Bool ⊕ WittSubspaceNs754) ⊕ h_step_hyp_46564)) => y (p.1, p.2.map id f)) (IsWittSubspaceLtPred2 e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (combinatorics_graph_eq_of_inj_lem_8 he ..).symm.trans hj, rfl⟩
    · simp [IsWittSubspaceLtPred2, o] at hj
  · intro _ i _
    simp only [combinatorics_graph_eq_of_inj_lem_8 he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma combinatorics_graph_prop_lem_32 [Nonempty Kv] (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (core_arithmetic_eq_lem_15176 : card Kv ≤ v) :
    CoreArithmeticNs1548 (N * (5 * (h + τ) + 3)) (N * τ) (CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4) (CoreArithmeticInjNs2 (J := Fin (2 * N)) (WittSubspaceNs754 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := combinatorics_graph_exists_lem_174 matrix_linear_eventually_of_submodule_lem_4 (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using core_arithmetic_eq_lem_15176)
  refine CoreArithmeticNs1548.target ⟨_, inferInstance, L, r, ?_, tensor_liouville_eq_lem_548 h2 ?_, h3, h1, h4⟩ _ (inj_eq_lem_486 e _)
    (combinatorics_graph_eq_of_inj_surj_lem e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma combinatorics_graph_eq_lem_2166 [Nonempty I] [Nonempty Kv] (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (core_arithmetic_eq_lem_15176 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, AbelianHeightsNs16 (fun p => matrixDef_726 fun b => x (p, matrix_linear_eventually_of_submodule_lem_4 b)) (σ x)) ∧
      CoreArithmeticNs3448 (N * (5 * (h + τ) + 3)) (N * τ) (combinatoricsGraphDef_24 σ) (CoreArithmeticInjNs2 (J := Fin (2 * N)) (WittSubspaceNs754 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((combinatorics_graph_prop_lem_32 matrix_linear_eventually_of_submodule_lem_4 (e.symm.trans_le hI) hN core_arithmetic_eq_lem_15176).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .polynomialRingsDef_42 _).congr fun x => core_arithmetic_eq_lem_7614 ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [combinatoricsGraphDef_24]

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
