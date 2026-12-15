module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs488CoreArithmeticNs1548Part2
public import Proofs.CoreArithmetic.PlaquetteModelsSum8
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

def IsWittSubspaceLtPred2 (e : J → J') (f : h_step_hyp_46564 → Kv) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ WittSubspaceNs754) ⊕ h_step_hyp_46564)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma combinatorics_graph_eq_of_inj_lem_8 {e : J → J'} (he : e.Injective) (f : h_step_hyp_46564 → Kv) (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F)
    (j k) :
    IsWittSubspaceLtPred2 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [IsWittSubspaceLtPred2, o, dite_true, he o.choose_spec]

lemma combinatorics_graph_eq_of_inj_surj_lem {e : J → J'} (he : e.Injective) {f : h_step_hyp_46564 → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) :
    CoreArithmeticInjNs2 y = CoreArithmeticInjNs2 (IsWittSubspaceLtPred2 e f y) := by
  rw [core_arithmetic_prop_lem_2592 (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (IsWittSubspaceLtPred2 e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [CoreArithmeticInjNs2, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [combinatorics_graph_eq_of_inj_lem_8 he] using h, rfl⟩
    · simp [IsWittSubspaceLtPred2, o] at h
  · intro _ i _
    refine ⟨fun b => combinatorics_graph_eq_of_inj_lem_8 he f y i _, fun k => combinatorics_graph_eq_of_inj_lem_8 he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [combinatorics_graph_eq_of_inj_lem_8 he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma combinatorics_graph_prop_lem_32 [Nonempty Kv] (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (core_arithmetic_eq_lem_15176 : card Kv ≤ v) :
    CoreArithmeticNs1548 (N * (5 * (h + τ) + 3)) (N * τ) (CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4)
      (CoreArithmeticInjNs2 (J := Fin (2 * N)) (WittSubspaceNs754 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := combinatorics_graph_exists_lem_174 (τ := τ) matrix_linear_eventually_of_submodule_lem_4 (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using core_arithmetic_eq_lem_15176)
  refine CoreArithmeticNs1548.target (CoreArithmeticNs1548.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (IsWittSubspaceLtPred2 e1 (Function.invFun e2))
    (fun _ => LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => .polynomialRingsDef_42 _) fun _ => .const 0)
    (combinatorics_graph_eq_of_inj_surj_lem e1.injective (Function.invFun_surjective e2.injective))

lemma combinatorics_graph_eq_lem_2166 [Nonempty I] [Nonempty Kv] (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (core_arithmetic_eq_lem_15176 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, AbelianHeightsNs16 (fun p => matrixDef_726 fun b => x (p, matrix_linear_eventually_of_submodule_lem_4 b)) (σ x)) ∧
      CoreArithmeticNs3448 (N * (5 * (h + τ) + 3)) (N * τ) (combinatoricsGraphDef_24 σ)
        (CoreArithmeticInjNs2 (J := Fin (2 * N)) (WittSubspaceNs754 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold CoreArithmeticNs3448
    refine ((combinatorics_graph_prop_lem_32 (n := n) matrix_linear_eventually_of_submodule_lem_4 (by omega) hN core_arithmetic_eq_lem_15176).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .polynomialRingsDef_42 _).congr fun x => core_arithmetic_eq_lem_7614 ?_
    simp [funext_iff, combinatoricsGraphDef_24, o.surjective.forall]

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
