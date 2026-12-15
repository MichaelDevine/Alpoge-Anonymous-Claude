module

public import Proofs.CoreArithmetic.PlaceAbsExistsPred166
import Proofs.CombinatoricsGraph.PlaquetteModelsSum8

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J : Type} [Fintype J] {n : ℕ}

def CoreArithmeticNs1536 {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma core_arithmetic_eq_lem_4922 {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, CoreArithmeticNs1536 e fun s => c (σ c s)) ∧
      TensorLiouvilleNs122 (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        propIndicator (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let matrix_linear_eventually_of_submodule_lem_4 := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => matrixDef_726 fun i => c (e.symm p) (matrix_linear_eventually_of_submodule_lem_4 i)
  obtain ⟨L, r, h1, h2, h3⟩ := combinatorics_graph_exists_lem_340 (n := n) matrix_linear_eventually_of_submodule_lem_4 hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => matrixDef_726 fun i => r (matrix_linear_eventually_of_submodule_lem_4 i)) k
    have := inj_eq_lem_192 (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (matrix_linear_eventually_of_submodule_lem_4.surjective.forall.2 (congrFun this))
  have h4 := combinatorics_graph_prop_lem_60 (J := Bool × Fin (n + 1)) (WittSubspaceNs754 := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : TensorLiouvilleNs122 _ (CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4) := tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (h2.mul (h4.comp h1))) h3
  refine (tensor_liouville_eq_lem_614 h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => core_arithmetic_eq_lem_7614 ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have polynomial_rings_le_lem_1128 : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have polynomial_rings_le_lem_1056 := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {CoreArithmeticNs3170 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma CoreArithmeticNs3234.finrank_abs_zmod_ne_zero_lem [Nonempty J] (h : CoreArithmeticNs3234 Kv s CoreArithmeticNs3170 φ) (k : J → Option (Fin b) → F) :
    CombinatoricsGraphNs392 Kv s (CoreArithmeticNs3170 k) (φ k) :=
  TensorLiouvilleNs122.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.const _])

lemma CoreArithmeticNs3234.sorted (h : CoreArithmeticNs3234 Kv s CoreArithmeticNs3170 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : TensorLiouvilleNs122 s' fun x : Bool × J × Option (Fin b) → F =>
      propIndicator (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    CombinatoricsGraphNs392 Kv (card J * (b + 1) + (s' + s)) (fun c => CoreArithmeticNs3170 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end PlacedTensorLiouville.PlaquetteModels.Place
