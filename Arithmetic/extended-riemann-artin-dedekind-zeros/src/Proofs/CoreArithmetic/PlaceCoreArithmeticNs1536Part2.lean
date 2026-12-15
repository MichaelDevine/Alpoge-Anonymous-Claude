module
public import Proofs.CoreArithmetic.PlaceAbsExistsPred166
import Proofs.CoreArithmetic.PlaquetteModelsSum8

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
  classical
  let matrix_linear_eventually_of_submodule_lem_4 : Fin (card C) → C := (Fintype.equivFin C).symm
  let key : (J → C → F) → Fin (n + 1) → ℕ := fun c q => matrixDef_726 fun i => c (e.symm q) (matrix_linear_eventually_of_submodule_lem_4 i)
  refine ⟨fun c => (e.trans (Tuple.sort (key c))).trans e.symm, fun c => ?_, ?_⟩
  · intro s s' s'' h1 h2 h3
    simp only [Equiv.trans_apply] at h3 ⊢
    have hm := Tuple.monotone_sort (key c)
    have a1 := hm h1
    have a2 := hm h2
    simp only [Function.comp_apply] at a1 a2
    have a3 : key c (Tuple.sort (key c) (e s)) = key c (Tuple.sort (key c) (e s'')) := by
      simp only [key, h3]
    have polynomial_rings_le_lem_1128 : key c (Tuple.sort (key c) (e s')) = key c (Tuple.sort (key c) (e s)) := by
      have mvpoly_poly_eq_lem_1986 : key c (Tuple.sort (key c) (e s)) ≤ key c (Tuple.sort (key c) (e s')) := a1
      have polynomial_rings_eq_lem_4406 : key c (Tuple.sort (key c) (e s')) ≤ key c (Tuple.sort (key c) (e s'')) := a2
      omega
    have := inj_eq_lem_192 polynomial_rings_le_lem_1128
    funext t
    simpa [matrix_linear_eventually_of_submodule_lem_4] using congrFun this (Fintype.equivFin C t)
  · obtain ⟨L, r, hr, hL, hS⟩ := combinatorics_graph_exists_lem_340 (τ := T) matrix_linear_eventually_of_submodule_lem_4 hn
    have hP := combinatorics_graph_prop_lem_60 (J := Bool × Fin (n + 1)) (WittSubspaceNs754 := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1)
      (b := 8 * (T + 1)) (by simp) (by rw [pow_succ]; omega) (by simp; omega)
    have h1 := tensor_liouville_eq_lem_614 (tensor_liouville_prop_of_card_sum_lem (B := Fin (n + 1) × Fin T) (TensorLiouvilleNs122.mul hL (TensorLiouvilleNs122.comp hP hr)))
      fun q : Bool × Fin (n + 1) × C => (q.1, e.symm q.2.1, q.2.2)
    refine TensorLiouvilleNs122.mono h1 ?_ fun x => ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left n hC
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (n * T * T), Nat.zero_le (n * T * T * T), Nat.zero_le (T * T * T)]
    · rw [← hS]
      unfold CoreArithmeticNs636
      congr 1
      apply propext
      constructor
      · intro H s t
        simpa using H (e s) t
      · intro H p t
        simpa using H (e.symm p) t

variable {J' Kv : Type} {b s s' : ℕ} {CoreArithmeticNs3170 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma CoreArithmeticNs3234.finrank_abs_zmod_ne_zero_lem [Nonempty J] (h : CoreArithmeticNs3234 Kv s CoreArithmeticNs3170 φ) (k : J → Option (Fin b) → F) :
    CombinatoricsGraphNs392 Kv s (CoreArithmeticNs3170 k) (φ k) := by
  obtain ⟨i⟩ : Nonempty ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv)) := ⟨(.inl (Classical.arbitrary J), .inl none)⟩
  unfold CoreArithmeticNs3234 at h
  refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.comp h (g := fun x => Sum.elim x fun q => k q.1 q.2) ?_) le_rfl fun x => rfl
  rintro (j | q)
  · exact ⟨j, id, fun x => rfl⟩
  · exact ⟨i, fun _ => k q.1 q.2, fun x => rfl⟩

lemma CoreArithmeticNs3234.sorted (h : CoreArithmeticNs3234 Kv s CoreArithmeticNs3170 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : TensorLiouvilleNs122 s' fun x : Bool × J × Option (Fin b) → F =>
      propIndicator (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    CombinatoricsGraphNs392 Kv (card J * (b + 1) + (s' + s)) (fun c => CoreArithmeticNs3170 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  classical
  unfold CoreArithmeticNs3234 at h
  unfold CombinatoricsGraphNs392
  have h1 : TensorLiouvilleNs122 s' fun y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
      propIndicator (∀ s t, y (.inr (s, t)) = y (.inl (.inl (σ (fun a t => y (.inl (.inl a, .inl t))) s), .inl t))) :=
    tensor_liouville_eq_lem_614 h' (fun
      | (true, s, t) => .inr (s, t)
      | (false, a, t) => .inl (.inl a, .inl t) :
      Bool × J × Option (Fin b) → (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b))
  have e : Fintype.card (J × Option (Fin b)) = card J * (b + 1) := by simp
  rw [← e]
  refine card_eq_lem_180 (tensor_liouville_eq_lem_780 h1 h)
    (fun x q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2)) fun x matrix_det_ne_zero_of_lin_indep_lem_4 => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨H1, H2⟩
    obtain rfl : matrix_det_ne_zero_of_lin_indep_lem_4 = fun q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2) :=
      funext fun q => H1 q.1 q.2
    exact ⟨rfl, H2⟩
  · rintro ⟨rfl, H2⟩
    exact ⟨fun _ _ => rfl, H2⟩

end
end PlacedTensorLiouville.PlaquetteModels.Place
