module

public import Proofs.CoreArithmetic.CoreArithmeticNs70CoreArithmetic2290

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J WittSubspaceNs754 Kg : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kg]

def IsMvpolyPolyEqPred34 {L : Type} (c : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma combinatorics_graph_le_lem_1572 {σ : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg) → F) → J × Fin η → F,
    CoreArithmeticNs2252 (η * (10 ^ 8 * card J * (card WittSubspaceNs754 + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, convexMeasureDef_100 (fun j k => c (j, .inl k)) →
      (∀ i j, IsCoreArithmeticEqPred4 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, core_arithmetic_eq_lem_23790, hcol⟩ := ih
    obtain ⟨bit, h_step_hyp_50870, h_mem_hyp_2062⟩ := convex_measure_prop_lem (WittSubspaceNs754 := WittSubspaceNs754) (Kg := Kg ⊕ Fin η) matrix_eq_zero_lem_168
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (IsMvpolyPolyEqPred34 c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_614 core_arithmetic_eq_lem_23790 (Sum.map id fun p => (p.1, p.2.succ))) (tensor_liouville_eq_lem_614 h_step_hyp_50870 (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => core_arithmetic_eq_lem_7614 ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          IsMvpolyPolyEqPred34 (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h_mem_hyp_2062 (IsMvpolyPolyEqPred34 c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨mvpoly_poly_eq_lem_1986 i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := polynomial_rings_eq_lem_4406 (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [IsMvpolyPolyEqPred34, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma core_arithmetic_le_lem_5890 {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
