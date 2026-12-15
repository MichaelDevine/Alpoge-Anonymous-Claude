module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExpLe274
import Proofs.MatrixLinear.WalshCayleyExpanderCoreArithmeticExists
import Proofs.CoreArithmetic.WalshCayleyExpanderConvexMeasureLe
import Proofs.CombinatoricsGraph.WalshCayleyExpanderMvpolyPolyDeriv

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ExpanderPlaquetteDuality
open PlaquetteModels

theorem submodule_abs_iff_lem (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → MatrixLinearNs1124, Submodule.span MatrixLinearNs1124 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → MatrixLinearNs1124) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → MatrixLinearNs1124) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  WalshCayleyExpander.submodule_abs_iff_lem a

theorem sum_mem_lem_2132 {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {CoreArithmeticNs2748 : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (matrix_eq_zero_lem_168 : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, CoreArithmeticNs2748 v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, HasBoundedEdgeChannelSignFactorization en (fun _ => l) (t j)) :
    HasBoundedEdgeChannelSignFactorization en (fun _ => l + w) (∑ j ∈ s, t j) :=
  WalshCayleyExpander.sum_mem_lem_2132 hc matrix_eq_zero_lem_168 t s ht

private theorem exp_le_lem_668 {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open WalshCayleyExpander in
private theorem matrix_linear_prop_lem_70
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (matrix_eq_zero_lem_168 : J ≤ 2 ^ n)
    (h : TensorLiouvilleNs62 (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (tensorPower n (mvpolyPolyDerivDef_50 π (Fin (2 ^ β))))
      (tensorPower n (IsTensorLiouvilleEqPred2 en (Fin (2 ^ l))))) :
    DyadicSignedPlaquetteExpansion (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (HasBoundedEdgeChannelSignFactorization en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => tensor_liouville_eq_lem_504 (A j) fun _ => r
  have h_step_hyp_58940 : ∀ j, HasBoundedEdgeChannelSignFactorization en (fun _ => l * n) (t j) := fun j =>
    tensor_liouville_iff_lem_50.2 ((ht j).tensor_liouville_prop_of_card_lem_4 (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have witt_subspace_eq_zero_lem_174 : HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    tensor_liouville_iff_lem_50.2 card_abs_le_lem
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine DyadicSignedPlaquetteExpansion.sum_eq_lem_34 (J := 2 ^ n) (fun t s ht => sum_mem_lem_2132 en hc le_rfl t s ht) ?_
  refine core_arithmetic_prop_of_abs_sum_lem_4 (b := l * n * Fintype.card P + n) witt_subspace_eq_zero_lem_174 (by positivity) t h_step_hyp_58940 e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) matrix_eq_zero_lem_168 fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (tensor_liouville_iff_lem_50.1 (h_step_hyp_58940 j)).norm_abs_le_of_card_lem x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast matrix_eq_zero_lem_168
  · have := h fun v => r (x v)
    simp only [hA, r, combinatorics_graph_eq_lem_268] at this
    simpa [mvpolyPolyDerivDef_50, apply_ite] using this

open WalshCayleyExpander in
private theorem matrix_linear_le_lem_1144
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : CoreArithmeticNs2010 IsCoreArithmeticExistsPred340 (mvpolyPolyDerivDef_50 π (Fin (2 ^ β))) (IsTensorLiouvilleEqPred2 en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      DyadicSignedPlaquetteExpansion (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (HasBoundedEdgeChannelSignFactorization en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have core_arithmetic_le_lem_1142 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have h_step_hyp_44540 : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, matrix_eq_zero_lem_168, A, e, Z, hA⟩ := h _ hs n h_step_hyp_44540 (1 / 2 ^ (C' * n))
  refine matrix_linear_prop_lem_70 hc π hC' core_arithmetic_le_lem_1142 (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at matrix_eq_zero_lem_168
    exact_mod_cast matrix_eq_zero_lem_168
  · refine le_trans (le_of_eq ?_) (exp_le_lem_668 (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem matrix_linear_eq_lem_9210 (h : ¬ HasStrictFourCycleDiagonalCost IsCoreArithmeticExistsPred340) : LinearCapacityExpanderRouting := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, h_mem_hyp_2074, matrix_linear_eq_lem_5150⟩ := submodule_abs_iff_lem a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → MatrixLinearNs1124) × Fin (4 ^ a) → Bool → Fin (a * a) → MatrixLinearNs1124 := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → MatrixLinearNs1124) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => WalshCayleyExpander.matrix_linear_prop_of_abs_lem_22 hD matrix_linear_eq_lem_5150 S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => matrix_linear_le_lem_1144 hc π (WalshCayleyExpander.combinatorics_graph_prop_of_abs_lem_30 h en matrix_linear_eq_lem_5150 π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, h_mem_hyp_2074, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end ExpanderPlaquetteDuality

end PlacedTensorLiouville
