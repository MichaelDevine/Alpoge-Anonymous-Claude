module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExpLe598
import Proofs.MatrixLinear.WalshCayleyExpanderCoreArithmeticExistsPart2
import Proofs.CoreArithmetic.WalshCayleyExpanderConvexMeasureLePart2
import Proofs.CombinatoricsGraph.WalshCayleyExpanderMvpolyPolyDerivPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ExpanderPlaquetteDuality
open PlaquetteModels

private theorem exp_le_lem_668 {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open WalshCayleyExpander in
private theorem matrix_linear_prop_lem_70
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (matrix_eq_zero_lem_168 : J ≤ 2 ^ n)
    (h : TensorLiouvilleNs62 (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (tensorPower n (mvpolyPolyDerivDef_50 π (Fin (2 ^ β)))) (tensorPower n (IsTensorLiouvilleEqPred2 en (Fin (2 ^ l))))) :
    DyadicSignedPlaquetteExpansion (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (HasBoundedEdgeChannelSignFactorization en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => tensor_liouville_eq_lem_504 (en := en) (A j) r
  have key : ∀ x, tensorPower n (mvpolyPolyDerivDef_50 π (Fin (2 ^ β))) (fun v => r v (x v)) = mvpolyPolyDerivDef_50 π _ x :=
    fun x => combinatorics_graph_eq_lem_268 π e x
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).norm_abs_le_of_card_lem x
  have h_step_hyp_58940 : ∀ j, HasBoundedEdgeChannelSignFactorization en (fun _ => l * n) (t j) := fun j =>
    tensor_liouville_iff_lem_50.2 ((ht j).tensor_liouville_prop_of_card_lem_4 (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine DyadicSignedPlaquetteExpansion.sum_eq_lem_34 (CoreArithmeticNs3170 := HasBoundedEdgeChannelSignFactorization en fun _ => l * n) (fun t s ht => ?_)
    (core_arithmetic_prop_of_abs_sum_lem_4 (b := l * n * Fintype.card P + n)
      (tensor_liouville_iff_lem_50.2 card_abs_le_lem) (by positivity) t
      h_step_hyp_58940
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) matrix_eq_zero_lem_168
      fun x => ?_)
  · simpa [add_one_mul] using WalshCayleyExpander.sum_mem_lem_2132 hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => supp_coeff_le_of_mvpoly_poly_lem_80 x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_eq_zero_lem_168) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', mvpolyPolyDerivDef_50] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open WalshCayleyExpander in
private theorem matrix_linear_le_lem_1144
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : CoreArithmeticNs2010 IsCoreArithmeticExistsPred340 (mvpolyPolyDerivDef_50 π (Fin (2 ^ β))) (IsTensorLiouvilleEqPred2 en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      DyadicSignedPlaquetteExpansion (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (HasBoundedEdgeChannelSignFactorization en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have core_arithmetic_le_lem_1142 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have matrix_eq_lem_224 : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, matrix_eq_zero_lem_168, A, hh, Z, hA⟩ := H _ hK n matrix_eq_lem_224 (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at matrix_eq_zero_lem_168
  refine matrix_linear_prop_lem_70 hc π hC' core_arithmetic_le_lem_1142 (by exact_mod_cast matrix_eq_zero_lem_168) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := exp_le_lem_668 (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

theorem matrix_linear_eq_lem_9210 (h : ¬ HasStrictFourCycleDiagonalCost IsCoreArithmeticExistsPred340) : LinearCapacityExpanderRouting := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, h_mem_hyp_2074, hg⟩ := WalshCayleyExpander.submodule_abs_iff_lem a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → MatrixLinearNs1124) × Fin (4 ^ a) → Bool → Fin (a * a) → MatrixLinearNs1124 :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => matrix_linear_le_lem_1144 (en := en)
    (fun S hS => WalshCayleyExpander.matrix_linear_prop_of_abs_lem_22 hD hg S fun u p => hS (u, p)) π
    (WalshCayleyExpander.combinatorics_graph_prop_of_abs_lem_30 h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, h_mem_hyp_2074, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → MatrixLinearNs1124) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end ExpanderPlaquetteDuality

end PlacedTensorLiouville
