module

public import Proofs.CoreArithmetic.IsSubadditiveTensorNormCoreArithmeticNs1620

@[expose] public section

open Finset

namespace PlacedTensorLiouville.IsSubadditiveTensorNorm

open CoreArithmeticNs414

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem core_arithmetic_prop_lem_3612 {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    CoreArithmeticNs1646 (sum_eq_lem_390 (X := fun _ : κ => X) fun _ => T) (tensorPower (Fintype.card κ) T) :=
  CoreArithmeticNs1646.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem sum_eq_lem_34 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    CoreArithmeticNs1646 (sum_eq_lem_390 fun i => tensorPower (n i) (tensorKronecker (tensorPower (a i) S) (tensorPower (c i) T)))
      (tensorKronecker (tensorPower (∑ i, n i * a i) S) (tensorPower (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine CoreArithmeticNs1646.trans (CoreArithmeticNs1646.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((core_arithmetic_prop_lem_3612 S).tensorKronecker (core_arithmetic_prop_lem_3612 T))
  simp only [sum_eq_lem_390, tensorPower, tensorKronecker, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def count_2 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_eq_lem_934 {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, count_2 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [count_2]

theorem sum_exists_lem_104 {j : ℕ} (ω : Fin j → ι) : ∑ i, count_2 ω i = j := by
  simpa using sum_eq_lem_934 ω fun _ => 1

theorem core_arithmetic_prop_lem_3360 {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (count_2 ω i) → X v, ∀ x,
      sum_eq_lem_390 (X := fun _ => X) (fun l => B (ω l)) x = sum_eq_lem_390 (fun i => tensorPower (count_2 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [sum_eq_lem_390, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem exp_prop_lem_2 {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    CoreArithmeticNs2092 (Real.exp (sum_le_lem_8 T * n)) (tensorPower m T) (tensorPower n T) := by
  refine (CoreArithmeticNs2092.core_arithmetic_prop_of_abs_lem_12 hT.1 hT.2 (abs_le_lem_2458 T) h).mono ((exp_le_of_log_prime_lem (abs_le_lem_658 T) _).trans ?_)
  gcongr
  exacts [abs_le_lem_658 T, Nat.sub_le _ _]

theorem CoreArithmeticNs1620.IsSumProdMemPred2 {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), CoreArithmeticNs1620 (K i * Real.exp (η * n)) (H ^ n) (tensorPower n (B i)) (tensorPower n (tensorKronecker (tensorPower (a i) S) (tensorPower (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    CoreArithmeticNs1620 ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (sum_le_lem_8 S * α) * Real.exp (sum_le_lem_8 T * β)))
      (sum_eq_lem_390 (X := fun _ => X) fun l => B (ω l)) (tensorKronecker (tensorPower α S) (tensorPower β T)) := by
  obtain ⟨g, hg⟩ := core_arithmetic_prop_lem_3360 ω B
  rw [← sum_eq_lem_934] at hα hβ
  have key := (((CoreArithmeticNs1620.sum_eq_lem_390 fun i => h i (count_2 ω i)).core_arithmetic_eq_lem_3610 (sum_eq_lem_34 S T _ a c)).core_arithmetic_eq_lem_5864
    ((exp_prop_lem_2 hS hα).tensorKronecker (exp_prop_lem_2 hT hβ))).core_arithmetic_prop_lem_12 g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, sum_exists_lem_104] at key

end PlacedTensorLiouville.IsSubadditiveTensorNorm
