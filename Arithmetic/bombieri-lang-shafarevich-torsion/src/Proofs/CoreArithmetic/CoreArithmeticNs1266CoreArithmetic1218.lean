module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1266DetSumExists

@[expose] public section

open Finset Polynomial

namespace PlacedTensorLiouville.CoreArithmeticNs1266

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

noncomputable def coreArithmeticDef_1218 {M N : Type} [DecidableEq N] [Zero N] (W : Finset V) (t : ∀ v, X v × M → N → ℚ[X]) (v : V)
    (a : X v × M) (b : X v × N) : ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0

theorem prod_prop_of_sum_lem_4 {M N : Type} [Fintype N] [DecidableEq N] [Zero N] {W : Finset V} {q : V} (hq : q ∈ W)
    (t : ∀ v, X v × M → N → ℚ[X]) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v × M) :
    ∑ z : ∀ v, X v × N, (∏ v, coreArithmeticDef_1218 W t v (x v) (z v)) * C (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := N) W) z) =
      (∑ ρ : N, ∏ v ∈ W, t v (x v) ρ) * C (T fun v => (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v => ((x v).1, if v ∈ W then ρ else 0)) (fun ρ ρ' h => ?_) _ _
    (fun z hz => ?_) fun ρ => ?_).symm
  · simpa [hq] using congrFun h q
  · by_contra h0
    have h1 : ∀ v, coreArithmeticDef_1218 W t v (x v) (z v) ≠ 0 := fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) v (mem_univ v)
    have h2 : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
      by_contra h
      simp [tensorKronecker, core_arithmetic_prop_lem_1934, h] at h0
    refine hz ⟨(z q).2, funext fun v => ?_⟩
    have h3 := h1 v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ W
    · have h4 : (z v).1 = (x v).1 := by
        by_contra h
        simp [coreArithmeticDef_1218, core_arithmetic_eq_lem_15176, h] at h3
      simp only [core_arithmetic_eq_lem_15176, ite_true]
      exact Prod.ext h4.symm (h2 q hq v core_arithmetic_eq_lem_15176)
    · have h4 : z v = ((x v).1, 0) := by
        by_contra h
        simp [coreArithmeticDef_1218, core_arithmetic_eq_lem_15176, h] at h3
      simp only [core_arithmetic_eq_lem_15176, ite_false, h4]
  · have hu : core_arithmetic_prop_lem_1934 (A := N) W (fun v => if v ∈ W then ρ else 0) = 1 :=
      ite_eq_left fun u hu v core_arithmetic_eq_lem_15176 => by simp only [hu, core_arithmetic_eq_lem_15176, ite_true]
    simp only [tensorKronecker, hu, mul_one]
    congr 1
    rw [← prod_ite_mem_eq]
    refine prod_congr rfl fun v _ => ?_
    by_cases core_arithmetic_eq_lem_15176 : v ∈ W <;> simp [coreArithmeticDef_1218, core_arithmetic_eq_lem_15176]

noncomputable def tensor_liouville_eq_lem_910 {M : ℕ} (N D : ℕ) (q s₀ : V) (c : ∀ v, X v → Fin M) (v : V) (a : X v × Fin M) (ρ : Fin N) :
    ℚ[X] :=
  if v = q then C ((norm_le_lem_1096 ρ).coeff (a.2 + D)) * Polynomial.X ^ (M - a.2) ^ 2
  else (if v = s₀ then C (coreArithmeticDef_22 ρ ^ (c v a.1 : ℕ)) * Polynomial.X ^ (c v a.1 * (M + 2 * D + (M - c v a.1))) else 1) *
    (tendstoCardNcardDef D s₀ v a.2).comp (C (coreArithmeticDef_22 ρ) * Polynomial.X ^ (2 * (M - c v a.1)))

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem poly_coeff_prod_mem_lem_6 {M : ℕ} (N D : ℕ) {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S) (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) {τ : Fin M} (hτ : ∀ s ∈ S, c s (x s).1 = τ) (ρ : Fin N) :
    ∏ v ∈ insert q S, tensor_liouville_eq_lem_910 N D q s₀ c v (x v) ρ =
      C ((norm_le_lem_1096 ρ).coeff ((x q).2 + D)) * Polynomial.X ^ (M - (x q).2) ^ 2 *
        (C (coreArithmeticDef_22 ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) *
          (∏ s ∈ S, tendstoCardNcardDef D s₀ s (x s).2).comp (C (coreArithmeticDef_22 ρ) * Polynomial.X ^ (2 * (M - τ)))) := by
  rw [prod_insert hq, tensor_liouville_eq_lem_910, ite_eq_left rfl, Polynomial.prod_comp]
  congr 1
  have h : ∀ s ∈ S, tensor_liouville_eq_lem_910 N D q s₀ c s (x s) ρ =
      (if s = s₀ then C (coreArithmeticDef_22 ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) else 1) *
        (tendstoCardNcardDef D s₀ s (x s).2).comp (C (coreArithmeticDef_22 ρ) * Polynomial.X ^ (2 * (M - τ))) := fun s hs => by
    rw [tensor_liouville_eq_lem_910, ite_eq_right (ne_of_mem_of_not_mem hs hq), hτ s hs]
  rw [prod_congr rfl h, prod_mul_distrib, prod_ite_eq', ite_eq_left hs]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem card_coeff_sum_mem_lem {M : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S) (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D : ℕ}
    (hD : D = (S.erase s₀).card * M) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin (2 * S.card * M + 1), ∏ v ∈ insert q S, tensor_liouville_eq_lem_910 (2 * S.card * M + 1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  have IsPolyCoeffNatDegLePred6 : (c s₀ (x s₀).1 : ℕ) + (∏ s ∈ S, tendstoCardNcardDef D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    have h1 := card_nat_deg_prod_le_lem_14 hs fun s => (x s).2
    have h2 := (c s₀ (x s₀).1).2
    rw [← hD] at h1
    rw [← card_erase_add_one hs, mul_assoc, add_mul, ← hD]
    omega
  simp only [poly_coeff_prod_mem_lem_6 _ D hq hs c x fun s h => hc s h s₀ hs]
  rw [coeff_sum_eq_of_nat_deg_lem_2 (c s₀ (x s₀).1).2.le (x q).2.2.le _ IsPolyCoeffNatDegLePred6 hi]
  subst hD
  have hτ : (c s₀ (x s₀).1 : ℕ) = (x q).2 ↔ ∀ u ∈ S, c u (x u).1 = (x q).2 :=
    ⟨fun h u hu => (hc u hu s₀ hs).trans (Fin.ext h), fun h => congrArg Fin.val (h s₀ hs)⟩
  simp only [card_coeff_prod_mem_lem hs fun s => (x s).2, ite_and, hτ]
  split_ifs <;> rfl

end PlacedTensorLiouville.CoreArithmeticNs1266
