module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1266DetSumExistsPart2

@[expose] public section

open Finset Polynomial

namespace PlacedTensorLiouville.CoreArithmeticNs1266

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

noncomputable def coreArithmeticDef_1218 {M N : Type} [DecidableEq N] [Zero N] (W : Finset V)
    (t : ∀ v, X v × M → N → ℚ[X]) (v : V)
    (a : X v × M) (b : X v × N) : ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0

theorem prod_prop_of_sum_lem_4 {M N : Type} [Fintype N] [DecidableEq N] [Zero N] {W : Finset V} {q : V}
    (hq : q ∈ W) (t : ∀ v, X v × M → N → ℚ[X]) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v × M) :
    ∑ z : ∀ v, X v × N, (∏ v, coreArithmeticDef_1218 W t v (x v) (z v)) * C (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := N) W) z) =
      (∑ ρ : N, ∏ v ∈ W, t v (x v) ρ) * C (T fun v => (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v => ((x v).1, if v ∈ W then ρ else 0))
    (fun ρ ρ' h => by simpa [hq] using congrFun h q) _ _ (fun z hz => ?_)
    fun ρ => by simp +contextual [coreArithmeticDef_1218, tensorKronecker, core_arithmetic_prop_lem_1934, Fintype.prod_ite_mem]).symm
  by_contra coeff_ne_zero_of_val_lem
  have h1 : ∀ v, coreArithmeticDef_1218 W t v (x v) (z v) ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    coeff_ne_zero_of_val_lem (by rw [prod_eq_zero (mem_univ v) core_arithmetic_eq_lem_15176, zero_mul])
  have hu : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
    by_contra h
    exact coeff_ne_zero_of_val_lem (by simp [tensorKronecker, core_arithmetic_prop_lem_1934, h])
  refine hz ⟨(z q).2, funext fun v => ?_⟩
  have h1 := h1 v
  by_cases core_arithmetic_eq_lem_15176 : v ∈ W
  · have h3 : (z v).1 = (x v).1 := by
      by_contra h
      exact h1 (by simp [coreArithmeticDef_1218, core_arithmetic_eq_lem_15176, h])
    ext <;> simp [core_arithmetic_eq_lem_15176, h3, hu v core_arithmetic_eq_lem_15176 q hq]
  · have h3 : z v = ((x v).1, 0) := by
      by_contra h
      exact h1 (by simp [coreArithmeticDef_1218, core_arithmetic_eq_lem_15176, h])
    simp [core_arithmetic_eq_lem_15176, h3]

noncomputable def tensor_liouville_eq_lem_910 {M : ℕ} (N D : ℕ) (q s₀ : V) (c : ∀ v, X v → Fin M) (v : V)
    (a : X v × Fin M) (ρ : Fin N) :
    ℚ[X] :=
  if v = q then C ((norm_le_lem_1096 ρ).coeff (a.2 + D)) * Polynomial.X ^ (M - a.2) ^ 2
  else (if v = s₀ then C (coreArithmeticDef_22 ρ ^ (c v a.1 : ℕ)) *
      Polynomial.X ^ (c v a.1 * (M + 2 * D + (M - c v a.1))) else 1) *
    (tendstoCardNcardDef D s₀ v a.2).comp (C (coreArithmeticDef_22 ρ) * Polynomial.X ^ (2 * (M - c v a.1)))

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem poly_coeff_prod_mem_lem_6 {M : ℕ} (N D : ℕ) {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) {τ : Fin M} (hτ : ∀ s ∈ S, c s (x s).1 = τ) (ρ : Fin N) :
    ∏ v ∈ insert q S, tensor_liouville_eq_lem_910 N D q s₀ c v (x v) ρ =
      C ((norm_le_lem_1096 ρ).coeff ((x q).2 + D)) * Polynomial.X ^ (M - (x q).2) ^ 2 *
        (C (coreArithmeticDef_22 ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) *
          (∏ s ∈ S, tendstoCardNcardDef D s₀ s (x s).2).comp (C (coreArithmeticDef_22 ρ) * Polynomial.X ^ (2 * (M - τ)))) := by
  rw [prod_insert hq, tensor_liouville_eq_lem_910, if_pos rfl, prod_congr rfl fun s hs' => by
    rw [tensor_liouville_eq_lem_910, if_neg (ne_of_mem_of_not_mem hs' hq), hτ s hs'], prod_mul_distrib, prod_ite_eq',
    if_pos hs, Polynomial.prod_comp]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem card_coeff_sum_mem_lem {M : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D : ℕ}
    (hD : D = (S.erase s₀).card * M) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin (2 * S.card * M + 1), ∏ v ∈ insert q S,
        tensor_liouville_eq_lem_910 (2 * S.card * M + 1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ s ∈ S, c s (x s).1 = τ := ⟨_, fun s h => hc s h s₀ hs⟩
  have h1 : (∏ s ∈ S, tendstoCardNcardDef D s₀ s (x s).2).natDegree ≤ 2 * D := by
    subst hD
    exact card_nat_deg_prod_le_lem_14 hs _
  have hk := card_erase_add_one hs
  have hQ : (τ : ℕ) + (∏ s ∈ S, tendstoCardNcardDef D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    rw [← hk]
    nlinarith [τ.is_lt]
  rw [sum_congr rfl fun ρ _ => poly_coeff_prod_mem_lem_6 _ D hq hs c x hτ ρ,
    coeff_sum_eq_of_nat_deg_lem_2 τ.is_lt.le (x q).2.is_lt.le _ hQ hi, ite_and, hD, card_coeff_prod_mem_lem hs]
  refine if_congr Iff.rfl (if_congr ⟨fun h u hu => (hτ u hu).trans (Fin.ext h),
    fun h => congrArg Fin.val ((hτ s₀ hs).symm.trans (h s₀ hs))⟩ (by congr) rfl) rfl

end PlacedTensorLiouville.CoreArithmeticNs1266
