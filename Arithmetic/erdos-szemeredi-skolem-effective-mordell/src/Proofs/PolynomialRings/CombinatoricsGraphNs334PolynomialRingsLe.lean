import Proofs.PolynomialRings.CombinatoricsGraphNs334MvpolyPolyEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334Mono

namespace CombinatoricsGraphNs334

open Complex MvPolynomial

private theorem polynomial_rings_le_lem_1380 (b n : ℕ) :
    (n + 1) * (b * (2 * (b * b + b * b) * (n + 1)) ^ 3 ^ n) ≤ (2 * b * (n + 1 + 1)) ^ 3 ^ (n + 1) := by
  rw [pow_succ' 3, pow_mul, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow (n := 3 ^ n) (by positivity) _)).trans ?_
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ _
  calc (n + 1) * b * (2 * (b * b + b * b) * (n + 1)) = b ^ 3 * (4 * (n + 1) ^ 2) := by ring
    _ ≤ b ^ 3 * (8 * (n + 1 + 1) ^ 3) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (n ^ 3)])
    _ = _ := by ring

theorem card_sum_ne_zero_lem_2 {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, CombinatoricsGraphNs712 b (A r u)) {q : υ → ℂ} (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s)
    (coeff_ne_zero_of_val_lem : q o ≠ 0) : ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      ∀ u, CombinatoricsGraphNs712 ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u) := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right coeff_ne_zero_of_val_lem, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .mvpoly_poly_eq_lem_20]
    push Not at hp
    obtain ⟨r₀, u₀, h_ne_zero_hyp_810, finrank_le_lem_38, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem h_ne_zero_hyp_810, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ h_ne_zero_hyp_810).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ h_ne_zero_hyp_810).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).mvpoly_poly_eq_lem_14)
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ h_ne_zero_hyp_810] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨finrank_le_lem_38.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [finrank_le_lem_38.symm, hp, hc₂], fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ h_ne_zero_hyp_810, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine CombinatoricsGraphNs712.mono ?_ (polynomial_rings_le_lem_1380 b n)
      beta_reduce
      split_ifs
      · refine (CombinatoricsGraphNs712.core_arithmetic_prop_lem_8 fun v core_arithmetic_eq_lem_15176 => (hA r₀ v (Finset.mem_of_mem_erase core_arithmetic_eq_lem_15176)).mul (hc₃ v)).mvpoly_poly_eq_lem_14.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ h_ne_zero_hyp_810).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)

private theorem deg_eq_of_mvpoly_poly_lem_18 {τ : Type} {P : MvPolynomial τ ℂ} {n : ℕ} (hP : P.IsHomogeneous n)
    {d : τ →₀ ℕ} (hd : d ∈ P.support) : d.degree = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact hP (mem_support_iff.1 hd)

theorem card_supp_le_of_mvpoly_poly_lem_30 {τ : Type} [Fintype τ] {B : ℕ} (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (abelianHeightsDef_650 B)) : P.support.card ≤ abelianHeightsDef_52 B := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : τ => Finset.range (abelianHeightsDef_650 B + 1))
    (fun (d : τ →₀ ℕ) i => d i) (fun d hd => ?_) fun _ _ _ _ k => Finsupp.ext (congrFun k)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    exact (deg_eq_of_mvpoly_poly_lem_18 hP hd).symm ▸ Finsupp.le_degree i d
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hτ

private theorem coeff_sum_mem_lem_18 {σ τ : Type} (a : τ → MvPowerSeries σ ℂ) (s : Finset (τ →₀ ℕ)) (c : (τ →₀ ℕ) → ℂ)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (aeval a (∑ u ∈ s, monomial u (c u))) =
      ∑ u ∈ s, MvPowerSeries.coeff d (aeval a (monomial u (1 : ℂ))) * c u := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_one (c u), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

theorem System.mvpoly_poly_coeff_ne_zero_lem_6 {σ ι S τ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype τ] {B : ℕ}
    (X : System σ ι S B) (coeff_ne_zero_of_val_lem : X.cone_2.Nonempty) (y : τ → ι) (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (abelianHeightsDef_650 B)) (h : ∀ p ∈ X.cone_2, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ}
    (he : P.coeff e ≠ 0) : ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (abelianHeightsDef_650 B) ∧ Q.coeff e ≠ 0 ∧
      (∀ d, CombinatoricsGraphNs712 (abelianHeightsDef_400 B) (Q.coeff d)) ∧ ∀ p ∈ X.cone_2, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := card_sum_ne_zero_lem_2 (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * abelianHeightsDef_650 B})
    P.support (b := (B ^ 2 * abelianHeightsDef_650 B + 2) ^ (2 * B * abelianHeightsDef_650 B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.core_arithmetic_eq_lem_24118 r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (card_coeff_deg_prop_lem (fun o => X.coeff_deg_prop_lem r.1 (y o)) u r.2.1).mono (by
      rw [deg_eq_of_mvpoly_poly_lem_18 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.card_abs_ne_zero_lem_2; omega)))
    (q := P.coeff) (fun r => by
      rw [← coeff_sum_mem_lem_18, ← P.as_sum, ← aeval_rename,
        X.mvpoly_poly_iff_lem_6 coeff_ne_zero_of_val_lem fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (abelianHeightsDef_650 B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (deg_eq_of_mvpoly_poly_lem_18 hP hu)
  have matrix_linear_eq_lem_10524 (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [matrix_linear_eq_lem_10524, ite_eq_left (mem_support_iff.2 he)], fun d => ?_, fun p hp => ?_⟩
  · rw [matrix_linear_eq_lem_10524]
    split_ifs
    · have hl := card_supp_le_of_mvpoly_poly_lem_30 hτ hP
      refine (hc₃ d).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
    · exact .mvpoly_poly_eq_lem_20
  · refine (eval_rename y p _).symm.trans (X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, coeff_sum_mem_lem_18]
    exact hc₁ (s, ⟨d, hd⟩)

end CombinatoricsGraphNs334
