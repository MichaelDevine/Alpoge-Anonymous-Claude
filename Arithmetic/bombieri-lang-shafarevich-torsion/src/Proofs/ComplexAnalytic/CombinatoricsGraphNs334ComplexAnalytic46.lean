import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphNs942
import Proofs.ComplexAnalytic.CombinatoricsGraphNs334ComplexAnalyticFinrank
import Proofs.ComplexAnalytic.SystemComplexAnalytic118
import Proofs.MatrixLinear.CombinatoricsGraphNs334MatrixLinearExists
import Proofs.PolynomialRings.CombinatoricsGraphNs334PolynomialRingsLe

namespace CombinatoricsGraphNs334

open MvPolynomial CoreArithmeticNs2522

open private polynomial_rings_le_lem_1380 deg_eq_of_mvpoly_poly_lem_18 coeff_sum_mem_lem_18 from Proofs.PolynomialRings.CombinatoricsGraphNs334PolynomialRingsLe

section

variable {σ : Type} (O : Subring ℂ)

def complexAnalyticDef_46 (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {a | ∀ d, MvPowerSeries.coeff d a ∈ O}
  mul_mem' := fun ha hb d => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (ha p.1) (hb p.2)
  one_mem' := fun d => by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' := fun ha hb d => by
    rw [map_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := fun d => by
    rw [map_zero]
    exact zero_mem _
  neg_mem' := fun ha d => by
    rw [map_neg]
    exact neg_mem (ha d)

variable [Fintype σ] (H : Set (σ → ℂ))

def complexAnalyticDef_110 : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | ∃ a ∈ complexAnalyticDef_46 O σ, PolynomialRingsNs2194 H a F}
  mul_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a * b, mul_mem ha hb, h.mul k⟩
  one_mem' := ⟨MvPowerSeries.C 1, by rw [map_one]; exact one_mem _, PolynomialRingsNs2194.const 1⟩
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a + b, add_mem ha hb, h.add k⟩
  zero_mem' := ⟨MvPowerSeries.C 0, by rw [map_zero]; exact zero_mem _, PolynomialRingsNs2194.const 0⟩
  neg_mem' := fun ⟨a, ha, h⟩ => ⟨-a, neg_mem ha, fun ξ hξ => by simpa using (h ξ hξ).neg⟩

variable {O H}

theorem complex_analytic_mem_lem_86 {F G : (σ → ℂ) → ℂ} (h : F ∈ complexAnalyticDef_110 O H) (e : ∀ ξ ∈ H, F ξ = G ξ) :
    G ∈ complexAnalyticDef_110 O H := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun ξ hξ => e ξ hξ ▸ h ξ hξ⟩

theorem coeff_sum_exists_lem_10 {z : ℂ} (hz : z ∈ O) : (fun _ => z) ∈ complexAnalyticDef_110 O H := by
  classical
  refine ⟨MvPowerSeries.C z, fun d => ?_, PolynomialRingsNs2194.const z⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs
  exacts [hz, zero_mem _]

end

theorem card_sum_ne_zero_lem_4 (O : Subring ℂ) {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, CombinatoricsGraphNs712 b (A r u)) (hO : ∀ r u, A r u ∈ O) {q : υ → ℂ}
    (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s) (coeff_ne_zero_of_val_lem : q o ≠ 0) :
    ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      (∀ u, CombinatoricsGraphNs712 ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u)) ∧ ∀ u, c u ∈ O := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right coeff_ne_zero_of_val_lem, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .mvpoly_poly_eq_lem_20]
      · beta_reduce
        split_ifs
        exacts [one_mem _, zero_mem _]
    push Not at hp
    obtain ⟨r₀, u₀, h_ne_zero_hyp_810, finrank_le_lem_38, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem h_ne_zero_hyp_810, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ h_ne_zero_hyp_810).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ h_ne_zero_hyp_810).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).mvpoly_poly_eq_lem_14)
      (fun r u => add_mem (mul_mem (hO _ _) (hO _ _)) (neg_mem (mul_mem (hO _ _) (hO _ _))))
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ h_ne_zero_hyp_810] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨finrank_le_lem_38.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [finrank_le_lem_38.symm, hp, hc₂], fun u => ?_, fun u => ?_⟩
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
    · beta_reduce
      split_ifs
      exacts [neg_mem (sum_mem fun v _ => mul_mem (hO _ _) (hc₄ v)), mul_mem (hO _ _) (hc₄ u)]

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

theorem System.sum_mem_of_submodule_lem_10 {O : Subring ℂ} (coeff_ne_zero_of_val_lem : X.cone_2.Nonempty) {s : S} {i : ι}
    (h : (fun ξ => X.value s ξ i) ∈ complexAnalyticDef_110 O X.domain) : X.core_arithmetic_eq_lem_24118 s i ∈ complexAnalyticDef_46 O σ := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨-, -, ξ, hξ, -⟩ := coeff_ne_zero_of_val_lem
  have e : X.core_arithmetic_eq_lem_24118 s i - a = 0 := PolynomialRingsNs2194.polynomial_rings_eq_zero_lem_8
    (fun η hη => by simpa only [map_sub, sub_mul, sub_self] using (X.coeff_deg_eq_lem_10 s i η hη).sub (h η hη)) X.isOpen
    ⟨ξ, hξ⟩ fun η hη t => X.abelian_heights_mem_lem_42 η hη t (by simp)
  rwa [sub_eq_zero.1 e]

theorem System.mvpoly_poly_coeff_ne_zero_lem_4 {τ : Type} [Fintype τ] {O : Subring ℂ}
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ complexAnalyticDef_110 O X.domain) (coeff_ne_zero_of_val_lem : X.cone_2.Nonempty) (y : τ → ι)
    (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ} (hP : P.IsHomogeneous (abelianHeightsDef_650 B))
    (h : ∀ p ∈ X.cone_2, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ} (he : P.coeff e ≠ 0) :
    ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (abelianHeightsDef_650 B) ∧ Q.coeff e ≠ 0 ∧
      CombinatoricsGraphNs712 (abelianHeightsDef_400 B) (Q.coeff e) ∧ (∀ d, Q.coeff d ∈ O) ∧
        ∀ p ∈ X.cone_2, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := card_sum_ne_zero_lem_4 O
    (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * abelianHeightsDef_650 B})
    P.support (b := (B ^ 2 * abelianHeightsDef_650 B + 2) ^ (2 * B * abelianHeightsDef_650 B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.core_arithmetic_eq_lem_24118 r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (card_coeff_deg_prop_lem (fun o => X.coeff_deg_prop_lem r.1 (y o)) u r.2.1).mono (by
      rw [deg_eq_of_mvpoly_poly_lem_18 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.card_abs_ne_zero_lem_2; omega)))
    (fun r u => by
      have k : aeval (X.core_arithmetic_eq_lem_24118 r.1 ∘ y) (monomial u (1 : ℂ)) ∈ complexAnalyticDef_46 O σ := by
        rw [aeval_monomial, map_one, one_mul]
        exact prod_mem fun o _ => pow_mem (X.sum_mem_of_submodule_lem_10 coeff_ne_zero_of_val_lem (hO r.1 (y o))) _
      exact k _)
    (q := P.coeff) (fun r => by
      rw [← coeff_sum_mem_lem_18, ← P.as_sum, ← aeval_rename,
        X.mvpoly_poly_iff_lem_6 coeff_ne_zero_of_val_lem fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (abelianHeightsDef_650 B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (deg_eq_of_mvpoly_poly_lem_18 hP hu)
  have matrix_linear_eq_lem_10524 (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [matrix_linear_eq_lem_10524, ite_eq_left (mem_support_iff.2 he)], ?_, fun d => ?_, fun p hp => ?_⟩
  · rw [matrix_linear_eq_lem_10524, ite_eq_left (mem_support_iff.2 he)]
    have hl := card_supp_le_of_mvpoly_poly_lem_30 hτ hP
    refine (hc₃ e).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
  · rw [matrix_linear_eq_lem_10524]
    split_ifs
    exacts [hc₄ d, zero_mem _]
  · refine (eval_rename y p _).symm.trans (X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, coeff_sum_mem_lem_18]
    exact hc₁ (s, ⟨d, hd⟩)

theorem System.IsMvpolyPolySuppNeZeroPred {κ : Type} [Fintype κ] {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ complexAnalyticDef_110 (Algebra.adjoin ℤ {ζ}).toSubring X.domain)
    {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.IsHasDerivEqZeroPred y)
    (hl : X.Dominates y (y l)) (coeff_ne_zero_of_val_lem : ∃ p ∈ X.cone_2, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    CombinatoricsGraphNs942 (abelianHeightsDef_400 B ^ n) (abelianHeightsDef_650 B * n) X.cone_2 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := coeff_ne_zero_of_val_lem
  have matrix_linear_eq_lem_6810 (s : S) : AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
    analyticAt_pi_iff.2 fun i => (X.coeff_deg_eq_lem_10 s i).analytic_coeff_sum_eq_lem X.isOpen ξ hξ
  obtain ⟨G, h₁, h₂, h₃⟩ := complex_analytic_prop_of_finrank_deriv_lem_2 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.complexAnalyticDef_118 y f) (by simp [add_comm]) (r := abelianHeightsDef_650 B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.deriv_eventually_of_analytic_lem matrix_linear_eq_lem_6810 hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.complex_analytic_ne_zero_of_analytic_lem_2 matrix_linear_eq_lem_6810 (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', val_fld_48, h_step_hyp_30254, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' val_fld_48 f‖ ≤ C * ‖(c * d) • (X.value s' val_fld_48 ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' val_fld_48 h_step_hyp_30254) (norm_nonneg _))
    (System.complex_analytic_eventually_of_mvpoly_poly_lem_8 matrix_linear_eq_lem_6810) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := mvpoly_poly_eq_lem_854 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄, h_le_hyp_6352⟩ := X.mvpoly_poly_coeff_ne_zero_lem_4 hO ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (abelianHeightsDef_650 B)) h₂
  refine CombinatoricsGraphNs942.polynomial_rings_prop_of_mvpoly_poly_lem_632 hn hζ k₁ k₂ k₃ k₄ fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (h_le_hyp_6352 p hp)
  cases o <;> rfl

end CombinatoricsGraphNs334
