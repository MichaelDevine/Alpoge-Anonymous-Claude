import Proofs.Galois.GaloisMvpolyPoly
import Proofs.MvPolynomial.MvpolyPolyFinrankNeZero
import Proofs.MvPolynomial.MvpolyComplexAnalytic5
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapNeZero
import Proofs.MvPolynomial.MvpolyComplexFinsetLe

namespace AuxNs2315

open MvPolynomial AuxNs4304

open private aux_le_lem_7513 eq_of_mvpoly_complex_lem_38 complex_coeff_mem_of_finset_lem from Proofs.MvPolynomial.MvpolyComplexFinsetLe

section

variable {σ : Type} (O : Subring ℂ)

def subringComplexCoeffDef (σ : Type) : Subring (MvPowerSeries σ ℂ) where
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

def subringComplexDef_9 : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | ∃ a ∈ subringComplexCoeffDef O σ, AuxNs6518 H a F}
  mul_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a * b, mul_mem ha hb, h.mul k⟩
  one_mem' := ⟨MvPowerSeries.C 1, by rw [map_one]; exact one_mem _, AuxNs6518.const 1⟩
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a + b, add_mem ha hb, h.add k⟩
  zero_mem' := ⟨MvPowerSeries.C 0, by rw [map_zero]; exact zero_mem _, AuxNs6518.const 0⟩
  neg_mem' := fun ⟨a, ha, h⟩ => ⟨-a, neg_mem ha, fun ξ hξ => by simpa using (h ξ hξ).neg⟩

variable {O H}

theorem mem_of_complex_lem_109 {F G : (σ → ℂ) → ℂ} (h : F ∈ subringComplexDef_9 O H) (e : ∀ ξ ∈ H, F ξ = G ξ) :
    G ∈ subringComplexDef_9 O H := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun ξ hξ => e ξ hξ ▸ h ξ hξ⟩

theorem mem_of_complex_lem_172 {z : ℂ} (hz : z ∈ O) : (fun _ => z) ∈ subringComplexDef_9 O H := by
  classical
  refine ⟨MvPowerSeries.C z, fun d => ?_, AuxNs6518.const z⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs
  exacts [hz, zero_mem _]

end

theorem complex_card_ne_zero_of_subring_lem (O : Subring ℂ) {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, AuxNs4501 b (A r u)) (hO : ∀ r u, A r u ∈ O) {q : υ → ℂ}
    (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s) (aux_sym_8036 : q o ≠ 0) :
    ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      (∀ u, AuxNs4501 ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u)) ∧ ∀ u, c u ∈ O := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right aux_sym_8036, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(AuxNs4501.aux_lem_8850 IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .aux_sym_256]
      · beta_reduce
        split_ifs
        exacts [one_mem _, zero_mem _]
    push Not at hp
    obtain ⟨r₀, u₀, h_step_22970, aux_sym_1189, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem h_step_22970, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ h_step_22970).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ h_step_22970).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).aux_sym_191)
      (fun r u => add_mem (mul_mem (hO _ _) (hO _ _)) (neg_mem (mul_mem (hO _ _) (hO _ _))))
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ h_step_22970] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨aux_sym_1189.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [aux_sym_1189.symm, hp, hc₂], fun u => ?_, fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ h_step_22970, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine AuxNs4501.mono ?_ (aux_le_lem_7513 b n)
      beta_reduce
      split_ifs
      · refine (AuxNs4501.aux_sym_39 fun v aux_sym_6589 => (hA r₀ v (Finset.mem_of_mem_erase aux_sym_6589)).mul (hc₃ v)).aux_sym_191.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ h_step_22970).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)
    · beta_reduce
      split_ifs
      exacts [neg_mem (sum_mem fun v _ => mul_mem (hO _ _) (hc₄ v)), mul_mem (hO _ _) (hc₄ u)]

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

theorem System.aux_mem_lem_1861 {O : Subring ℂ} (aux_sym_8036 : X.aux_decl_194.Nonempty) {s : S} {i : ι}
    (h : (fun ξ => X.value s ξ i) ∈ subringComplexDef_9 O X.domain) : X.aux_sym_10313 s i ∈ subringComplexCoeffDef O σ := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨-, -, ξ, hξ, -⟩ := aux_sym_8036
  have e : X.aux_sym_10313 s i - a = 0 := AuxNs6518.aux_eq_zero_lem_13
    (fun η hη => by simpa only [map_sub, sub_mul, sub_self] using (X.aux_lem_29441 s i η hη).sub (h η hη)) X.isOpen
    ⟨ξ, hξ⟩ fun η hη t => X.aux_sym_3319 η hη t (by simp)
  rwa [sub_eq_zero.1 e]

theorem System.mvpoly_complex_ne_zero_of_subring_lem {τ : Type} [Fintype τ] {O : Subring ℂ}
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ subringComplexDef_9 O X.domain) (aux_sym_8036 : X.aux_decl_194.Nonempty) (y : τ → ι)
    (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ} (hP : P.IsHomogeneous (aux_decl_865 B))
    (h : ∀ p ∈ X.aux_decl_194, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ} (he : P.coeff e ≠ 0) :
    ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (aux_decl_865 B) ∧ Q.coeff e ≠ 0 ∧
      AuxNs4501 (aux_decl_676 B) (Q.coeff e) ∧ (∀ d, Q.coeff d ∈ O) ∧
        ∀ p ∈ X.aux_decl_194, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := complex_card_ne_zero_of_subring_lem O
    (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * aux_decl_865 B})
    P.support (b := (B ^ 2 * aux_decl_865 B + 2) ^ (2 * B * aux_decl_865 B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.aux_sym_10313 r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (complex_card_lem_7 (fun o => X.coeff_lem_8 r.1 (y o)) u r.2.1).mono (by
      rw [eq_of_mvpoly_complex_lem_38 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.aux_sym_5335; omega)))
    (fun r u => by
      have k : aeval (X.aux_sym_10313 r.1 ∘ y) (monomial u (1 : ℂ)) ∈ subringComplexCoeffDef O σ := by
        rw [aeval_monomial, map_one, one_mul]
        exact prod_mem fun o _ => pow_mem (X.aux_mem_lem_1861 aux_sym_8036 (hO r.1 (y o))) _
      exact k _)
    (q := P.coeff) (fun r => by
      rw [← complex_coeff_mem_of_finset_lem, ← P.as_sum, ← aeval_rename,
        X.aeval_lem_2 aux_sym_8036 fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (aux_decl_865 B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (eq_of_mvpoly_complex_lem_38 hP hu)
  have aux_sym_8282 (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [aux_sym_8282, ite_eq_left (mem_support_iff.2 he)], ?_, fun d => ?_, fun p hp => ?_⟩
  · rw [aux_sym_8282, ite_eq_left (mem_support_iff.2 he)]
    have hl := aux_le_lem_8643 hτ hP
    refine (hc₃ e).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
  · rw [aux_sym_8282]
    split_ifs
    exacts [hc₄ d, zero_mem _]
  · refine (eval_rename y p _).symm.trans (X.aux_sym_8031 hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, complex_coeff_mem_of_finset_lem]
    exact hc₁ (s, ⟨d, hd⟩)

theorem System.aux_decl_544 {κ : Type} [Fintype κ] {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ subringComplexDef_9 (Algebra.adjoin ℤ {ζ}).toSubring X.domain)
    {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.auxDef_5007 y)
    (hl : X.AuxNs4911 y (y l)) (aux_sym_8036 : ∃ p ∈ X.aux_decl_194, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    AuxNs6044 (aux_decl_676 B ^ n) (aux_decl_865 B * n) X.aux_decl_194 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := aux_sym_8036
  have aux_sym_5420 (s : S) : AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
    analyticAt_pi_iff.2 fun i => (X.aux_lem_29441 s i).complex_lem_5 X.isOpen ξ hξ
  obtain ⟨G, h₁, h₂, h₃⟩ := mvpoly_complex_ne_zero_of_finrank_lem_3 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.aux_decl_843 y f) (by simp [add_comm]) (r := aux_decl_865 B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.complex_analytic_eq_zero_lem_5 aux_sym_5420 hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.ne_zero_of_complex_option_lem aux_sym_5420 (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', aux_sym_444, h_step_26704, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' aux_sym_444 f‖ ≤ C * ‖(c * d) • (X.value s' aux_sym_444 ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' aux_sym_444 h_step_26704) (norm_nonneg _))
    (System.eventually_nhds_eq_zero_of_mvpoly_lem_2 aux_sym_5420) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := aux_lem_10745 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄, h_step_22847⟩ := X.mvpoly_complex_ne_zero_of_subring_lem hO ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (aux_decl_865 B)) h₂
  refine AuxNs6044.of_mvpoly_complex_lem_54 hn hζ k₁ k₂ k₃ k₄ fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (h_step_22847 p hp)
  cases o <;> rfl

end AuxNs2315
