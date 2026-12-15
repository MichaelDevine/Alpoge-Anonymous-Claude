import Proofs.WittSubspace.WittSubspaceNs972RelationsWittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs972Prime100

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem witt_subspace_eq_zero_of_witt_mvpoly_lem {I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n}
    {v : ConvexMeasureNs106 fun _ : α ⊕ β => n} (core_arithmetic_eq_lem_15176 : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (sumDef_26 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero core_arithmetic_eq_lem_15176 ?_
  rw [ha]
  simp [sumDef_26, Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176]

omit [CharP K p] in
private theorem witt_subspace_eq_zero_of_supp_lem_12 (N : WittSubspaceNs940.WittMvpolyPolyStruct12 K n α) {J : CombinatoricsGraphNs4 fun _ : α ⊕ β => n}
    {v : ConvexMeasureNs106 fun _ : α ⊕ β => n} (core_arithmetic_eq_lem_15176 : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (WittSubspaceNs940.matrixLinearDef_40 p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : WittSubspaceNs940.matrixLinearDef_40 p K n .inl N ∈ IsSubmoduleAbsLePred p _ K ω 0 := by
    rw [witt_subspace_lt_lem_122]
    exact matrix_linear_mem_lem_1996 p K Sum.inl_injective ω 0
      (supp_iff_lem_50.2 fun a _ => by simp [ω, deg_ne_lem, Finsupp.weight_apply])
  have matrix_eq_zero_lem_168 : 0 < deg_ne_lem p ω J := by
    rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (witt_subspace_le_lem_354 u).le)) ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176))
      (by simpa [ω] using witt_subspace_le_lem_354 v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [supp_iff_lem_50.1 (witt_subspace_mem_lem_516 J hN) a ha, witt_subspace_le_lem_98 (p := p) hω a]

theorem witt_subspace_eq_lem_3174 (t : ℕ) (N : WittSubspaceNs940.WittMvpolyPolyStruct12 K n α) (A :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)) :
    wittSubspaceDef_1024 p K n den num t (WittSubspaceNs940.matrixLinearDef_40 p K n .inl N * A) =
      WittSubspaceNs940.matrixLinearDef_40 p K n .inl N * wittSubspaceDef_1024 p K n den num t A := by
  classical
  rw [coeff_sum_mem_lem_54, coeff_sum_mem_lem_54, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, core_arithmetic_eq_lem_15176, a, ha⟩ := hI
    simp [witt_subspace_eq_zero_of_witt_mvpoly_lem den num core_arithmetic_eq_lem_15176 ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, sum_mem_lem_210, Finset.sum_eq_single (0, I), witt_subspace_eq_lem_1384, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq coeff_ne_zero_of_val_lem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have h_supp_mem_hyp_32 : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at core_arithmetic_eq_lem_15176 ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v h_supp_mem_hyp_32 a)
    · rw [witt_subspace_eq_zero_of_supp_lem_12 N core_arithmetic_eq_lem_15176 h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem witt_subspace_eq_lem_2234 {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    wittSubspaceDef_1024 p K n den num t 1 = WittSubspaceNs940.coeffDef_18 p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [coeff_sum_mem_lem_54, Finset.sum_eq_single 0]
  · simp only [witt_subspace_eq_lem_1384, Module.End.one_apply, primeDef_202, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, WittSubspaceNs940.coeffDef_18, wittDef_20, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [coeff_eq_lem_280, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (witt_subspace_iff_lem_108.2 (by rw [witt_subspace_eq_zero_lem_118]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem witt_subspace_mem_of_coeff_lem_12 {ι κ : Type} {τ : ι → ℝ} (z : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n
    ι)) (a : ℝ)
    (hz : ∀ v : ConvexMeasureNs106 fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p _ K τ (a * val_iff_lem_160 p v))
    (I : CombinatoricsGraphNs4 fun _ : κ => n) : ev K _ z (monomial I 1) ∈ IsSubmoduleAbsLePred p _ K τ (a * deg_ne_lem p 1 I) := by
  classical
  have key (s : Finset (ConvexMeasureNs106 fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      IsSubmoduleAbsLePred p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * val_iff_lem_160 p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using witt_subspace_mem_lem_580 (p := p) (K := K) (ω := τ) le_rfl
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hz v) _) ih
  have e : a * deg_ne_lem p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * val_iff_lem_160 p v) := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem coeff_mem_of_tot_deg_lem {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : ConvexMeasureNs106 fun _ : α ⊕ β => n) :
    (sumDef_26 p K n den num v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * (n * c + 1) * val_iff_lem_160 p v) := by
  have core_arithmetic_eq_lem_15176 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [sumDef_26]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_878 p K n τ u) ((c : ℤ) + 1) (n - 1)
      (WittSubspaceNs940.wittSubspaceDef_40 p K n den num l) := by
    intro j hj
    have hb := coeff_mem_of_witt_mvpoly_lem_6 (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [witt_subspace_iff_lem_124]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_878 p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittTeichmullerCoeffDef_4 n (wittDef_20 p K n (β := β) den)) := by
    intro j hj
    have hb := coeff_mem_of_witt_lem_40
      (fun j hj => witt_subspace_prop_of_witt_mvpoly_lem_40 (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [witt_subspace_iff_lem_124]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := WittJetPolynomials.LinearRecurrenceNs54.mul hrel hinv v.1.2 (by omega)
  rw [witt_subspace_iff_lem_124] at hb
  simp only [sumDef_26, Sum.elim_inr]
  convert hb using 2
  simp only [u, val_iff_lem_160]
  push_cast
  ring

theorem witt_subspace_mem_of_tot_deg_lem_4 {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ IsSubmoduleAbsLePred p _ K τ γ) :
    wittSubspaceDef_1024 p K n den num t A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [coeff_sum_mem_lem_54]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := witt_subspace_iff_lem_108.1 hI
  have hL := witt_subspace_le_lem_750 hn hd.le
  have h_eq_hyp_7092 := abs_mem_lem_232 (witt_subspace_prop_of_witt_mvpoly_lem_40 den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - primeDef_202 p I))
  have h_eq_hyp_9752 := witt_subspace_mem_of_coeff_lem_12 (sumDef_26 p K n den num) (t₀ * (n * c + 1))
    (coeff_mem_of_tot_deg_lem den num hden hnum ht₀ hτ) I
  refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_516 I hA) (witt_subspace_mem_lem_190 h_eq_hyp_7092 h_eq_hyp_9752))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have IsPolyCoeffNatDegLePred6 := witt_subspace_eq_lem_1880 (p := p) I
  have he : ((n * (p ^ (n - 1) * t - primeDef_202 p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - deg_ne_lem p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, IsPolyCoeffNatDegLePred6]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * deg_ne_lem p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := witt_subspace_le_lem_98 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end ExplicitBounds.WittSubspaceNs972
