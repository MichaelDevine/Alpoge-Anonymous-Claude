import Proofs.WittVector.WittMvpolyAlgHom9
import Proofs.WittVector.WittMvpolySubmodule91

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem aux_eq_zero_lem_1442 {I : aux_sym_87 fun _ : α ⊕ β => n}
    {v : aux_sym_384 fun _ : α ⊕ β => n} (aux_sym_6589 : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (auxDef_224 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero aux_sym_6589 ?_
  rw [ha]
  simp [auxDef_224, Finsupp.mem_support_iff.1 aux_sym_6589]

omit [CharP K p] in
private theorem aux_eq_zero_lem_539 (N : aux_sym_8528.auxDef_4972 K n α) {J : aux_sym_87 fun _ : α ⊕ β => n}
    {v : aux_sym_384 fun _ : α ⊕ β => n} (aux_sym_6589 : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (aux_sym_8528.aux_decl_258 p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : aux_sym_8528.aux_decl_258 p K n .inl N ∈ submoduleDef_45 p _ K ω 0 := by
    rw [aux_eq_lem_10633]
    exact aux_mem_lem_1961 p K Sum.inl_injective ω 0
      (aux_sym_6919.2 fun a _ => by simp [ω, aux_sym_377, Finsupp.weight_apply])
  have aux_sym_5952 : 0 < aux_sym_377 p ω J := by
    rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (aux_lt_lem_377 u).le)) ⟨v, aux_sym_6589, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 aux_sym_6589))
      (by simpa [ω] using aux_lt_lem_377 v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [aux_sym_6919.1 (aux_mem_lem_2196 J hN) a ha, aux_le_lem_931 (p := p) hω a]

theorem aux_lem_29638 (t : ℕ) (N : aux_sym_8528.auxDef_4972 K n α) (A :
    aux_sym_8528.auxDef_4972 K n (α ⊕ β)) :
    linearMapCoeffSumDef p K n den num t (aux_sym_8528.aux_decl_258 p K n .inl N * A) =
      aux_sym_8528.aux_decl_258 p K n .inl N * linearMapCoeffSumDef p K n den num t A := by
  classical
  rw [coeff_sum_mem_lem_5, coeff_sum_mem_lem_5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, aux_sym_6589, a, ha⟩ := hI
    simp [aux_eq_zero_lem_1442 den num aux_sym_6589 ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, aux_lem_3213, Finset.sum_eq_single (0, I), aux_lem_13119, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq aux_sym_8036
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, aux_sym_6589⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have h_step_23704 : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at aux_sym_6589 ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v h_step_23704 a)
    · rw [aux_eq_zero_lem_539 N aux_sym_6589 h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem aux_eq_lem_10388 {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    linearMapCoeffSumDef p K n den num t 1 = aux_sym_8528.coeffDef_10 p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [coeff_sum_mem_lem_5, Finset.sum_eq_single 0]
  · simp only [aux_lem_13119, Module.End.one_apply, aux_sym_8158, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, aux_sym_8528.coeffDef_10, wittDef_5, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [aux_eq_lem_4613, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (aux_iff_lem_1590.2 (by rw [aux_eq_zero_lem_948]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem aux_mem_lem_1381 {ι κ : Type} {τ : ι → ℝ} (z : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n
    ι)) (a : ℝ)
    (hz : ∀ v : aux_sym_384 fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ submoduleDef_45 p _ K τ (a * aux_sym_3308 p v))
    (I : aux_sym_87 fun _ : κ => n) : ev K _ z (monomial I 1) ∈ submoduleDef_45 p _ K τ (a * aux_sym_377 p 1 I) := by
  classical
  have key (s : Finset (aux_sym_384 fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      submoduleDef_45 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * aux_sym_3308 p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_2416 (p := p) (K := K) (ω := τ) le_rfl
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_sym_3570 (aux_mem_lem_1507 (hz v) _) ih
  have e : a * aux_sym_377 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * aux_sym_3308 p v) := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem coeff_mem_of_mvpoly_lem {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : aux_sym_384 fun _ : α ⊕ β => n) :
    (auxDef_224 p K n den num v.1.1).coeff v.1.2 ∈ submoduleDef_45 p _ K τ (t₀ * (n * c + 1) * aux_sym_3308 p v) := by
  have aux_sym_6589 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [auxDef_224]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : aux_sym_6310.aux_sym_3264 (auxDef_11805 p K n τ u) ((c : ℤ) + 1) (n - 1)
      (aux_sym_8528.auxDef_402 p K n den num l) := by
    intro j hj
    have hb := coeff_mem_of_witt_mvpoly_lem_4 (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [aux_iff_lem_1935]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : aux_sym_6310.aux_sym_3264 (auxDef_11805 p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittFinsetCoeffDef_5 n (wittDef_5 p K n (β := β) den)) := by
    intro j hj
    have hb := coeff_mem_of_witt_lem_17
      (fun j hj => coeff_mem_of_witt_mvpoly_lem_2 (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [aux_iff_lem_1935]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := aux_sym_6310.aux_sym_3264.mul hrel hinv v.1.2 (by omega)
  rw [aux_iff_lem_1935] at hb
  simp only [auxDef_224, Sum.elim_inr]
  convert hb using 2
  simp only [u, aux_sym_3308]
  push_cast
  ring

theorem mem_of_mvpoly_lem_62 {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : aux_sym_8528.auxDef_4972 K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ submoduleDef_45 p _ K τ γ) :
    linearMapCoeffSumDef p K n den num t A ∈ submoduleDef_45 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [coeff_sum_mem_lem_5]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := aux_iff_lem_1590.1 hI
  have hL := aux_le_lem_6004 hn hd.le
  have h_step_40799 := aux_mem_lem_1507 (coeff_mem_of_witt_mvpoly_lem_2 den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - aux_sym_8158 p I))
  have h_step_55774 := aux_mem_lem_1381 (auxDef_224 p K n den num) (t₀ * (n * c + 1))
    (coeff_mem_of_mvpoly_lem den num hden hnum ht₀ hτ) I
  refine aux_sym_6652 ?_ (aux_sym_3570 (aux_mem_lem_2196 I hA) (aux_sym_3570 h_step_40799 h_step_55774))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have aux_sym_8921 := aux_eq_lem_8795 (p := p) I
  have he : ((n * (p ^ (n - 1) * t - aux_sym_8158 p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - aux_sym_377 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, aux_sym_8921]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * aux_sym_377 p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := aux_le_lem_931 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end aux_sym_4781.AuxNs5543
