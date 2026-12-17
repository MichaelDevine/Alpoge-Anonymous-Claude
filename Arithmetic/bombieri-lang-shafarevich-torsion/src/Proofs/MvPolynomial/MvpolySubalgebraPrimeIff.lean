module
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

theorem aux_iff_lem_588 : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)

theorem mvpoly_ne_lem_2 (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [aux_iff_lem_588] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega

theorem mvpoly_eq_zero_lem_2 (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl

omit [Fact p.Prime] in
theorem of_mvpoly_lem_396 [CharP K p] (h : pderiv y Q = 0) {a : σ →₀ ℕ} (ha : a ∈ Q.support) : p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · rw [h0]; exact dvd_zero p
  have hle : Finsupp.single y 1 ≤ a := Finsupp.single_le_iff.2 h0
  have hc := coeff_pderiv (i := y) Q (a - Finsupp.single y 1)
  rw [h, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at hc
  exact (CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc.symm).resolve_left (mem_support_iff.1 ha))
end supported

variable {y : aux_sym_384 dep} {Q : AuxStruct4 K dep}

theorem finsupp_ne_lem (hy : y.1.2 + 1 = dep y.1.1) (v : aux_sym_384 dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [mvpoly_finsupp_lem_7]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (mvpoly_ne_lem_2 h u)
  refine supported_mono ?_ (finsupp_eq_zero_lem_9 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega

theorem finsupp_eq_zero_lem_8 (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [mvpoly_finsupp_lem_7]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, mvpoly_eq_zero_lem_2 h, mul_zero]
  · rw [(finsupp_eq_zero_lem_9 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

theorem finsupp_lem_12 [CharP K p] [Infinite K] (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    D p K (Finsupp.single (⟨(l, 0), h0⟩ : aux_sym_384 dep) 1) ^ p ^ i = D p K (Finsupp.single (⟨(l, i), hi⟩ : aux_sym_384 dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), finsupp_lem_36 l i 1 hi]

theorem aux_ne_zero_lem_301 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', Module.End.mul_apply] at hn⟩

theorem mvpoly_ne_zero_lem_25 [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : AuxStruct4 K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ submoduleDef_85 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ aux_sym_7393 p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : aux_sym_384 dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : aux_sym_87 dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : aux_sym_384 dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, finsupp_lem_12 y.1.1 h0 y.1.2 y.2]
    exact finsupp_eq_zero_lem_8 hy hs
  obtain ⟨i, hi, aux_sym_8036, hz⟩ := aux_ne_zero_lem_301 hQ htop
  have aux_sym_8921 : aux_sym_377 p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (finsupp_eq_lem_38 _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * aux_sym_377 p 1 I ≤ 1 := by
    rw [aux_sym_8921, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * aux_sym_377 p 1 I, aux_sym_8036, aux_mem_lem_887 I i hγ, ?_, aux_le_lem_5763 hi1 Q (aux_mem_lem_442 I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (aux_le_lem_1892 I))
  · clear hi aux_sym_8036 hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact finsupp_ne_lem hy _ ih
  · refine mvpoly_eq_zero_of_finsupp_lem (p := p) fun v aux_sym_6589 => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := aux_sym_6589
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← finsupp_lem_12 y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]

end aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_9444
