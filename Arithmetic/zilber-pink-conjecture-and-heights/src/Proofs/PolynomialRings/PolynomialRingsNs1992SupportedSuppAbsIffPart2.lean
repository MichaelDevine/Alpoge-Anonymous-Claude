module
public import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

theorem supp_abs_iff_lem : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  simp only [mem_supported, Set.subset_def, Finset.mem_coe, mem_vars, Set.mem_setOf_eq]
  refine ⟨fun h a ha => by_contra fun hy => h y ⟨a, ha, Finsupp.mem_support_iff.2 hy⟩ rfl, ?_⟩
  rintro h u ⟨a, ha, hu⟩ rfl
  exact Finsupp.mem_support_iff.1 hu (h a ha)

theorem deriv_supp_abs_ne_lem (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [supp_abs_iff_lem] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have hy := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  simp only [Finsupp.add_apply] at hy
  omega

theorem deriv_prime_eq_zero_of_abs_lem (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h hy rfl

omit [Fact p.Prime] in
theorem abs_le_of_deriv_supp_lem [CharP K p] (h : pderiv y Q = 0) {a : σ →₀ ℕ} (ha : a ∈ Q.support) :
    p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · simp [h0]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + Finsupp.single y 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)).symm⟩
  have hc : Q.coeff (b + Finsupp.single y 1) * ((b y : K) + 1) = 0 := by
    simpa [h] using (coeff_pderiv (i := y) Q b).symm
  rw [Finsupp.add_apply, Finsupp.single_eq_same, ← CharP.cast_eq_zero_iff K p, Nat.cast_succ]
  exact (mul_eq_zero.1 hc).resolve_left (mem_support_iff.1 ha)
end supported

variable {y : ConvexMeasureNs106 dep} {Q : CoreArithmeticNs16 K dep}

theorem supp_abs_ne_lem_2 (hy : y.1.2 + 1 = dep y.1.1) (v : ConvexMeasureNs106 dep)
    (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [deriv_prop_of_sum_lem_2]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (deriv_supp_abs_ne_lem h u)
  refine supported_mono (fun t ht h_step_hyp_46168 => ?_) (supp_abs_eq_zero_lem v u).2.2
  obtain ⟨h1, h2⟩ := ht
  subst h_step_hyp_46168
  have := u.2
  rw [← h1, ← hy] at this
  omega

theorem polynomial_rings_eq_zero_of_supp_abs_lem (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [deriv_prop_of_sum_lem_2]
  refine Finset.sum_eq_zero fun u _ => ?_
  rcases eq_or_ne u y with rfl | hu
  · rw [deriv_prime_eq_zero_of_abs_lem h, mul_zero]
  refine mul_eq_zero_of_left ((supp_abs_eq_zero_lem y u).2.1 ?_) _
  by_contra! hc
  have := u.2
  rw [hc.1] at this
  exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

theorem polynomial_rings_eq_lem_1500 [CharP K p] [Infinite K] (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    D p K (Finsupp.single (⟨(l, 0), h0⟩ : ConvexMeasureNs106 dep) 1) ^ p ^ i =
      D p K (Finsupp.single (⟨(l, i), hi⟩ : ConvexMeasureNs106 dep) 1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), matrix_linear_eq_lem_7084 l i 1 hi]

theorem polynomial_rings_exists_lem_240 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V}
    (hx : x ≠ 0) {n : ℕ} (hn : (T ^ n) x = 0) :
    ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  classical
  have hex : ∃ m, (T ^ m) x = 0 := ⟨n, hn⟩
  have hm : Nat.find hex ≠ 0 := fun h => hx (by simpa [h] using Nat.find_spec hex)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  refine ⟨i, by have := Nat.find_min' hex hn; omega, Nat.find_min hex (by omega), ?_⟩
  rw [← Module.End.mul_apply, ← pow_succ', ← hi]
  exact Nat.find_spec hex

theorem deriv_eq_zero_of_supp_abs_lem [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : CoreArithmeticNs16 K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ submoduleAbsDef_16 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ IsIdealSuppAbsExistsPred p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : ConvexMeasureNs106 dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp := (Fact.out : p.Prime)
  set I : CombinatoricsGraphNs4 dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : ConvexMeasureNs106 dep) 1 with hI
  obtain ⟨i, hi, coeff_ne_zero_of_val_lem, hz⟩ := polynomial_rings_exists_lem_240 hQ (n := p ^ y.1.2) (T := D p K I) <| by
    rw [hI, polynomial_rings_eq_lem_1500 y.1.1 h0 y.1.2 y.2]
    exact polynomial_rings_eq_zero_of_supp_abs_lem hy hs
  have IsPolyCoeffNatDegLePred6 : i * deg_ne_lem p 1 I ≤ 1 := by
    have e : deg_ne_lem p 1 I * (p : ℝ) ^ y.1.2 = 1 := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have d : deg_ne_lem p 1 I = ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) :=
        polynomial_rings_eq_lem_1690 _ 1
      rw [d, Nat.cast_one, one_mul, ← hy, pow_succ _ y.1.2, zero_add, pow_one, div_mul_eq_mul_div,
        div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hp') hp'), mul_comm]
    nlinarith [witt_subspace_le_lem_214 (p := p) I, (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ y.1.2)]
  refine ⟨(D p K I ^ i) Q, γ - i * deg_ne_lem p 1 I, coeff_ne_zero_of_val_lem, witt_subspace_mem_lem_198 I i hγ,
    sub_le_self _ (mul_nonneg i.cast_nonneg (witt_subspace_le_lem_214 I)),
    ideal_le_lem_74 IsPolyCoeffNatDegLePred6 Q (abs_mem_lem_66 I i Q), ?_, ?_⟩
  · clear hi coeff_ne_zero_of_val_lem hz IsPolyCoeffNatDegLePred6
    induction i with
    | zero => exact hs
    | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact supp_abs_ne_lem_2 hy _ ih
  · refine deriv_eq_zero_lem_46 (p := p) fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := core_arithmetic_eq_lem_15176
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero j hp.ne_zero)
    rw [← polynomial_rings_eq_lem_1500 y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs1992
