module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTot

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] {X' : Finset ι}
  {δ : MvPolynomial ι R} {h : ι → MvPolynomial ι R} {s : ℕ}

private def IsMvpolyPolyPropPred84 (X' : Finset ι) (δ : MvPolynomial ι R) (h : ι → MvPolynomial ι R)
    (s k : ℕ) (p : MvPolynomial ι R) : Prop :=
  p.totalDegree ≤ k ∧ ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R),
    (∀ v ∈ q₁.vars, v ∉ X') ∧ q₁.totalDegree ≤ k * (s + 1) ∧
      (∀ x, (e x).totalDegree ≤ k * (s + 1)) ∧
      δ ^ k * p - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

private lemma tot_deg_le_lem_42 (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  calc (X i : MvPolynomial ι R).totalDegree
      = (monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := totalDegree_monomial_le _ _
    _ = 1 := by simp [Finsupp.sum_single_index]

private lemma deg_tot_deg_le_of_mvpoly_poly_lem_10 {i v : ι} (core_arithmetic_eq_lem_15176 : v ∈ (X i : MvPolynomial ι R).vars) : v = i := by
  classical
  rw [vars_def, Multiset.mem_toFinset] at core_arithmetic_eq_lem_15176
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) core_arithmetic_eq_lem_15176)

private lemma polynomial_rings_prop_of_tot_deg_lem_10 (hδ : ∀ v ∈ δ.vars, v ∉ X') (h_mem_hyp_26 : δ.totalDegree ≤ s) (c : R)
    (k : ℕ) : IsMvpolyPolyPropPred84 X' δ h s k (C c) := by
  classical
  refine ⟨by simp [totalDegree_C], δ ^ k * C c, 0, ?_, ?_, fun x => by simp, by simp⟩
  · intro v core_arithmetic_eq_lem_15176
    have hv' := vars_mul (δ ^ k) (C c) core_arithmetic_eq_lem_15176
    rw [vars_C, Finset.union_empty] at hv'
    exact hδ v (vars_pow δ k hv')
  · calc (δ ^ k * C c).totalDegree ≤ (δ ^ k).totalDegree + (C c).totalDegree :=
          totalDegree_mul _ _
      _ ≤ k * s + 0 := by
          rw [totalDegree_C]
          exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_mem_hyp_26)) _
      _ ≤ k * (s + 1) := by nlinarith

private lemma polynomial_rings_prop_of_tot_deg_lem_12 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_step_hyp_8682 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_hyp_26 : δ.totalDegree ≤ s) (i : ι) : IsMvpolyPolyPropPred84 X' δ h s 1 (X i) := by
  classical
  refine ⟨tot_deg_le_lem_42 i, ?_⟩
  by_cases hi : i ∈ X'
  · refine ⟨h i, fun x => if x = i then 1 else 0, hh i hi, by linarith [h_step_hyp_8682 i hi], ?_, ?_⟩
    · intro x
      beta_reduce
      split_ifs <;> simp
    · simp [Finset.sum_ite_eq', hi]
  · refine ⟨δ * X i, 0, ?_, ?_, fun x => by simp, by simp⟩
    · intro v core_arithmetic_eq_lem_15176
      rcases Finset.mem_union.mp (vars_mul _ _ core_arithmetic_eq_lem_15176) with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
      · exact hδ v core_arithmetic_eq_lem_15176
      · rw [deg_tot_deg_le_of_mvpoly_poly_lem_10 core_arithmetic_eq_lem_15176]
        exact hi
    · calc (δ * X i).totalDegree ≤ δ.totalDegree + (X i).totalDegree := totalDegree_mul _ _
        _ ≤ 1 * (s + 1) := by linarith [tot_deg_le_lem_42 (R := R) i]

private lemma mvpoly_poly_eq_lem_734 (k : ℕ) : IsMvpolyPolyPropPred84 X' δ h s k 0 :=
  ⟨by simp, 0, 0, by simp, by simp, fun x => by simp, by simp⟩

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_98 {k : ℕ} {p p' : MvPolynomial ι R}
    (hp : IsMvpolyPolyPropPred84 X' δ h s k p) (hp' : IsMvpolyPolyPropPred84 X' δ h s k p') :
    IsMvpolyPolyPropPred84 X' δ h s k (p + p') := by
  classical
  obtain ⟨hpk, q₁, e, core_arithmetic_eq_lem_15176, hq, he, heq⟩ := hp
  obtain ⟨h_le_hyp_11956, q₁', e', hv', hq', matrix_linear_eq_zero_lem_1192, heq'⟩ := hp'
  refine ⟨(totalDegree_add p p').trans (max_le hpk h_le_hyp_11956), q₁ + q₁', fun x => e x + e' x, ?_,
    (totalDegree_add _ _).trans (max_le hq hq'),
    fun x => (totalDegree_add _ _).trans (max_le (he x) (matrix_linear_eq_zero_lem_1192 x)), ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv'') with hv'' | hv''
    exacts [core_arithmetic_eq_lem_15176 v hv'', hv' v hv'']
  · beta_reduce
    simp only [add_mul, Finset.sum_add_distrib, ← heq, ← heq']
    ring

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_48 (h_mem_hyp_26 : δ.totalDegree ≤ s) {k l : ℕ} {p p' : MvPolynomial ι R}
    (hp : IsMvpolyPolyPropPred84 X' δ h s k p) (hp' : IsMvpolyPolyPropPred84 X' δ h s l p') :
    IsMvpolyPolyPropPred84 X' δ h s (k + l) (p * p') := by
  classical
  obtain ⟨hpk, q₁, e, core_arithmetic_eq_lem_15176, hq, he, heq⟩ := hp
  obtain ⟨matrix_linear_eq_lem_8968, q₁', e', hv', hq', matrix_linear_eq_zero_lem_1192, heq'⟩ := hp'
  have hB : (δ ^ l * p').totalDegree ≤ l * s + l :=
    (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_mem_hyp_26)) matrix_linear_eq_lem_8968)
  refine ⟨(totalDegree_mul p p').trans (add_le_add hpk matrix_linear_eq_lem_8968), q₁ * q₁',
    fun x => e x * (δ ^ l * p') + q₁ * e' x, ?_, ?_, ?_, ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_mul _ _ hv'') with hv'' | hv''
    exacts [core_arithmetic_eq_lem_15176 v hv'', hv' v hv'']
  · calc (q₁ * q₁').totalDegree ≤ q₁.totalDegree + q₁'.totalDegree := totalDegree_mul _ _
      _ ≤ (k + l) * (s + 1) := by nlinarith
  · intro x
    beta_reduce
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (e x * (δ ^ l * p')).totalDegree
          ≤ (e x).totalDegree + (δ ^ l * p').totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [he x]
    · calc (q₁ * e' x).totalDegree ≤ q₁.totalDegree + (e' x).totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [matrix_linear_eq_zero_lem_1192 x]
  · beta_reduce
    have hsplit : ∑ x ∈ X', (e x * (δ ^ l * p') + q₁ * e' x) * (δ * X x - h x) =
        (∑ x ∈ X', e x * (δ * X x - h x)) * (δ ^ l * p') +
          q₁ * ∑ x ∈ X', e' x * (δ * X x - h x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← heq, ← heq']
    ring

private lemma polynomial_rings_prop_of_tot_deg_lem_6 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_step_hyp_8682 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_hyp_26 : δ.totalDegree ≤ s) (i : ι) (n : ℕ) : IsMvpolyPolyPropPred84 X' δ h s n (X i ^ n) := by
  induction n with
  | zero => simpa using polynomial_rings_prop_of_tot_deg_lem_10 (h := h) hδ h_mem_hyp_26 (1 : R) 0
  | succ n ih =>
    rw [pow_succ]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_48 h_mem_hyp_26 ih (polynomial_rings_prop_of_tot_deg_lem_12 hδ hh h_step_hyp_8682 h_mem_hyp_26 i)

private lemma sum_prod_mem_of_tot_deg_lem (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_step_hyp_8682 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_hyp_26 : δ.totalDegree ≤ s) (n : ι → ℕ) (S : Finset ι) :
    IsMvpolyPolyPropPred84 X' δ h s (∑ i ∈ S, n i) (∏ i ∈ S, X i ^ n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using polynomial_rings_prop_of_tot_deg_lem_10 (h := h) hδ h_mem_hyp_26 (1 : R) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_48 h_mem_hyp_26 (polynomial_rings_prop_of_tot_deg_lem_6 hδ hh h_step_hyp_8682 h_mem_hyp_26 i (n i)) ih

private lemma polynomial_rings_prop_of_tot_deg_lem_8 (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_step_hyp_8682 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_hyp_26 : δ.totalDegree ≤ s) {m : ℕ} (a : ι →₀ ℕ) (c : R)
    (ha : (a.sum fun _ e => e) ≤ m) : IsMvpolyPolyPropPred84 X' δ h s m (monomial a c) := by
  have hD : ∑ i ∈ a.support, a i ≤ m := ha
  have hmul := polynomial_rings_prop_of_mvpoly_poly_lem_48 h_mem_hyp_26 (polynomial_rings_prop_of_tot_deg_lem_10 hδ h_mem_hyp_26 c (m - ∑ i ∈ a.support, a i))
    (sum_prod_mem_of_tot_deg_lem hδ hh h_step_hyp_8682 h_mem_hyp_26 a a.support)
  rw [Nat.sub_add_cancel hD] at hmul
  rw [monomial_eq]
  exact hmul

theorem supp_coeff_tot_deg_mem_lem : MvpolyPolyTotDegStruct46 := by
  intro ι _ R _ X' δ h s hδ hh h_mem_hyp_26 h_step_hyp_8682 q
  have key : IsMvpolyPolyPropPred84 X' δ h s q.totalDegree (∑ v ∈ q.support, monomial v (q.coeff v)) :=
    Finset.sum_induction _ (IsMvpolyPolyPropPred84 X' δ h s q.totalDegree)
      (fun _ _ => polynomial_rings_prop_of_mvpoly_poly_lem_98) (mvpoly_poly_eq_lem_734 _)
      fun v core_arithmetic_eq_lem_15176 => polynomial_rings_prop_of_tot_deg_lem_8 hδ hh h_step_hyp_8682 h_mem_hyp_26 v _ (le_totalDegree core_arithmetic_eq_lem_15176)
  rw [← q.as_sum] at key
  obtain ⟨-, q₁, e, core_arithmetic_eq_lem_15176, hq, he, heq⟩ := key
  exact ⟨q₁, e, core_arithmetic_eq_lem_15176, hq, fun x => (he x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), heq⟩

end Arithmetic2.AbelianHeights
