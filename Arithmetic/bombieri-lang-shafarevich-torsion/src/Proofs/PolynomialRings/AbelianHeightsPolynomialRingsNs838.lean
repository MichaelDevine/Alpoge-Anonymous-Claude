module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTot

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R]

private def PolynomialRingsNs838 (y : ι) (a G : MvPolynomial ι R) (d k B : ℕ) (V : Finset ι)
    (q : MvPolynomial ι R) : Prop :=
  ∃ Q r : MvPolynomial ι R, a ^ k * q = Q * G + r ∧ r.degreeOf y < d ∧
    Q.totalDegree ≤ B ∧ r.totalDegree ≤ B ∧ Q.vars ⊆ V ∧ r.vars ⊆ V

private theorem mvpoly_poly_deg_lt_lem (m : ι →₀ ℕ) : m.degree = m.sum fun _ e => e := rfl

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_902 {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} (hd : 0 < d) : PolynomialRingsNs838 y a G d k B V 0 :=
  ⟨0, 0, by simp, by simpa using hd, by simp, by simp, by simp, by simp⟩

private theorem PolynomialRingsNs838.add {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} {p q : MvPolynomial ι R} (hp : PolynomialRingsNs838 y a G d k B V p)
    (hq : PolynomialRingsNs838 y a G d k B V q) :
    PolynomialRingsNs838 y a G d k B V (p + q) := by
  classical
  obtain ⟨Q₁, r₁, e₁, h₁, hQ₁, hr₁, h_step_hyp_37574, h_step_hyp_25056⟩ := hp
  obtain ⟨Q₂, r₂, e₂, h₂, hQ₂, hr₂, h_step_hyp_21386, h_step_hyp_7006⟩ := hq
  refine ⟨Q₁ + Q₂, r₁ + r₂, by rw [mul_add, e₁, e₂]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · exact (degreeOf_add_le y r₁ r₂).trans_lt (max_lt h₁ h₂)
  · exact (totalDegree_add Q₁ Q₂).trans (max_le hQ₁ hQ₂)
  · exact (totalDegree_add r₁ r₂).trans (max_le hr₁ hr₂)
  · exact (vars_add_subset Q₁ Q₂).trans (Finset.union_subset h_step_hyp_37574 h_step_hyp_21386)
  · exact (vars_add_subset r₁ r₂).trans (Finset.union_subset h_step_hyp_25056 h_step_hyp_7006)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_310 {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} (hd : 0 < d) (q : MvPolynomial ι R)
    (h : ∀ m ∈ q.support, PolynomialRingsNs838 y a G d k B V (monomial m (q.coeff m))) :
    PolynomialRingsNs838 y a G d k B V q := by
  rw [← support_sum_monomial_coeff q]
  exact Finset.sum_induction _ (PolynomialRingsNs838 y a G d k B V)
    (fun _ _ => PolynomialRingsNs838.add) (polynomial_rings_prop_of_mvpoly_poly_lem_902 hd) h

private theorem deg_eq_zero_of_mvpoly_poly_lem_6 {y : ι} {a : MvPolynomial ι R}
    (ha : ∀ v ∈ a.vars, v ≠ y) (k : ℕ) : (a ^ k).degreeOf y = 0 := by
  by_contra h
  exact ha y (vars_pow a k (mem_vars_iff_degreeOf_ne_zero.mpr h)) rfl

private theorem supp_subset_lem_72 (m : ι →₀ ℕ) (c : R) :
    (monomial m c).vars ⊆ m.support := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [vars_monomial hc]

private theorem deg_le_lem_30 (y : ι) (m : ι →₀ ℕ) (c : R) :
    (monomial m c).degreeOf y ≤ m y := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degreeOf_monomial_eq _ _ hc]

private theorem deg_tot_deg_le_lem_4 (m : ι →₀ ℕ) (c : R) :
    (monomial m c).totalDegree ≤ m.degree :=
  (totalDegree_monomial_le m c).trans_eq rfl

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_416 {y : ι} {a G : MvPolynomial ι R}
    {d k B s : ℕ} {V : Finset ι} (ha : ∀ v ∈ a.vars, v ≠ y) (convex_measure_prop_lem_1812 : a.totalDegree ≤ s)
    (h_subset_hyp_164 : a.vars ⊆ V) (m : ι →₀ ℕ) (c : R) (hm : m y < d) (hB : m.degree + k * s ≤ B)
    (h_supp_subset_hyp_12 : m.support ⊆ V) : PolynomialRingsNs838 y a G d k B V (monomial m c) := by
  classical
  refine ⟨0, a ^ k * monomial m c, by ring, ?_, by simp, ?_, by simp, ?_⟩
  · have h₁ := degreeOf_mul_le y (a ^ k) (monomial m c)
    have h₂ := deg_le_lem_30 y m c
    rw [deg_eq_zero_of_mvpoly_poly_lem_6 ha] at h₁
    omega
  · have h₁ := totalDegree_mul (a ^ k) (monomial m c)
    have h₂ := (totalDegree_pow a k).trans (Nat.mul_le_mul_left k convex_measure_prop_lem_1812)
    have h₃ := deg_tot_deg_le_lem_4 m c
    omega
  · exact (vars_mul _ _).trans (Finset.union_subset ((vars_pow a k).trans h_subset_hyp_164)
      ((supp_subset_lem_72 m c).trans h_supp_subset_hyp_12))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1104 {y : ι}
    {a R₀ : MvPolynomial ι R} {d k B s : ℕ} {V : Finset ι} (convex_measure_prop_lem_1812 : a.totalDegree ≤ s)
    (h_subset_hyp_164 : a.vars ⊆ V) (hR : R₀.degreeOf y < d) (hRs : R₀.totalDegree ≤ s)
    (h_subset_hyp_124 : R₀.vars ⊆ V)
    (ih : ∀ q : MvPolynomial ι R, q.degreeOf y < d + k → q.totalDegree + k * s ≤ B →
      q.vars ⊆ V → PolynomialRingsNs838 y a (a * X y ^ d + R₀) d k B V q)
    (m : ι →₀ ℕ) (c : R) (hdm : d ≤ m y) (hm : m y < d + (k + 1))
    (hB : m.degree + (k + 1) * s ≤ B) (h_supp_subset_hyp_12 : m.support ⊆ V) :
    PolynomialRingsNs838 y a (a * X y ^ d + R₀) d (k + 1) B V (monomial m c) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + Finsupp.single y d :=
    ⟨m - Finsupp.single y d, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hdm)).symm⟩
  have hy : (n + Finsupp.single y d) y = n y + d := by simp
  have IsPolyCoeffNatDegLePred6 : (n + Finsupp.single y d).degree = n.degree + d := by simp
  rw [hy] at hm
  rw [IsPolyCoeffNatDegLePred6] at hB
  have h_supp_subset_hyp_32 : n.support ⊆ V := fun i hi => h_supp_subset_hyp_12 (by
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi ⊢
    omega)
  have matrix_linear_exists_of_surj_lem : (k + 1) * s = k * s + s := add_one_mul k s
  have hsplit : monomial (n + Finsupp.single y d) c = monomial n c * X y ^ d := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hneg : monomial n (-c) = -monomial n c := map_neg _ c
  obtain ⟨Q, r, e, hr, hQ, h_step_hyp_18696, h_step_hyp_5248, vr⟩ := ih (monomial n (-c) * R₀) (by
      have h₁ := degreeOf_mul_le y (monomial n (-c)) R₀
      have h₂ := deg_le_lem_30 y n (-c)
      omega) (by
      have h₁ := totalDegree_mul (monomial n (-c)) R₀
      have h₂ := deg_tot_deg_le_lem_4 n (-c)
      omega)
    ((vars_mul _ _).trans (Finset.union_subset
      ((supp_subset_lem_72 n _).trans h_supp_subset_hyp_32) h_subset_hyp_124))
  refine ⟨a ^ k * monomial n c + Q, r, ?_, hr, ?_, h_step_hyp_18696, ?_, vr⟩
  · rw [hsplit]
    rw [hneg] at e
    linear_combination e
  · have h₁ := totalDegree_add (a ^ k * monomial n c) Q
    have h₂ := totalDegree_mul (a ^ k) (monomial n c)
    have h₃ := (totalDegree_pow a k).trans (Nat.mul_le_mul_left k convex_measure_prop_lem_1812)
    have h₄ := deg_tot_deg_le_lem_4 n c
    omega
  · exact (vars_add_subset _ _).trans (Finset.union_subset ((vars_mul _ _).trans
      (Finset.union_subset ((vars_pow a k).trans h_subset_hyp_164)
        ((supp_subset_lem_72 n c).trans h_supp_subset_hyp_32))) h_step_hyp_5248)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_466 {y : ι} {a R₀ : MvPolynomial ι R} {d s : ℕ}
    {V : Finset ι} (hd : 0 < d) (ha : ∀ v ∈ a.vars, v ≠ y) (convex_measure_prop_lem_1812 : a.totalDegree ≤ s)
    (h_subset_hyp_164 : a.vars ⊆ V) (hR : R₀.degreeOf y < d) (hRs : R₀.totalDegree ≤ s)
    (h_subset_hyp_124 : R₀.vars ⊆ V) (k B : ℕ) (q : MvPolynomial ι R) (hq : q.degreeOf y < d + k)
    (hB : q.totalDegree + k * s ≤ B) (hV : q.vars ⊆ V) :
    PolynomialRingsNs838 y a (a * X y ^ d + R₀) d k B V q := by
  induction k generalizing q with
  | zero => exact ⟨0, q, by simp, by simpa using hq, by simp, by simpa using hB, by simp, hV⟩
  | succ k ih =>
    refine polynomial_rings_prop_of_mvpoly_poly_lem_310 hd q fun m hm => ?_
    have h_step_hyp_32508 : m y < d + (k + 1) := (monomial_le_degreeOf y hm).trans_lt hq
    have h_deg_hyp_10 : m.degree + (k + 1) * s ≤ B := by
      have := le_totalDegree hm
      rw [← mvpoly_poly_deg_lt_lem] at this
      omega
    have h_supp_subset_hyp_12 : m.support ⊆ V := fun i hi => hV ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
    rcases lt_or_ge (m y) d with h | h
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_416 ha convex_measure_prop_lem_1812 h_subset_hyp_164 m _ h h_deg_hyp_10 h_supp_subset_hyp_12
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1104 convex_measure_prop_lem_1812 h_subset_hyp_164 hR hRs h_subset_hyp_124 ih m _ h h_step_hyp_32508 h_deg_hyp_10 h_supp_subset_hyp_12

theorem polynomial_rings_lt_lem_4 : MvpolyPolyDegStruct2 := by
  intro ι _ R _ y a R₀ d s hR ha convex_measure_prop_lem_1812 h_le_hyp_6126 q
  have hd : 0 < d := (Nat.zero_le _).trans_lt hR
  by_cases ha0 : a = 0
  · exact ⟨0, 0, by simp [ha0], by simpa using hd, by simp, by simp, by simp, by simp⟩
  have hcoeff : ∀ n : ι →₀ ℕ, (a * X y ^ d + R₀).coeff n =
      (if Finsupp.single y d ≤ n then a.coeff (n - Finsupp.single y d) else 0) +
        R₀.coeff n := by
    intro n
    have hsum : (a * X y ^ d + R₀).coeff n = (a * X y ^ d).coeff n + R₀.coeff n := by simp
    rw [hsum, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs <;> simp
  have h_supp_subset_hyp_20 : R₀.support ⊆ (a * X y ^ d + R₀).support := by
    intro n hn
    have hny := (monomial_le_degreeOf y hn).trans_lt hR
    have hle : ¬ Finsupp.single y d ≤ n := fun h => by
      have := Finsupp.single_le_iff.mp h
      omega
    rw [mem_support_iff] at hn ⊢
    rw [hcoeff]
    simpa [hle] using hn
  have haG : ∀ n ∈ a.support, n + Finsupp.single y d ∈ (a * X y ^ d + R₀).support := by
    intro n hn
    have h_step_hyp_14068 : R₀.coeff (n + Finsupp.single y d) = 0 :=
      notMem_support_iff.mp (notMem_support_of_degreeOf_lt y (by simp; omega))
    rw [mem_support_iff] at hn ⊢
    rw [hcoeff, h_step_hyp_14068, add_zero, ite_eq_left_of_eq_true _ _ (eq_true le_add_self),
      add_tsub_cancel_right]
    exact hn
  have h_subset_hyp_164 : a.vars ⊆ (a * X y ^ d + R₀).vars := by
    intro i hi
    obtain ⟨n, hn, core_arithmetic_prop_lem_2620⟩ := (mem_vars_iff_mem_support i).mp hi
    refine (mem_vars_iff_mem_support i).mpr ⟨_, haG n hn, ?_⟩
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at core_arithmetic_prop_lem_2620 ⊢
    omega
  have h_subset_hyp_124 : R₀.vars ⊆ (a * X y ^ d + R₀).vars := by
    intro i hi
    obtain ⟨n, hn, core_arithmetic_prop_lem_2620⟩ := (mem_vars_iff_mem_support i).mp hi
    exact (mem_vars_iff_mem_support i).mpr ⟨n, h_supp_subset_hyp_20 hn, core_arithmetic_prop_lem_2620⟩
  have hRs : R₀.totalDegree ≤ s := (totalDegree_le_of_support_subset h_supp_subset_hyp_20).trans h_le_hyp_6126
  have hq : q.degreeOf y < d + (q.totalDegree + 1) := by
    have : q.degreeOf y ≤ q.totalDegree := degreeOf_le_iff.mpr fun m hm =>
      (Finsupp.le_degree y m).trans ((mvpoly_poly_deg_lt_lem m).trans_le (le_totalDegree hm))
    omega
  have hB : q.totalDegree + (q.totalDegree + 1) * s ≤ (q.totalDegree + 1) * (s + 1) := by
    rw [Nat.mul_succ]
    omega
  obtain ⟨Q, r, e, hr, hQ, h_step_hyp_18696, h_step_hyp_5248, vr⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_466
    (V := q.vars ∪ (a * X y ^ d + R₀).vars) hd ha convex_measure_prop_lem_1812
    (h_subset_hyp_164.trans Finset.subset_union_right) hR hRs (h_subset_hyp_124.trans Finset.subset_union_right)
    (q.totalDegree + 1) _ q hq hB Finset.subset_union_left
  exact ⟨Q, r, e, hr, hQ, h_step_hyp_18696, fun v core_arithmetic_eq_lem_15176 => Finset.mem_union.mp (h_step_hyp_5248 core_arithmetic_eq_lem_15176),
    fun v core_arithmetic_eq_lem_15176 => Finset.mem_union.mp (vr core_arithmetic_eq_lem_15176)⟩

end Arithmetic2.AbelianHeights
