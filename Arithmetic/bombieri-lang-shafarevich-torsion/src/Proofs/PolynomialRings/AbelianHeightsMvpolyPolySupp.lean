module
public import Proofs.CombinatoricsGraph.AbelianHeightsMvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Polynomial

section h_step_hyp_30042

variable {σ : Type*}

def mvpolyPolySuppDef_8 (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, mvpolyPolySuppDef_32 (P.coeff n)

def PolynomialRingsNs2288 (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ mvpolyPolySuppDef_8 P ≤ B

private theorem coeff_sum_mem_of_mvpoly_poly_lem_66 {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : mvpolyPolySuppDef_8 P = ∑ n ∈ s, mvpolyPolySuppDef_32 (P.coeff n) := by
  unfold mvpolyPolySuppDef_8
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, mvpoly_poly_eq_zero_lem_110]

theorem coeff_le_of_mvpoly_poly_lem_34 (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    mvpolyPolySuppDef_32 (P.coeff n) ≤ mvpolyPolySuppDef_8 P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => mvpolyPolySuppDef_32 (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, mvpoly_poly_eq_zero_lem_110]
    exact Nat.zero_le _

theorem polynomial_rings_le_of_mvpoly_poly_lem_46 (P Q : (MvPolynomial σ ℤ)[X]) :
    mvpolyPolySuppDef_8 (P + Q) ≤ mvpolyPolySuppDef_8 P + mvpolyPolySuppDef_8 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_66 (s := P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_66 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_66 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact combinatorics_graph_le_of_mvpoly_poly_lem_50 _ _

@[simp] theorem mvpoly_poly_supp_le_lem_106 (P : (MvPolynomial σ ℤ)[X]) : mvpolyPolySuppDef_8 (-P) = mvpolyPolySuppDef_8 P := by
  simp [mvpolyPolySuppDef_8, support_neg]

theorem sum_le_of_mvpoly_poly_lem_60 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    mvpolyPolySuppDef_8 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_8 (f i) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyPolySuppDef_8]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (polynomial_rings_le_of_mvpoly_poly_lem_46 _ _).trans (Nat.add_le_add_left ih _)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1250 (p : MvPolynomial σ ℤ) (n : ℕ) :
    mvpolyPolySuppDef_8 (C p * X ^ n) = mvpolyPolySuppDef_32 p := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_66 (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem polynomial_rings_le_of_mvpoly_poly_lem_164 (P Q : (MvPolynomial σ ℤ)[X]) :
    mvpolyPolySuppDef_8 (P * Q) ≤ mvpolyPolySuppDef_8 P * mvpolyPolySuppDef_8 Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc mvpolyPolySuppDef_8 (P * Q)
      = mvpolyPolySuppDef_8 ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          mvpolyPolySuppDef_8 (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (sum_le_of_mvpoly_poly_lem_60 _ _).trans (Finset.sum_le_sum fun i _ => sum_le_of_mvpoly_poly_lem_60 _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, mvpolyPolySuppDef_32 (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          polynomial_rings_eq_of_mvpoly_poly_lem_1250]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, mvpolyPolySuppDef_32 (P.coeff i) * mvpolyPolySuppDef_32 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => combinatorics_graph_le_of_mvpoly_poly_lem_12 _ _
    _ = mvpolyPolySuppDef_8 P * mvpolyPolySuppDef_8 Q := by rw [mvpolyPolySuppDef_8, mvpolyPolySuppDef_8, Finset.sum_mul_sum]

end h_step_hyp_30042

namespace PolynomialRingsNs2288

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : PolynomialRingsNs2288 D B P) (hD : D ≤ D') (hB : B ≤ B') : PolynomialRingsNs2288 D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : PolynomialRingsNs2288 D B P) (n : ℕ) : CombinatoricsGraphNs1108 D B (P.coeff n) := by
  exact ⟨h.2.1 n, (coeff_le_of_mvpoly_poly_lem_34 P n).trans h.2.2⟩

private theorem poly_prop_of_mvpoly_lem_8 {p : MvPolynomial σ ℤ} (h : CombinatoricsGraphNs1108 D B p) (n : ℕ) :
    PolynomialRingsNs2288 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1250]
    exact h.2

theorem mvpoly_poly_eq_lem_20 (D B : ℕ) : PolynomialRingsNs2288 D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [mvpolyPolySuppDef_8]⟩

theorem mvpoly_poly_eq_lem (D : ℕ) : PolynomialRingsNs2288 D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using poly_prop_of_mvpoly_lem_8 (CombinatoricsGraphNs1108.mvpoly_poly_eq_lem (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : CombinatoricsGraphNs1108 D B p) : PolynomialRingsNs2288 D B (Polynomial.C p) := by
  simpa using poly_prop_of_mvpoly_lem_8 h 0

theorem combinatorics_graph_eq_lem_22 (D : ℕ) (c : ℤ) : PolynomialRingsNs2288 D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using poly_prop_of_mvpoly_lem_8 (CombinatoricsGraphNs1108.combinatorics_graph_eq_lem_22 (σ := σ) D c) 0

theorem X : PolynomialRingsNs2288 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using poly_prop_of_mvpoly_lem_8 (CombinatoricsGraphNs1108.mvpoly_poly_eq_lem (σ := σ) 1) 1

theorem poly_prop_of_mvpoly_lem_26 {p : MvPolynomial σ ℤ} (h : CombinatoricsGraphNs1108 D B p) (n : ℕ) :
    PolynomialRingsNs2288 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact poly_prop_of_mvpoly_lem_8 h n

theorem add (hP : PolynomialRingsNs2288 D B P) (hQ : PolynomialRingsNs2288 D' B' Q) :
    PolynomialRingsNs2288 (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (polynomial_rings_le_of_mvpoly_poly_lem_46 _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem mvpoly_poly_eq_lem_14 (hP : PolynomialRingsNs2288 D B P) : PolynomialRingsNs2288 D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [mvpoly_poly_supp_le_lem_106]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem core_arithmetic_prop_lem_12 (hP : PolynomialRingsNs2288 D B P) (hQ : PolynomialRingsNs2288 D' B' Q) :
    PolynomialRingsNs2288 (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.mvpoly_poly_eq_lem_14

theorem mul (hP : PolynomialRingsNs2288 D B P) (hQ : PolynomialRingsNs2288 D' B' Q) :
    PolynomialRingsNs2288 (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (polynomial_rings_le_of_mvpoly_poly_lem_164 _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : PolynomialRingsNs2288 D B P) (n : ℕ) : PolynomialRingsNs2288 (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, PolynomialRingsNs2288 D B (f i)) : PolynomialRingsNs2288 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_20 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, PolynomialRingsNs2288 D B (f i)) :
    PolynomialRingsNs2288 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem sum_mem_of_mvpoly_poly_lem_42 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, PolynomialRingsNs2288 D (b i) (f i)) : PolynomialRingsNs2288 D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_20 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem sum_prod_mem_of_mvpoly_poly_lem_32 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, PolynomialRingsNs2288 (d i) (b i) (f i)) :
    PolynomialRingsNs2288 (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem coeff_prop_lem_30 (hP : PolynomialRingsNs2288 D B P) (n : ℕ) :
    CombinatoricsGraphNs1108 D (mvpolyPolySuppDef_32 (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem mvpoly_poly_deriv_mem_lem (hP : PolynomialRingsNs2288 D B P) : PolynomialRingsNs2288 D (D * B) (Polynomial.derivative P) := by
  have h_abs_hyp_36 : ∀ n ∈ P.support, PolynomialRingsNs2288 D (D * mvpolyPolySuppDef_32 (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have h_le_hyp_7018 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : CombinatoricsGraphNs1108 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using CombinatoricsGraphNs1108.combinatorics_graph_eq_lem_22 (σ := σ) 0 (n : ℤ)
    have hm : CombinatoricsGraphNs1108 D (mvpolyPolySuppDef_32 (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (coeff_prop_lem_30 hP n).mul hcast
      simpa using this
    refine (poly_prop_of_mvpoly_lem_26 hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ h_le_hyp_7018
  have hs := sum_mem_of_mvpoly_poly_lem_42 _ _ _ h_abs_hyp_36
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : PolynomialRingsNs2288 D B P) (hQ : PolynomialRingsNs2288 D' B' Q) :
    PolynomialRingsNs2288 (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have h_abs_hyp_36 : ∀ e ∈ P.support, PolynomialRingsNs2288 (D + D * D') (mvpolyPolySuppDef_32 (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have h_le_hyp_5946 : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (coeff_prop_lem_30 hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h_le_hyp_5946) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') h_le_hyp_5946))
  have hs := sum_mem_of_mvpoly_poly_lem_42 _ _ _ h_abs_hyp_36
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem poly_coeff_eq_of_mvpoly_lem_2 {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem poly_coeff_le_of_mvpoly_lem_26 {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : PolynomialRingsNs2288 D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      mvpolyPolySuppDef_8 (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have IsPolyCoeffNatDegLePred6 : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (mvpoly_poly_eq_lem (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, h_eq_hyp_5826, h_step_hyp_35838⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have core_arithmetic_exists_lem_630 : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have log_height_le_lem_26 := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at log_height_le_lem_26
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * log_height_le_lem_26
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact h_eq_hyp_5826 k
    have hxs : mvpolyPolySuppDef_8 (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (polynomial_rings_le_of_mvpoly_poly_lem_164 _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc mvpolyPolySuppDef_8 Polynomial.X * mvpolyPolySuppDef_8 r ≤ 1 * mvpolyPolySuppDef_8 r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact h_step_hyp_35838
    have hq := poly_coeff_eq_of_mvpoly_lem_2 hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : mvpolyPolySuppDef_32 a ≤ (B' + 1) ^ n := (coeff_le_of_mvpoly_poly_lem_34 q _).trans hxs
    refine ⟨IsPolyCoeffNatDegLePred6 _, fun k => ?_, ?_⟩
    · rw [core_arithmetic_exists_lem_630, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [core_arithmetic_exists_lem_630, hq]
      refine (polynomial_rings_le_of_mvpoly_poly_lem_46 _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [mvpoly_poly_supp_le_lem_106]
      have h_mem_hyp_3354 : mvpolyPolySuppDef_8 (Polynomial.C a) ≤ mvpolyPolySuppDef_32 a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (polynomial_rings_le_of_mvpoly_poly_lem_164 (Polynomial.C a) c).trans
        (Nat.mul_le_mul (h_mem_hyp_3354.trans ha) hcs.2.2)
      calc mvpolyPolySuppDef_8 q + mvpolyPolySuppDef_8 (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem matrix_linear_prop_of_nat_deg_lem {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : PolynomialRingsNs2288 D' B' c)
    (hP : PolynomialRingsNs2288 D B P) :
    PolynomialRingsNs2288 ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact mvpoly_poly_eq_lem_20 _ _
  have h_abs_hyp_36 : ∀ n ∈ P.support, PolynomialRingsNs2288 ((D + 1) * (D' + 1))
      (mvpolyPolySuppDef_32 (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have h_le_hyp_7018 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := poly_coeff_le_of_mvpoly_lem_26 hc hc1 hcs n
    have hr : PolynomialRingsNs2288 (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (coeff_prop_lem_30 hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ h_le_hyp_7018
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') h_le_hyp_7018)
  have hs := sum_mem_of_mvpoly_poly_lem_42 _ _ _ h_abs_hyp_36
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, PolynomialRingsNs2288 D B (x v)) :
    PolynomialRingsNs2288 (G.totalDegree * D) (mvpolyPolySuppDef_32 G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have h_abs_hyp_36 : ∀ m ∈ G.support, PolynomialRingsNs2288 (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have IsPolyCoeffNatDegLePred6 : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_32 Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at mvpoly_poly_tot_deg_le_lem_206
    have hc : PolynomialRingsNs2288 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact combinatorics_graph_eq_lem_22 0 _
    refine (hc.mul mvpoly_poly_tot_deg_le_lem_206).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D IsPolyCoeffNatDegLePred6
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) IsPolyCoeffNatDegLePred6))
  have hs := sum_mem_of_mvpoly_poly_lem_42 _ _ _ h_abs_hyp_36
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end PolynomialRingsNs2288

end Arithmetic2.AbelianHeights
