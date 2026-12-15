module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace Arithmetic2.PolynomialRingsLiftNs

variable {R : Type*} [CommRing R]

structure PolynomialRingsLiftNs2 (ν : R → ℕ) : Prop where
  zero : ν 0 = 0
  one_le : ν 1 ≤ 1
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  mul_le : ∀ x y, ν (x * y) ≤ ν x * ν y
  neg : ∀ x, ν (-x) = ν x

structure PolynomialRingsLiftNs4 (δ : R → ℕ) : Prop where
  zero : δ 0 = 0
  one : δ 1 = 0
  add_le : ∀ x y, δ (x + y) ≤ max (δ x) (δ y)
  mul_le : ∀ x y, δ (x * y) ≤ δ x + δ y
  neg : ∀ x, δ (-x) = δ x

namespace PolynomialRingsLiftNs2
variable {ν : R → ℕ}

theorem combinatorics_graph_le_lem_32 (h : PolynomialRingsLiftNs2 ν) (x y : R) : ν (x - y) ≤ ν x + ν y := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

theorem log_card_sum_le_lem_2 (h : PolynomialRingsLiftNs2 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν h.zero.le h.add_le s f

theorem prod_le_lem (h : PolynomialRingsLiftNs2 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h.mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem artin_galois_le_of_nat_deg_lem (h : PolynomialRingsLiftNs2 ν) (x : R) (k : ℕ) : ν (x ^ k) ≤ ν x ^ k := by
  induction k with
  | zero => simpa using h.one_le
  | succ k ih => rw [pow_succ, pow_succ]; exact (h.mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem mvpoly_poly_supp_le_lem_80 (h : PolynomialRingsLiftNs2 ν) {τ : Type*} (f : τ → R) (hf : ∀ i, ν (f i) ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (P : MvPolynomial τ ℤ) :
    ν (MvPolynomial.aeval f P) ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (h.log_card_sum_le_lem_2 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hp : ν (∏ i ∈ d.support, f i ^ d i) ≤ 1 :=
    (h.prod_le_lem _ _).trans (Finset.prod_le_one
      fun i _ => (h.artin_galois_le_of_nat_deg_lem _ _).trans (pow_le_one₀ (Nat.zero_le _) (hf i)))
  calc ν (algebraMap ℤ R (P.coeff d) * ∏ i ∈ d.support, f i ^ d i)
      ≤ ν (algebraMap ℤ R (P.coeff d)) * ν (∏ i ∈ d.support, f i ^ d i) := h.mul_le _ _
    _ ≤ (P.coeff d).natAbs * 1 := Nat.mul_le_mul (hc _) hp
    _ = (P.coeff d).natAbs := mul_one _

theorem poly_coeff_nat_deg_le_lem_14 (h : PolynomialRingsLiftNs2 ν) (x : R) (hx : ν x ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (Φ : Polynomial ℤ) :
    ν (Polynomial.aeval x Φ) ≤ ∑ i ∈ Finset.range (Φ.natDegree + 1), (Φ.coeff i).natAbs := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (h.log_card_sum_le_lem_2 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def]
  calc ν (algebraMap ℤ R (Φ.coeff i) * x ^ i) ≤ ν (algebraMap ℤ R (Φ.coeff i)) * ν (x ^ i) :=
      h.mul_le _ _
    _ ≤ (Φ.coeff i).natAbs * 1 := Nat.mul_le_mul (hc _) ((h.artin_galois_le_of_nat_deg_lem _ _).trans (pow_le_one₀
        (Nat.zero_le _) hx))
    _ = (Φ.coeff i).natAbs := mul_one _

end PolynomialRingsLiftNs2

namespace PolynomialRingsLiftNs4
variable {δ : R → ℕ}

theorem log_card_sum_le_lem_2 (h : PolynomialRingsLiftNs4 δ) {ι : Type*} (s : Finset ι) (f : ι → R) {c : ℕ} (hf : ∀ i ∈ s,
    δ (f i) ≤ c) :
    δ (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem prod_le_lem (h : PolynomialRingsLiftNs4 δ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h.mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem artin_galois_le_of_nat_deg_lem (h : PolynomialRingsLiftNs4 δ) (x : R) (k : ℕ) : δ (x ^ k) ≤ k * δ x := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (h.mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem mvpoly_poly_supp_le_lem_80 (h : PolynomialRingsLiftNs4 δ) {τ : Type*} (f : τ → R) (hf : ∀ i, δ (f i) ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (P : MvPolynomial τ ℤ) :
    δ (MvPolynomial.aeval f P) ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine h.log_card_sum_le_lem_2 _ _ fun d hd => (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  refine (h.prod_le_lem _ _).trans ((Finset.sum_le_sum fun i _ => (h.artin_galois_le_of_nat_deg_lem _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hd

theorem poly_coeff_nat_deg_le_lem_14 (h : PolynomialRingsLiftNs4 δ) (x : R) (hx : δ x ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (Φ : Polynomial ℤ) :
    δ (Polynomial.aeval x Φ) ≤ Φ.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine h.log_card_sum_le_lem_2 _ _ fun i hi => ?_
  rw [Algebra.smul_def]
  refine (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  exact (h.artin_galois_le_of_nat_deg_lem _ _).trans ((Nat.mul_le_mul_left _ hx).trans (by simp at hi; omega))

end PolynomialRingsLiftNs4

theorem mvpoly_poly_tot_deg_eq_lem_4 : PolynomialRingsLiftNs2 Int.natAbs :=
  ⟨rfl, by simp, Int.natAbs_add_le, fun x y => (Int.natAbs_mul x y).le, Int.natAbs_neg⟩

theorem mvpoly_poly_tot_deg_eq_lem_26 {σ : Type*} : PolynomialRingsLiftNs4 (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ) :=
  ⟨MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_add,
    MvPolynomial.totalDegree_mul, MvPolynomial.totalDegree_neg⟩

section Lift
variable {σ : Type*} {ν δ : R → ℕ}

def mvpolyPolySuppDef_6 (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ := ∑ m ∈ p.support, ν (p.coeff m)

def polySuppCoeffDef (δ : R → ℕ) (p : MvPolynomial σ R) : ℕ := p.support.sup fun m => δ (p.coeff m)

def polySuppCoeffDef_2 (ν : R → ℕ) (p : Polynomial R) : ℕ := ∑ i ∈ p.support, ν (p.coeff i)

def mvpolyPolySuppDef_68 (δ : R → ℕ) (p : Polynomial R) : ℕ := p.support.sup fun i => δ (p.coeff i)

theorem coeff_sum_mem_of_mvpoly_poly_lem_34 (h0 : ν 0 = 0) {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : mvpolyPolySuppDef_6 ν p = ∑ m ∈ s, ν (p.coeff m) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, h0]

theorem coeff_sum_mem_of_poly_supp_lem_2 (h0 : ν 0 = 0) {p : Polynomial R} {s : Finset ℕ} (hs : p.support ⊆ s)
    :
    polySuppCoeffDef_2 ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [Polynomial.notMem_support_iff.1 hi, h0]

theorem coeff_le_of_mvpoly_poly_lem_54 (h0 : ν 0 = 0) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : ν (p.coeff m) ≤ mvpolyPolySuppDef_6 ν p
    := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem supp_coeff_le_of_poly_lem_8 (h0 : ν 0 = 0) (p : Polynomial R) (i : ℕ) : ν (p.coeff i) ≤ polySuppCoeffDef_2 ν p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (f := fun i => ν (p.coeff i)) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem card_supp_le_of_mvpoly_poly_lem_36 (hpos : ∀ x : R, x ≠ 0 → 1 ≤ ν x) (p : MvPolynomial σ R) :
    p.support.card ≤ mvpolyPolySuppDef_6 ν p := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => hpos _ (MvPolynomial.mem_support_iff.1 hm)

theorem mvpoly_poly_le_lem_152 (h0 : ν 0 = 0) (m : σ →₀ ℕ) (c : R) : mvpolyPolySuppDef_6 ν (MvPolynomial.monomial m
    c) ≤ ν c := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_34 h0 MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem poly_le_lem_42 (h0 : ν 0 = 0) (i : ℕ) (c : R) : polySuppCoeffDef_2 ν (Polynomial.monomial i c)
    ≤ ν c := by
  classical
  rw [coeff_sum_mem_of_poly_supp_lem_2 h0 (Polynomial.support_monomial_subset i c), Finset.sum_singleton,
    Polynomial.coeff_monomial]
  simp

theorem polynomial_rings_le_of_mvpoly_poly_lem_184 (h : PolynomialRingsLiftNs2 ν) (p q : MvPolynomial σ R) : mvpolyPolySuppDef_6 ν (p + q) ≤ mvpolyPolySuppDef_6 ν p +
    mvpolyPolySuppDef_6 ν q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_34 h.zero MvPolynomial.support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_34 (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_34 (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using h.add_le (p.coeff m) (q.coeff m)

theorem polynomial_rings_le_of_poly_lem_8 (h : PolynomialRingsLiftNs2 ν) (p q : Polynomial R) : polySuppCoeffDef_2 ν (p + q) ≤ polySuppCoeffDef_2 ν p +
    polySuppCoeffDef_2 ν q := by
  classical
  rw [coeff_sum_mem_of_poly_supp_lem_2 h.zero Polynomial.support_add,
    coeff_sum_mem_of_poly_supp_lem_2 (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    coeff_sum_mem_of_poly_supp_lem_2 (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h.add_le (p.coeff i) (q.coeff i)

theorem PolynomialRingsLiftNs2.matrix_linear_eq_lem_120 (h : PolynomialRingsLiftNs2 ν) : PolynomialRingsLiftNs2 (mvpolyPolySuppDef_6 ν : MvPolynomial σ R → ℕ) where
  zero := by simp [mvpolyPolySuppDef_6]
  one_le := by
    have := mvpoly_poly_le_lem_152 (σ := σ) h.zero 0 (1 : R)
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1] at this
    exact this.trans h.one_le
  add_le := polynomial_rings_le_of_mvpoly_poly_lem_184 h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
      rw [Finset.sum_mul_sum]
      simp only [MvPolynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := σ →₀ ℕ) (mvpolyPolySuppDef_6 ν : MvPolynomial σ R → ℕ) (by
        simp [mvpolyPolySuppDef_6]) (polynomial_rings_le_of_mvpoly_poly_lem_184 h)
    rw [e]
    calc mvpolyPolySuppDef_6 ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (mvpoly_poly_le_lem_152 h.zero _ _).trans (h.mul_le _ _)))
      _ = mvpolyPolySuppDef_6 ν p * mvpolyPolySuppDef_6 ν q := by rw [mvpolyPolySuppDef_6, mvpolyPolySuppDef_6, Finset.sum_mul_sum]
  neg p := by simp [mvpolyPolySuppDef_6, h.neg]

theorem PolynomialRingsLiftNs2.witt_subspace_eq_of_mvpoly_poly_lem (h : PolynomialRingsLiftNs2 ν) : PolynomialRingsLiftNs2 (polySuppCoeffDef_2 ν : Polynomial R → ℕ) where
  zero := by simp [polySuppCoeffDef_2]
  one_le := by
    have := poly_le_lem_42 h.zero 0 (1 : R)
    rw [Polynomial.monomial_zero_left, Polynomial.C_1] at this
    exact this.trans h.one_le
  add_le := polynomial_rings_le_of_poly_lem_8 h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [Polynomial.as_sum_support p, Polynomial.as_sum_support q]
      rw [Finset.sum_mul_sum]
      simp only [Polynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := ℕ) (polySuppCoeffDef_2 ν : Polynomial R → ℕ) (by simp
        [polySuppCoeffDef_2])
      (polynomial_rings_le_of_poly_lem_8 h)
    rw [e]
    calc polySuppCoeffDef_2 ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (poly_le_lem_42 h.zero _ _).trans (h.mul_le _ _)))
      _ = polySuppCoeffDef_2 ν p * polySuppCoeffDef_2 ν q := by rw [polySuppCoeffDef_2, polySuppCoeffDef_2, Finset.sum_mul_sum]
  neg p := by simp [polySuppCoeffDef_2, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem coeff_iff_of_mvpoly_poly_lem_4 (h0 : δ 0 = 0) {p : MvPolynomial σ R} {c : ℕ} : polySuppCoeffDef δ p ≤ c ↔ ∀ m,
    δ (p.coeff m) ≤ c := by
  refine ⟨fun hp m => ?_, fun hp => Finset.sup_le fun m _ => hp m⟩
  by_cases hm : m ∈ p.support
  · exact (Finset.le_sup (f := fun m => δ (p.coeff m)) hm).trans hp
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_iff_of_poly_lem_4 (h0 : δ 0 = 0) {p : Polynomial R} {c : ℕ} : mvpolyPolySuppDef_68 δ p ≤ c ↔ ∀ i,
    δ (p.coeff i) ≤ c := by
  refine ⟨fun hp i => ?_, fun hp => Finset.sup_le fun i _ => hp i⟩
  by_cases hi : i ∈ p.support
  · exact (Finset.le_sup (f := fun i => δ (p.coeff i)) hi).trans hp
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem PolynomialRingsLiftNs4.matrix_linear_eq_lem_120 (h : PolynomialRingsLiftNs4 δ) : PolynomialRingsLiftNs4 (polySuppCoeffDef δ : MvPolynomial σ R → ℕ) where
  zero := by simp [polySuppCoeffDef]
  one := by
    classical
    refine Nat.le_zero.1 ((coeff_iff_of_mvpoly_poly_lem_4 h.zero).2 fun m => ?_)
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coeff_iff_of_mvpoly_poly_lem_4 h.zero).2 fun m => by
    have e : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [e]
    exact (h.add_le (p.coeff m) (q.coeff m)).trans (max_le_max ((coeff_iff_of_mvpoly_poly_lem_4 h.zero).1 le_rfl m)
        ((coeff_iff_of_mvpoly_poly_lem_4 h.zero).1 le_rfl m))
  mul_le p q := (coeff_iff_of_mvpoly_poly_lem_4 h.zero).2 fun m => by
    classical
    rw [MvPolynomial.coeff_mul]
    exact h.log_card_sum_le_lem_2 _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coeff_iff_of_mvpoly_poly_lem_4 h.zero).1 le_rfl _) ((coeff_iff_of_mvpoly_poly_lem_4 h.zero).1 le_rfl _))
  neg p := by simp [polySuppCoeffDef, h.neg]

theorem PolynomialRingsLiftNs4.witt_subspace_eq_of_mvpoly_poly_lem (h : PolynomialRingsLiftNs4 δ) : PolynomialRingsLiftNs4 (mvpolyPolySuppDef_68 δ : Polynomial R → ℕ) where
  zero := by simp [mvpolyPolySuppDef_68]
  one := by
    refine Nat.le_zero.1 ((coeff_iff_of_poly_lem_4 h.zero).2 fun i => ?_)
    rw [Polynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coeff_iff_of_poly_lem_4 h.zero).2 fun i => by
    rw [Polynomial.coeff_add]
    exact (h.add_le _ _).trans (max_le_max ((coeff_iff_of_poly_lem_4 h.zero).1 le_rfl i) ((coeff_iff_of_poly_lem_4
        h.zero).1 le_rfl i))
  mul_le p q := (coeff_iff_of_poly_lem_4 h.zero).2 fun i => by
    rw [Polynomial.coeff_mul]
    exact h.log_card_sum_le_lem_2 _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coeff_iff_of_poly_lem_4 h.zero).1 le_rfl _) ((coeff_iff_of_poly_lem_4 h.zero).1 le_rfl _))
  neg p := by simp [mvpolyPolySuppDef_68, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem mvpoly_poly_le_lem_118 (h0 : δ 0 = 0) (m : σ →₀ ℕ) (c : R) : polySuppCoeffDef δ (MvPolynomial.monomial m c)
    ≤ δ c := by
  classical
  refine (coeff_iff_of_mvpoly_poly_lem_4 h0).2 fun m' => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem poly_le_lem_6 (h0 : δ 0 = 0) (i : ℕ) (c : R) : mvpolyPolySuppDef_68 δ (Polynomial.monomial i c) ≤
    δ c := by
  classical
  refine (coeff_iff_of_poly_lem_4 h0).2 fun i' => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem mvpoly_poly_le_lem_128 (h0 : ν 0 = 0) (c : R) : mvpolyPolySuppDef_6 ν (MvPolynomial.C c : MvPolynomial σ R) ≤ ν c
    := by
  rw [MvPolynomial.C_apply]; exact mvpoly_poly_le_lem_152 h0 0 c

theorem mvpoly_poly_le_lem_38 (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) (i : σ) : mvpolyPolySuppDef_6 ν (MvPolynomial.X i :
    MvPolynomial σ R) ≤ 1 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  exact (mvpoly_poly_le_lem_152 h0 _ 1).trans h1

theorem poly_eq_zero_lem_22 (h0 : ν 0 = 0) (c : R) : polySuppCoeffDef_2 ν (Polynomial.C c) ≤ ν c := by
  rw [← Polynomial.monomial_zero_left]; exact poly_le_lem_42 h0 0 c

theorem poly_le_lem_4 (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) : polySuppCoeffDef_2 ν (Polynomial.X : Polynomial R) ≤ 1
    := by
  rw [← Polynomial.monomial_one_one_eq_X]; exact (poly_le_lem_42 h0 1 1).trans h1

theorem mvpoly_poly_eq_zero_lem_214 (h0 : δ 0 = 0) (c : R) : polySuppCoeffDef δ (MvPolynomial.C c : MvPolynomial σ R) ≤ δ c :=
    by
  rw [MvPolynomial.C_apply]; exact mvpoly_poly_le_lem_118 h0 0 c

theorem mvpoly_poly_le_lem_26 (h0 : δ 0 = 0) (h1 : δ 1 = 0) (i : σ) : polySuppCoeffDef δ (MvPolynomial.X i : MvPolynomial
    σ R) ≤ 0 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial, ← h1]
  exact mvpoly_poly_le_lem_118 h0 _ 1

theorem poly_eq_zero_lem_16 (h0 : δ 0 = 0) (c : R) : mvpolyPolySuppDef_68 δ (Polynomial.C c) ≤ δ c := by
  rw [← Polynomial.monomial_zero_left]; exact poly_le_lem_6 h0 0 c

theorem poly_le_lem_30 (h0 : δ 0 = 0) (h1 : δ 1 = 0) : mvpolyPolySuppDef_68 δ (Polynomial.X : Polynomial R) ≤ 0 :=
    by
  rw [← Polynomial.monomial_one_one_eq_X, ← h1]; exact poly_le_lem_6 h0 1 1

theorem PolynomialRingsLiftNs4.combinatorics_graph_le_lem_32 (h : PolynomialRingsLiftNs4 δ) (x y : R) : δ (x - y) ≤ max (δ x) (δ y) := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

end Lift

end Arithmetic2.PolynomialRingsLiftNs
