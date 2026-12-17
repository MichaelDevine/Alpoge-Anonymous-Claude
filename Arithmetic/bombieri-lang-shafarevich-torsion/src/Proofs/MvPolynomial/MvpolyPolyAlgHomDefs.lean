module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace aux_sym_5167.MvpolyPolyNs9

variable {R : Type*} [CommRing R]

structure AuxNs1665 (ν : R → ℕ) : Prop where
  zero : ν 0 = 0
  one_le : ν 1 ≤ 1
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  mul_le : ∀ x y, ν (x * y) ≤ ν x * ν y
  neg : ∀ x, ν (-x) = ν x

structure AuxNs5155 (δ : R → ℕ) : Prop where
  zero : δ 0 = 0
  one : δ 1 = 0
  add_le : ∀ x y, δ (x + y) ≤ max (δ x) (δ y)
  mul_le : ∀ x y, δ (x * y) ≤ δ x + δ y
  neg : ∀ x, δ (-x) = δ x

namespace AuxNs1665
variable {ν : R → ℕ}

theorem aux_lem_490 (h : AuxNs1665 ν) (x y : R) : ν (x - y) ≤ ν x + ν y := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

theorem aux_lem_504 (h : AuxNs1665 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν h.zero.le h.add_le s f

theorem aux_le_lem_9 (h : AuxNs1665 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h.mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aux_sym_32 (h : AuxNs1665 ν) (x : R) (k : ℕ) : ν (x ^ k) ≤ ν x ^ k := by
  induction k with
  | zero => simpa using h.one_le
  | succ k ih => rw [pow_succ, pow_succ]; exact (h.mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem aeval_of_mvpoly_alg_hom_lem (h : AuxNs1665 ν) {τ : Type*} (f : τ → R) (hf : ∀ i, ν (f i) ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (P : MvPolynomial τ ℤ) :
    ν (MvPolynomial.aeval f P) ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (h.aux_lem_504 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hp : ν (∏ i ∈ d.support, f i ^ d i) ≤ 1 :=
    (h.aux_le_lem_9 _ _).trans (Finset.prod_le_one
      fun i _ => (h.aux_sym_32 _ _).trans (pow_le_one₀ (Nat.zero_le _) (hf i)))
  calc ν (algebraMap ℤ R (P.coeff d) * ∏ i ∈ d.support, f i ^ d i)
      ≤ ν (algebraMap ℤ R (P.coeff d)) * ν (∏ i ∈ d.support, f i ^ d i) := h.mul_le _ _
    _ ≤ (P.coeff d).natAbs * 1 := Nat.mul_le_mul (hc _) hp
    _ = (P.coeff d).natAbs := mul_one _

theorem poly_aeval_le_of_alg_hom_lem (h : AuxNs1665 ν) (x : R) (hx : ν x ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (Φ : Polynomial ℤ) :
    ν (Polynomial.aeval x Φ) ≤ ∑ i ∈ Finset.range (Φ.natDegree + 1), (Φ.coeff i).natAbs := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (h.aux_lem_504 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def]
  calc ν (algebraMap ℤ R (Φ.coeff i) * x ^ i) ≤ ν (algebraMap ℤ R (Φ.coeff i)) * ν (x ^ i) :=
      h.mul_le _ _
    _ ≤ (Φ.coeff i).natAbs * 1 := Nat.mul_le_mul (hc _) ((h.aux_sym_32 _ _).trans (pow_le_one₀
        (Nat.zero_le _) hx))
    _ = (Φ.coeff i).natAbs := mul_one _

end AuxNs1665

namespace AuxNs5155
variable {δ : R → ℕ}

theorem aux_lem_504 (h : AuxNs5155 δ) {ι : Type*} (s : Finset ι) (f : ι → R) {c : ℕ} (hf : ∀ i ∈ s,
    δ (f i) ≤ c) :
    δ (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem aux_le_lem_9 (h : AuxNs5155 δ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h.mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem aux_sym_32 (h : AuxNs5155 δ) (x : R) (k : ℕ) : δ (x ^ k) ≤ k * δ x := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (h.mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem aeval_of_mvpoly_alg_hom_lem (h : AuxNs5155 δ) {τ : Type*} (f : τ → R) (hf : ∀ i, δ (f i) ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (P : MvPolynomial τ ℤ) :
    δ (MvPolynomial.aeval f P) ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine h.aux_lem_504 _ _ fun d hd => (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  refine (h.aux_le_lem_9 _ _).trans ((Finset.sum_le_sum fun i _ => (h.aux_sym_32 _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hd

theorem poly_aeval_le_of_alg_hom_lem (h : AuxNs5155 δ) (x : R) (hx : δ x ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (Φ : Polynomial ℤ) :
    δ (Polynomial.aeval x Φ) ≤ Φ.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine h.aux_lem_504 _ _ fun i hi => ?_
  rw [Algebra.smul_def]
  refine (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  exact (h.aux_sym_32 _ _).trans ((Nat.mul_le_mul_left _ hx).trans (by simp at hi; omega))

end AuxNs5155

theorem aux_lem_8317 : AuxNs1665 Int.natAbs :=
  ⟨rfl, by simp, Int.natAbs_add_le, fun x y => (Int.natAbs_mul x y).le, Int.natAbs_neg⟩

theorem mvpoly_lem_221 {σ : Type*} : AuxNs5155 (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ) :=
  ⟨MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_add,
    MvPolynomial.totalDegree_mul, MvPolynomial.totalDegree_neg⟩

section Lift
variable {σ : Type*} {ν δ : R → ℕ}

def aux_sym_1060 (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ := ∑ m ∈ p.support, ν (p.coeff m)

def mvpolyCoeffDef_5 (δ : R → ℕ) (p : MvPolynomial σ R) : ℕ := p.support.sup fun m => δ (p.coeff m)

def coeffSumDef_5 (ν : R → ℕ) (p : Polynomial R) : ℕ := ∑ i ∈ p.support, ν (p.coeff i)

def polyCoeffDef_45 (δ : R → ℕ) (p : Polynomial R) : ℕ := p.support.sup fun i => δ (p.coeff i)

theorem coeff_sum_eq_of_mvpoly_lem_41 (h0 : ν 0 = 0) {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : aux_sym_1060 ν p = ∑ m ∈ s, ν (p.coeff m) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, h0]

theorem coeff_sum_eq_of_poly_lem_28 (h0 : ν 0 = 0) {p : Polynomial R} {s : Finset ℕ} (hs : p.support ⊆ s)
    :
    coeffSumDef_5 ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [Polynomial.notMem_support_iff.1 hi, h0]

theorem coeff_le_of_mvpoly_lem_28 (h0 : ν 0 = 0) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : ν (p.coeff m) ≤ aux_sym_1060 ν p
    := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_le_of_poly_lem_21 (h0 : ν 0 = 0) (p : Polynomial R) (i : ℕ) : ν (p.coeff i) ≤ coeffSumDef_5 ν p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (f := fun i => ν (p.coeff i)) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem card_le_of_mvpoly_lem_12 (hpos : ∀ x : R, x ≠ 0 → 1 ≤ ν x) (p : MvPolynomial σ R) :
    p.support.card ≤ aux_sym_1060 ν p := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => hpos _ (MvPolynomial.mem_support_iff.1 hm)

theorem mvpoly_le_lem_159 (h0 : ν 0 = 0) (m : σ →₀ ℕ) (c : R) : aux_sym_1060 ν (MvPolynomial.monomial m
    c) ≤ ν c := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_41 h0 MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem poly_le_lem_108 (h0 : ν 0 = 0) (i : ℕ) (c : R) : coeffSumDef_5 ν (Polynomial.monomial i c)
    ≤ ν c := by
  classical
  rw [coeff_sum_eq_of_poly_lem_28 h0 (Polynomial.support_monomial_subset i c), Finset.sum_singleton,
    Polynomial.coeff_monomial]
  simp

theorem aux_le_lem_10031 (h : AuxNs1665 ν) (p q : MvPolynomial σ R) : aux_sym_1060 ν (p + q) ≤ aux_sym_1060 ν p +
    aux_sym_1060 ν q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_41 h.zero MvPolynomial.support_add,
    coeff_sum_eq_of_mvpoly_lem_41 (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_41 (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using h.add_le (p.coeff m) (q.coeff m)

theorem le_of_poly_lem_73 (h : AuxNs1665 ν) (p q : Polynomial R) : coeffSumDef_5 ν (p + q) ≤ coeffSumDef_5 ν p +
    coeffSumDef_5 ν q := by
  classical
  rw [coeff_sum_eq_of_poly_lem_28 h.zero Polynomial.support_add,
    coeff_sum_eq_of_poly_lem_28 (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    coeff_sum_eq_of_poly_lem_28 (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h.add_le (p.coeff i) (q.coeff i)

theorem AuxNs1665.aux_sym_192 (h : AuxNs1665 ν) : AuxNs1665 (aux_sym_1060 ν : MvPolynomial σ R → ℕ) where
  zero := by simp [aux_sym_1060]
  one_le := by
    have := mvpoly_le_lem_159 (σ := σ) h.zero 0 (1 : R)
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1] at this
    exact this.trans h.one_le
  add_le := aux_le_lem_10031 h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
      rw [Finset.sum_mul_sum]
      simp only [MvPolynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := σ →₀ ℕ) (aux_sym_1060 ν : MvPolynomial σ R → ℕ) (by
        simp [aux_sym_1060]) (aux_le_lem_10031 h)
    rw [e]
    calc aux_sym_1060 ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (mvpoly_le_lem_159 h.zero _ _).trans (h.mul_le _ _)))
      _ = aux_sym_1060 ν p * aux_sym_1060 ν q := by rw [aux_sym_1060, aux_sym_1060, Finset.sum_mul_sum]
  neg p := by simp [aux_sym_1060, h.neg]

theorem AuxNs1665.aux_decl_80 (h : AuxNs1665 ν) : AuxNs1665 (coeffSumDef_5 ν : Polynomial R → ℕ) where
  zero := by simp [coeffSumDef_5]
  one_le := by
    have := poly_le_lem_108 h.zero 0 (1 : R)
    rw [Polynomial.monomial_zero_left, Polynomial.C_1] at this
    exact this.trans h.one_le
  add_le := le_of_poly_lem_73 h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [Polynomial.as_sum_support p, Polynomial.as_sum_support q]
      rw [Finset.sum_mul_sum]
      simp only [Polynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := ℕ) (coeffSumDef_5 ν : Polynomial R → ℕ) (by simp
        [coeffSumDef_5])
      (le_of_poly_lem_73 h)
    rw [e]
    calc coeffSumDef_5 ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (poly_le_lem_108 h.zero _ _).trans (h.mul_le _ _)))
      _ = coeffSumDef_5 ν p * coeffSumDef_5 ν q := by rw [coeffSumDef_5, coeffSumDef_5, Finset.sum_mul_sum]
  neg p := by simp [coeffSumDef_5, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem coeff_iff_of_mvpoly_lem_4 (h0 : δ 0 = 0) {p : MvPolynomial σ R} {c : ℕ} : mvpolyCoeffDef_5 δ p ≤ c ↔ ∀ m,
    δ (p.coeff m) ≤ c := by
  refine ⟨fun hp m => ?_, fun hp => Finset.sup_le fun m _ => hp m⟩
  by_cases hm : m ∈ p.support
  · exact (Finset.le_sup (f := fun m => δ (p.coeff m)) hm).trans hp
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_iff_of_poly_lem_8 (h0 : δ 0 = 0) {p : Polynomial R} {c : ℕ} : polyCoeffDef_45 δ p ≤ c ↔ ∀ i,
    δ (p.coeff i) ≤ c := by
  refine ⟨fun hp i => ?_, fun hp => Finset.sup_le fun i _ => hp i⟩
  by_cases hi : i ∈ p.support
  · exact (Finset.le_sup (f := fun i => δ (p.coeff i)) hi).trans hp
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem AuxNs5155.aux_sym_192 (h : AuxNs5155 δ) : AuxNs5155 (mvpolyCoeffDef_5 δ : MvPolynomial σ R → ℕ) where
  zero := by simp [mvpolyCoeffDef_5]
  one := by
    classical
    refine Nat.le_zero.1 ((coeff_iff_of_mvpoly_lem_4 h.zero).2 fun m => ?_)
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coeff_iff_of_mvpoly_lem_4 h.zero).2 fun m => by
    have e : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [e]
    exact (h.add_le (p.coeff m) (q.coeff m)).trans (max_le_max ((coeff_iff_of_mvpoly_lem_4 h.zero).1 le_rfl m)
        ((coeff_iff_of_mvpoly_lem_4 h.zero).1 le_rfl m))
  mul_le p q := (coeff_iff_of_mvpoly_lem_4 h.zero).2 fun m => by
    classical
    rw [MvPolynomial.coeff_mul]
    exact h.aux_lem_504 _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coeff_iff_of_mvpoly_lem_4 h.zero).1 le_rfl _) ((coeff_iff_of_mvpoly_lem_4 h.zero).1 le_rfl _))
  neg p := by simp [mvpolyCoeffDef_5, h.neg]

theorem AuxNs5155.aux_decl_80 (h : AuxNs5155 δ) : AuxNs5155 (polyCoeffDef_45 δ : Polynomial R → ℕ) where
  zero := by simp [polyCoeffDef_45]
  one := by
    refine Nat.le_zero.1 ((coeff_iff_of_poly_lem_8 h.zero).2 fun i => ?_)
    rw [Polynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coeff_iff_of_poly_lem_8 h.zero).2 fun i => by
    rw [Polynomial.coeff_add]
    exact (h.add_le _ _).trans (max_le_max ((coeff_iff_of_poly_lem_8 h.zero).1 le_rfl i) ((coeff_iff_of_poly_lem_8
        h.zero).1 le_rfl i))
  mul_le p q := (coeff_iff_of_poly_lem_8 h.zero).2 fun i => by
    rw [Polynomial.coeff_mul]
    exact h.aux_lem_504 _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coeff_iff_of_poly_lem_8 h.zero).1 le_rfl _) ((coeff_iff_of_poly_lem_8 h.zero).1 le_rfl _))
  neg p := by simp [polyCoeffDef_45, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem mvpoly_le_lem_125 (h0 : δ 0 = 0) (m : σ →₀ ℕ) (c : R) : mvpolyCoeffDef_5 δ (MvPolynomial.monomial m c)
    ≤ δ c := by
  classical
  refine (coeff_iff_of_mvpoly_lem_4 h0).2 fun m' => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem poly_le_lem_34 (h0 : δ 0 = 0) (i : ℕ) (c : R) : polyCoeffDef_45 δ (Polynomial.monomial i c) ≤
    δ c := by
  classical
  refine (coeff_iff_of_poly_lem_8 h0).2 fun i' => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem aux_le_lem_3583 (h0 : ν 0 = 0) (c : R) : aux_sym_1060 ν (MvPolynomial.C c : MvPolynomial σ R) ≤ ν c
    := by
  rw [MvPolynomial.C_apply]; exact mvpoly_le_lem_159 h0 0 c

theorem mvpoly_le_lem_50 (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) (i : σ) : aux_sym_1060 ν (MvPolynomial.X i :
    MvPolynomial σ R) ≤ 1 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  exact (mvpoly_le_lem_159 h0 _ 1).trans h1

theorem poly_le_lem_83 (h0 : ν 0 = 0) (c : R) : coeffSumDef_5 ν (Polynomial.C c) ≤ ν c := by
  rw [← Polynomial.monomial_zero_left]; exact poly_le_lem_108 h0 0 c

theorem poly_le_lem_14 (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) : coeffSumDef_5 ν (Polynomial.X : Polynomial R) ≤ 1
    := by
  rw [← Polynomial.monomial_one_one_eq_X]; exact (poly_le_lem_108 h0 1 1).trans h1

theorem mvpoly_le_lem_233 (h0 : δ 0 = 0) (c : R) : mvpolyCoeffDef_5 δ (MvPolynomial.C c : MvPolynomial σ R) ≤ δ c :=
    by
  rw [MvPolynomial.C_apply]; exact mvpoly_le_lem_125 h0 0 c

theorem mvpoly_le_lem_31 (h0 : δ 0 = 0) (h1 : δ 1 = 0) (i : σ) : mvpolyCoeffDef_5 δ (MvPolynomial.X i : MvPolynomial
    σ R) ≤ 0 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial, ← h1]
  exact mvpoly_le_lem_125 h0 _ 1

theorem poly_le_lem_74 (h0 : δ 0 = 0) (c : R) : polyCoeffDef_45 δ (Polynomial.C c) ≤ δ c := by
  rw [← Polynomial.monomial_zero_left]; exact poly_le_lem_34 h0 0 c

theorem poly_le_lem_70 (h0 : δ 0 = 0) (h1 : δ 1 = 0) : polyCoeffDef_45 δ (Polynomial.X : Polynomial R) ≤ 0 :=
    by
  rw [← Polynomial.monomial_one_one_eq_X, ← h1]; exact poly_le_lem_34 h0 1 1

theorem AuxNs5155.aux_lem_490 (h : AuxNs5155 δ) (x y : R) : δ (x - y) ≤ max (δ x) (δ y) := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

end Lift

end aux_sym_5167.MvpolyPolyNs9
