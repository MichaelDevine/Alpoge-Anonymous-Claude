module
public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Polynomial Arithmetic2.V.EffectiveForm

private structure CombinatoricsGraphNs428 (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  polynomial_rings_eq_lem_5638 : ∀ a, size (-a) = size a
  convex_measure_prop_of_log_lem_56 : ∀ a b, size (a + b) ≤ size a + size b
  polynomial_rings_eq_lem_6312 : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1

variable {R : Type} [CommRing R]

private lemma CombinatoricsGraphNs428.combinatorics_graph_le_lem_2338 (N : CombinatoricsGraphNs428 R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.polynomial_rings_eq_lem_5638 b]; exact N.convex_measure_prop_of_log_lem_56 _ _

private lemma CombinatoricsGraphNs428.sum_le_lem_816 (N : CombinatoricsGraphNs428 R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.convex_measure_prop_of_log_lem_56 _ _).trans (Nat.add_le_add_left ih _)

private lemma CombinatoricsGraphNs428.prod_le_lem_22 (N : CombinatoricsGraphNs428 R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.polynomial_rings_eq_lem_6312 _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma CombinatoricsGraphNs428.combinatorics_graph_eq_lem_6354 (N : CombinatoricsGraphNs428 R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.polynomial_rings_eq_lem_5638]

private def combinatoricsGraphDef_60 : CombinatoricsGraphNs428 ℤ where
  size := Int.natAbs
  size_zero := rfl
  polynomial_rings_eq_lem_5638 := Int.natAbs_neg
  convex_measure_prop_of_log_lem_56 := Int.natAbs_add_le
  polynomial_rings_eq_lem_6312 a b := (Int.natAbs_mul a b).le
  size_one := le_rfl

private def mvpolyPolySuppDef_74 {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a

variable {σ : Type}

private lemma coeff_sum_mem_of_mvpoly_poly_lem_18 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyPolySuppDef_74 N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]

private lemma coeff_le_of_mvpoly_poly_lem_16 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ mvpolyPolySuppDef_74 N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_46 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ mvpolyPolySuppDef_74 N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := coeff_le_of_mvpoly_poly_lem_16 N w P a

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_14 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    mvpolyPolySuppDef_74 N.size w (P + Q) ≤ mvpolyPolySuppDef_74 N.size w P + mvpolyPolySuppDef_74 N.size w Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_18 N w (MvPolynomial.support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_18 N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    coeff_sum_mem_of_mvpoly_poly_lem_18 N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.convex_measure_prop_of_log_lem_56 (P.coeff a) (Q.coeff a))

private lemma combinatorics_graph_eq_of_mvpoly_poly_lem_80 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    mvpolyPolySuppDef_74 N.size w (-P) = mvpolyPolySuppDef_74 N.size w P := by
  simp [mvpolyPolySuppDef_74, N.polynomial_rings_eq_lem_5638]

private lemma mvpoly_poly_le_lem_78 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    mvpolyPolySuppDef_74 N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_18 N w MvPolynomial.support_monomial_subset]
  simp

private lemma sum_le_of_mvpoly_poly_lem_64 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    mvpolyPolySuppDef_74 N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_74 N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_74]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_14 N w _ _).trans (Nat.add_le_add_left ih _)

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_36 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    mvpolyPolySuppDef_74 N.size w (P * Q) ≤ mvpolyPolySuppDef_74 N.size w P * mvpolyPolySuppDef_74 N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : mvpolyPolySuppDef_74 N.size w P * mvpolyPolySuppDef_74 N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [mvpolyPolySuppDef_74, mvpolyPolySuppDef_74, Finset.sum_mul_sum]
  rw [h, e]
  refine (sum_le_of_mvpoly_poly_lem_64 N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (sum_le_of_mvpoly_poly_lem_64 N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (mvpoly_poly_le_lem_78 N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.polynomial_rings_eq_lem_6312 _ _) (hw _ _)
    _ = _ := by ring

private lemma mvpoly_poly_le_lem_156 (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (r : R) : mvpolyPolySuppDef_74 N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact mvpoly_poly_le_lem_78 N w 0 r

private def CombinatoricsGraphNs428.lift (N : CombinatoricsGraphNs428 R) (w : (σ →₀ ℕ) → ℕ) (polynomial_rings_lt_lem_158 : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    CombinatoricsGraphNs428 (MvPolynomial σ R) where
  size := mvpolyPolySuppDef_74 N.size w
  size_zero := by simp [mvpolyPolySuppDef_74]
  polynomial_rings_eq_lem_5638 := combinatorics_graph_eq_of_mvpoly_poly_lem_80 N w
  convex_measure_prop_of_log_lem_56 := combinatorics_graph_le_of_mvpoly_poly_lem_14 N w
  polynomial_rings_eq_lem_6312 := combinatorics_graph_le_of_mvpoly_poly_lem_36 N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (mvpoly_poly_le_lem_156 N w 1).trans (by simpa using Nat.mul_le_mul N.size_one polynomial_rings_lt_lem_158)

private def IsCombinatoricsGraphLePred82 (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)

private lemma combinatorics_graph_le_lem_2604 (t : ℕ) : IsCombinatoricsGraphLePred82 t (0 : σ →₀ ℕ) ≤ 1 := by simp [IsCombinatoricsGraphLePred82]

private lemma combinatorics_graph_le_lem_1728 (t : ℕ) (a b : σ →₀ ℕ) :
    IsCombinatoricsGraphLePred82 t (a + b) ≤ IsCombinatoricsGraphLePred82 t a * IsCombinatoricsGraphLePred82 t b := by
  rw [IsCombinatoricsGraphLePred82, IsCombinatoricsGraphLePred82, IsCombinatoricsGraphLePred82,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

private def abelianHeightsDef_772 {γ : Type} (t : ℕ) : CombinatoricsGraphNs428 (MvPolynomial γ ℤ) :=
  combinatoricsGraphDef_60.lift (IsCombinatoricsGraphLePred82 t) (combinatorics_graph_le_lem_2604 t) (combinatorics_graph_le_lem_1728 t)

private lemma mvpoly_poly_ne_zero_lem_96 (r : ℤ) (hr : r ≠ 0) : 1 ≤ combinatoricsGraphDef_60.size r := Int.natAbs_pos.mpr hr

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_56 {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (abelianHeightsDef_772 t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ IsCombinatoricsGraphLePred82 t a := Nat.one_le_pow _ _ ht
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_46 combinatoricsGraphDef_60 (IsCombinatoricsGraphLePred82 t) mvpoly_poly_ne_zero_lem_96
    (by simpa using ha : a ∈ r.support)).trans' h1

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_16 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : Bounded2 b
    r) :
    (abelianHeightsDef_772 t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2

private lemma mvpoly_poly_le_lem_106 {γ : Type} (t m : ℕ) : (abelianHeightsDef_772 t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (mvpoly_poly_le_lem_156 combinatoricsGraphDef_60 (IsCombinatoricsGraphLePred82 t) _).trans (by simp [combinatoricsGraphDef_60, IsCombinatoricsGraphLePred82])

private lemma coeff_le_of_mvpoly_poly_lem_18 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : PolynomialRingsNs1488 b g) (m k : ℕ) : (abelianHeightsDef_772 t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((abelianHeightsDef_772 t).polynomial_rings_eq_lem_6312 _ _).trans ?_
    have h1 : (abelianHeightsDef_772 t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (mvpoly_poly_le_lem_106 t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (combinatorics_graph_le_of_mvpoly_poly_lem_16 t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (abelianHeightsDef_772 t).size_zero]
    exact Nat.zero_le _


private lemma CombinatoricsGraphNs428.combinatorics_graph_le_lem_28 (N : CombinatoricsGraphNs428 R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.polynomial_rings_eq_lem_6312 _ _).trans (Nat.mul_le_mul_right _ ih)

private def suppCoeffSumDef_10 (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k

private lemma coeff_sum_mem_of_supp_lem_4 (N : CombinatoricsGraphNs428 R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : suppCoeffSumDef_10 N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]

private lemma coeff_le_lem_184 (N : CombinatoricsGraphNs428 R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ suppCoeffSumDef_10 N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma combinatorics_graph_le_lem_2972 (N : CombinatoricsGraphNs428 R) (s : ℕ) (p q : R[X]) :
    suppCoeffSumDef_10 N.size s (p + q) ≤ suppCoeffSumDef_10 N.size s p + suppCoeffSumDef_10 N.size s q := by
  classical
  rw [coeff_sum_mem_of_supp_lem_4 N s (Polynomial.support_add (p := p) (q := q)),
    coeff_sum_mem_of_supp_lem_4 N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_sum_mem_of_supp_lem_4 N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.convex_measure_prop_of_log_lem_56 (p.coeff k) (q.coeff k))

private lemma combinatorics_graph_eq_lem_4252 (N : CombinatoricsGraphNs428 R) (s : ℕ) (p : R[X]) :
    suppCoeffSumDef_10 N.size s (-p) = suppCoeffSumDef_10 N.size s p := by
  simp [suppCoeffSumDef_10, N.polynomial_rings_eq_lem_5638]

private lemma combinatorics_graph_le_lem_286 (N : CombinatoricsGraphNs428 R) (s k : ℕ) (r : R) :
    suppCoeffSumDef_10 N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [coeff_sum_mem_of_supp_lem_4 N s (Polynomial.support_monomial_subset k r)]
  simp

private lemma sum_le_lem_968 (N : CombinatoricsGraphNs428 R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    suppCoeffSumDef_10 N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, suppCoeffSumDef_10 N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [suppCoeffSumDef_10]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_lem_2972 N s _ _).trans (Nat.add_le_add_left ih _)

private lemma combinatorics_graph_le_lem_1470 (N : CombinatoricsGraphNs428 R) (s : ℕ) (p q : R[X]) :
    suppCoeffSumDef_10 N.size s (p * q) ≤ suppCoeffSumDef_10 N.size s p * suppCoeffSumDef_10 N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : suppCoeffSumDef_10 N.size s p * suppCoeffSumDef_10 N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [suppCoeffSumDef_10, suppCoeffSumDef_10, Finset.sum_mul_sum]
  rw [h, e]
  refine (sum_le_lem_968 N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (sum_le_lem_968 N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (combinatorics_graph_le_lem_286 N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.polynomial_rings_eq_lem_6312 _ _) (pow_add s i j).le
    _ = _ := by ring

private def CombinatoricsGraphNs428.combinatoricsGraphDef_676 (N : CombinatoricsGraphNs428 R) (s : ℕ) : CombinatoricsGraphNs428 R[X] where
  size := suppCoeffSumDef_10 N.size s
  size_zero := by simp [suppCoeffSumDef_10]
  polynomial_rings_eq_lem_5638 := combinatorics_graph_eq_lem_4252 N s
  convex_measure_prop_of_log_lem_56 := combinatorics_graph_le_lem_2972 N s
  polynomial_rings_eq_lem_6312 := combinatorics_graph_le_lem_1470 N s
  size_one := by
    rw [← monomial_zero_one]
    exact (combinatorics_graph_le_lem_286 N s 0 1).trans (by simpa using N.size_one)

private lemma combinatorics_graph_le_lem_1050 (N : CombinatoricsGraphNs428 R) (s : ℕ) (r : R) :
    (N.combinatoricsGraphDef_676 s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (combinatorics_graph_le_lem_286 N s 0 r).trans (by simp)

private lemma coeff_le_lem_44 (N : CombinatoricsGraphNs428 R) (s : ℕ) : (N.combinatoricsGraphDef_676 s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (combinatorics_graph_le_lem_286 N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)

private lemma combinatorics_graph_le_of_coeff_lem_10 {A : Type} [CommRing A] (S : CombinatoricsGraphNs428 A) (f g : A[X]) (m n ArtinGaloisNs1484 CoreArithmeticNs1276 : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ ArtinGaloisNs1484) (hg : ∀ k, S.size (g.coeff k) ≤ CoreArithmeticNs1276) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (CoreArithmeticNs1276 ^ m * ArtinGaloisNs1484 ^ n) := by
  have h_abs_hyp_36 : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ CoreArithmeticNs1276 ^ m * ArtinGaloisNs1484 ^ n := by
    intro p
    rw [S.combinatorics_graph_eq_lem_6354]
    refine (S.prod_le_lem_22 _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, CoreArithmeticNs1276 := Finset.prod_le_prod fun i _ => ?_
        _ = CoreArithmeticNs1276 ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, ArtinGaloisNs1484 := Finset.prod_le_prod fun i _ => ?_
        _ = ArtinGaloisNs1484 ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.sum_le_lem_816 _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), CoreArithmeticNs1276 ^ m * ArtinGaloisNs1484 ^ n := Finset.sum_le_sum fun p _ => h_abs_hyp_36 p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

private lemma nat_deg_sum_prod_le_lem_8 {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _

private lemma prod_eq_of_sum_lem_54 {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : polyProdPolyDef b (polyProdDef_12 a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, polyDef_40 a x m i ^ e m)) := by
  have IsPolyCoeffNatDegLePred6 : (polyProdDef_12 a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (polyProdDef_12 a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (nat_deg_sum_prod_le_lem_8 _ e IsPolyCoeffNatDegLePred6).trans hb
  unfold polyProdPolyDef
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (polyProdDef_12 a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have mvpoly_poly_coeff_eq_lem_106 : (polyProdDef_12 a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [polyProdDef_12, Polynomial.map_prod]
  have h_step_hyp_18768 : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have mvpoly_poly_tot_deg_le_lem_206 := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [h_step_hyp_18768] at mvpoly_poly_tot_deg_le_lem_206
  rw [mvpoly_poly_coeff_eq_lem_106, resultant_C_mul_left, mvpoly_poly_tot_deg_le_lem_206, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, polyDef_40, Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma combinatorics_graph_eq_of_poly_lem_4 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    polyProdPolyDef b (g.map φ) e = (polyProdPolyDef b g e).map φ := by
  rw [show (polyProdPolyDef b g e).map φ = mapRingHom φ (polyProdPolyDef b g e) from rfl]
  unfold polyProdPolyDef
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]

private lemma coeff_prod_le_of_mvpoly_poly_lem {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : PolynomialRingsNs1488 b g) (k : ℕ) :
    (abelianHeightsDef_772 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (abelianHeightsDef_772 (γ := γ) t).combinatoricsGraphDef_676 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change suppCoeffSumDef_10 (abelianHeightsDef_772 t).size 1 (hasseDeriv m g) ≤ _
    rw [coeff_sum_mem_of_supp_lem_4 (abelianHeightsDef_772 t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact coeff_le_of_mvpoly_poly_lem_18 t b ht g hg m k
      _ = _ := by simp
  calc _ = (abelianHeightsDef_772 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := coeff_le_lem_184 (abelianHeightsDef_772 t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.prod_le_lem_22 _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.combinatorics_graph_le_lem_28 _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_18 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : PolynomialRingsNs1488 b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((abelianHeightsDef_772 t).combinatoricsGraphDef_676 s).size (polyProdPolyDef b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (abelianHeightsDef_772 (γ := γ) t).combinatoricsGraphDef_676 s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold polyProdPolyDef
  refine combinatorics_graph_le_of_coeff_lem_10 S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (combinatorics_graph_le_lem_1050 (abelianHeightsDef_772 t) s _).trans (combinatorics_graph_le_of_mvpoly_poly_lem_16 t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.polynomial_rings_eq_lem_6312 _ _).trans (Nat.mul_le_mul (coeff_le_lem_44 (abelianHeightsDef_772 t) s)
        ((combinatorics_graph_le_lem_1050 (abelianHeightsDef_772 t) s _).trans (coeff_prod_le_of_mvpoly_poly_lem t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.combinatorics_graph_le_lem_2338 _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm

private lemma matrix_linear_le_lem_1804 (n b : ℕ) (hn : n ≤ b) :
    (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) ≤ 2 ^ (9 * b ^ 3) := by
  have h1 : (n + b).factorial ≤ 2 ^ ((n + b) * (n + b)) :=
    calc (n + b).factorial ≤ (n + b) ^ (n + b) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + b)) ^ (n + b) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (pow_mul _ _ _).symm
  have h2 : (b + 1) * 4 ^ b ≤ 2 ^ (3 * b) :=
    calc (b + 1) * 4 ^ b ≤ 2 ^ b * 4 ^ b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (3 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b ≤ 2 ^ ((3 * b * b + 1) * n + b * b) :=
    calc _ ≤ (2 * (2 ^ (3 * b)) ^ b) ^ n * (2 ^ b) ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) _)
      _ = _ := by ring
  have h4 : (n + b) * (n + b) + ((3 * b * b + 1) * n + b * b) ≤ 9 * b ^ 3 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; have : n = 0 := by omega
      subst this; simp
    · have e1 : n * n ≤ b * b := Nat.mul_le_mul hn hn
      have e2 : n * b ≤ b * b := Nat.mul_le_mul_right _ hn
      have matrix_linear_eq_lem_9940 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have matrix_linear_eq_lem_662 : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have matrix_linear_eq_lem_8308 : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4

private lemma combinatorics_graph_eq_lem_4364 (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring

private lemma nat_deg_le_of_mvpoly_poly_lem_32 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : PolynomialRingsNs1488 b g) :
    (polyProdPolyDef b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := combinatorics_graph_le_of_mvpoly_poly_lem_18 g e he hg 1 (K + 1) le_rfl (by omega)
  rw [combinatorics_graph_eq_lem_4364, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra coeff_ne_zero_of_val_lem
  have hw : (K + 1) ^ k ≤ ((abelianHeightsDef_772 1).combinatoricsGraphDef_676 (K + 1)).size (polyProdPolyDef b g e) :=
    calc (K + 1) ^ k ≤ (abelianHeightsDef_772 1).size ((polyProdPolyDef b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (combinatorics_graph_le_of_mvpoly_poly_lem_56 1 le_rfl _ coeff_ne_zero_of_val_lem)
      _ ≤ _ := coeff_le_lem_184 (abelianHeightsDef_772 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega

private lemma coeff_prop_of_mvpoly_poly_lem_70 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : PolynomialRingsNs1488 b g) (k : ℕ) :
    Bounded2 (9 * b ^ 3) ((polyProdPolyDef b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (abelianHeightsDef_772 t).size ((polyProdPolyDef b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := combinatorics_graph_le_of_mvpoly_poly_lem_18 g e he hg t 1 ht le_rfl
    rw [combinatorics_graph_eq_lem_4364, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := coeff_le_lem_184 (abelianHeightsDef_772 t) 1 (polyProdPolyDef b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := combinatorics_graph_le_of_mvpoly_poly_lem_46 combinatoricsGraphDef_60 (IsCombinatoricsGraphLePred82 (K + 1)) mvpoly_poly_ne_zero_lem_96 hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have core_arithmetic_eq_lem_23628 : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have matrix_linear_eq_lem_9940 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have matrix_linear_eq_lem_662 : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact core_arithmetic_eq_lem_23628.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((polyProdPolyDef b g e).coeff k).support,
        (((polyProdPolyDef b g e).coeff k).coeff a).natAbs =
          (abelianHeightsDef_772 1).size ((polyProdPolyDef b g e).coeff k) := by
      simp [abelianHeightsDef_772, CombinatoricsGraphNs428.lift, mvpolyPolySuppDef_74, combinatoricsGraphDef_60, IsCombinatoricsGraphLePred82]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := matrix_linear_le_lem_1804 n b hn

theorem combinatorics_graph_eq_lem_2964 : MvpolyPolySumStruct :=
  ⟨fun _ _ _ b a x e _ hb => prod_eq_of_sum_lem_54 b a x e hb,
    fun _ _ _ _ φ _ b g e => combinatorics_graph_eq_of_poly_lem_4 φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨nat_deg_le_of_mvpoly_poly_lem_32 g e he hg, coeff_prop_of_mvpoly_poly_lem_70 g e hn he hg⟩⟩

end Arithmetic2.V.SharpForm
