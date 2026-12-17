module
public import Proofs.Derivation.DerivationMvpolyPoly29

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Polynomial aux_sym_5167.V.aux_sym_7037

private structure AuxNs2860 (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  aux_sym_8390 : ∀ a, size (-a) = size a
  aux_sym_7953 : ∀ a b, size (a + b) ≤ size a + size b
  aux_sym_9371 : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1

variable {R : Type} [CommRing R]

private lemma AuxNs2860.aux_sym_8302 (N : AuxNs2860 R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.aux_sym_8390 b]; exact N.aux_sym_7953 _ _

private lemma AuxNs2860.aux_lem_18012 (N : AuxNs2860 R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.aux_sym_7953 _ _).trans (Nat.add_le_add_left ih _)

private lemma AuxNs2860.prod_of_finset_lem_2 (N : AuxNs2860 R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.aux_sym_9371 _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma AuxNs2860.aux_lem_33294 (N : AuxNs2860 R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.aux_sym_8390]

private def auxDef_662 : AuxNs2860 ℤ where
  size := Int.natAbs
  size_zero := rfl
  aux_sym_8390 := Int.natAbs_neg
  aux_sym_7953 := Int.natAbs_add_le
  aux_sym_9371 a b := (Int.natAbs_mul a b).le
  size_one := le_rfl

private def mvpolyCoeffSumDef_28 {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a

variable {σ : Type}

private lemma coeff_sum_eq_of_mvpoly_lem_22 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyCoeffSumDef_28 N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]

private lemma coeff_le_of_mvpoly_lem_13 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ mvpolyCoeffSumDef_28 N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma le_of_mvpoly_lem_118 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ mvpolyCoeffSumDef_28 N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := coeff_le_of_mvpoly_lem_13 N w P a

private lemma le_of_mvpoly_lem_51 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    mvpolyCoeffSumDef_28 N.size w (P + Q) ≤ mvpolyCoeffSumDef_28 N.size w P + mvpolyCoeffSumDef_28 N.size w Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_22 N w (MvPolynomial.support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_22 N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    coeff_sum_eq_of_mvpoly_lem_22 N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.aux_sym_7953 (P.coeff a) (Q.coeff a))

private lemma eq_of_mvpoly_lem_263 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    mvpolyCoeffSumDef_28 N.size w (-P) = mvpolyCoeffSumDef_28 N.size w P := by
  simp [mvpolyCoeffSumDef_28, N.aux_sym_8390]

private lemma mvpoly_le_lem_91 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    mvpolyCoeffSumDef_28 N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_22 N w MvPolynomial.support_monomial_subset]
  simp

private lemma sum_le_of_mvpoly_finset_lem_19 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    mvpolyCoeffSumDef_28 N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_28 N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_28]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_51 N w _ _).trans (Nat.add_le_add_left ih _)

private lemma le_of_mvpoly_lem_95 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    mvpolyCoeffSumDef_28 N.size w (P * Q) ≤ mvpolyCoeffSumDef_28 N.size w P * mvpolyCoeffSumDef_28 N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : mvpolyCoeffSumDef_28 N.size w P * mvpolyCoeffSumDef_28 N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [mvpolyCoeffSumDef_28, mvpolyCoeffSumDef_28, Finset.sum_mul_sum]
  rw [h, e]
  refine (sum_le_of_mvpoly_finset_lem_19 N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (sum_le_of_mvpoly_finset_lem_19 N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (mvpoly_le_lem_91 N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.aux_sym_9371 _ _) (hw _ _)
    _ = _ := by ring

private lemma mvpoly_le_lem_165 (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (r : R) : mvpolyCoeffSumDef_28 N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact mvpoly_le_lem_91 N w 0 r

private def AuxNs2860.lift (N : AuxNs2860 R) (w : (σ →₀ ℕ) → ℕ) (aux_sym_6643 : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    AuxNs2860 (MvPolynomial σ R) where
  size := mvpolyCoeffSumDef_28 N.size w
  size_zero := by simp [mvpolyCoeffSumDef_28]
  aux_sym_8390 := eq_of_mvpoly_lem_263 N w
  aux_sym_7953 := le_of_mvpoly_lem_51 N w
  aux_sym_9371 := le_of_mvpoly_lem_95 N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (mvpoly_le_lem_165 N w 1).trans (by simpa using Nat.mul_le_mul N.size_one aux_sym_6643)

private def sumDef_233 (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)

private lemma aux_le_lem_9008 (t : ℕ) : sumDef_233 t (0 : σ →₀ ℕ) ≤ 1 := by simp [sumDef_233]

private lemma aux_le_lem_5793 (t : ℕ) (a b : σ →₀ ℕ) :
    sumDef_233 t (a + b) ≤ sumDef_233 t a * sumDef_233 t b := by
  rw [sumDef_233, sumDef_233, sumDef_233,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

private def auxDef_12808 {γ : Type} (t : ℕ) : AuxNs2860 (MvPolynomial γ ℤ) :=
  auxDef_662.lift (sumDef_233 t) (aux_le_lem_9008 t) (aux_le_lem_5793 t)

private lemma aux_le_lem_3316 (r : ℤ) (hr : r ≠ 0) : 1 ≤ auxDef_662.size r := Int.natAbs_pos.mpr hr

private lemma le_of_mvpoly_lem_161 {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (auxDef_12808 t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ sumDef_233 t a := Nat.one_le_pow _ _ ht
  exact (le_of_mvpoly_lem_118 auxDef_662 (sumDef_233 t) aux_le_lem_3316
    (by simpa using ha : a ∈ r.support)).trans' h1

private lemma le_of_mvpoly_lem_53 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : aux_sym_388 b
    r) :
    (auxDef_12808 t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2

private lemma mvpoly_le_lem_117 {γ : Type} (t m : ℕ) : (auxDef_12808 t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (mvpoly_le_lem_165 auxDef_662 (sumDef_233 t) _).trans (by simp [auxDef_662, sumDef_233])

private lemma coeff_le_of_mvpoly_poly_lem_2 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : AuxNs4315 b g) (m k : ℕ) : (auxDef_12808 t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((auxDef_12808 t).aux_sym_9371 _ _).trans ?_
    have h1 : (auxDef_12808 t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (mvpoly_le_lem_117 t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (le_of_mvpoly_lem_53 t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (auxDef_12808 t).size_zero]
    exact Nat.zero_le _


private lemma AuxNs2860.aux_lem_473 (N : AuxNs2860 R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.aux_sym_9371 _ _).trans (Nat.mul_le_mul_right _ ih)

private def auxDef_12767 (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k

private lemma coeff_sum_eq_of_poly_lem_12 (N : AuxNs2860 R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : auxDef_12767 N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]

private lemma coeff_le_of_poly_lem_48 (N : AuxNs2860 R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ auxDef_12767 N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma le_of_poly_lem_125 (N : AuxNs2860 R) (s : ℕ) (p q : R[X]) :
    auxDef_12767 N.size s (p + q) ≤ auxDef_12767 N.size s p + auxDef_12767 N.size s q := by
  classical
  rw [coeff_sum_eq_of_poly_lem_12 N s (Polynomial.support_add (p := p) (q := q)),
    coeff_sum_eq_of_poly_lem_12 N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_poly_lem_12 N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.aux_sym_7953 (p.coeff k) (q.coeff k))

private lemma eq_of_poly_lem_201 (N : AuxNs2860 R) (s : ℕ) (p : R[X]) :
    auxDef_12767 N.size s (-p) = auxDef_12767 N.size s p := by
  simp [auxDef_12767, N.aux_sym_8390]

private lemma aux_le_lem_940 (N : AuxNs2860 R) (s k : ℕ) (r : R) :
    auxDef_12767 N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [coeff_sum_eq_of_poly_lem_12 N s (Polynomial.support_monomial_subset k r)]
  simp

private lemma sum_le_of_poly_finset_lem_7 (N : AuxNs2860 R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    auxDef_12767 N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, auxDef_12767 N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [auxDef_12767]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_poly_lem_125 N s _ _).trans (Nat.add_le_add_left ih _)

private lemma le_of_poly_lem_61 (N : AuxNs2860 R) (s : ℕ) (p q : R[X]) :
    auxDef_12767 N.size s (p * q) ≤ auxDef_12767 N.size s p * auxDef_12767 N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : auxDef_12767 N.size s p * auxDef_12767 N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [auxDef_12767, auxDef_12767, Finset.sum_mul_sum]
  rw [h, e]
  refine (sum_le_of_poly_finset_lem_7 N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (sum_le_of_poly_finset_lem_7 N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (aux_le_lem_940 N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.aux_sym_9371 _ _) (pow_add s i j).le
    _ = _ := by ring

private def AuxNs2860.auxDef_14087 (N : AuxNs2860 R) (s : ℕ) : AuxNs2860 R[X] where
  size := auxDef_12767 N.size s
  size_zero := by simp [auxDef_12767]
  aux_sym_8390 := eq_of_poly_lem_201 N s
  aux_sym_7953 := le_of_poly_lem_125 N s
  aux_sym_9371 := le_of_poly_lem_61 N s
  size_one := by
    rw [← monomial_zero_one]
    exact (aux_le_lem_940 N s 0 1).trans (by simpa using N.size_one)

private lemma aux_le_lem_3672 (N : AuxNs2860 R) (s : ℕ) (r : R) :
    (N.auxDef_14087 s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (aux_le_lem_940 N s 0 r).trans (by simp)

private lemma poly_le_lem_38 (N : AuxNs2860 R) (s : ℕ) : (N.auxDef_14087 s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (aux_le_lem_940 N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)

private lemma poly_le_of_coeff_lem_9 {A : Type} [CommRing A] (S : AuxNs2860 A) (f g : A[X]) (m n aux_sym_5171 aux_sym_3305 : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ aux_sym_5171) (hg : ∀ k, S.size (g.coeff k) ≤ aux_sym_3305) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (aux_sym_3305 ^ m * aux_sym_5171 ^ n) := by
  have h_step_12338 : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ aux_sym_3305 ^ m * aux_sym_5171 ^ n := by
    intro p
    rw [S.aux_lem_33294]
    refine (S.prod_of_finset_lem_2 _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, aux_sym_3305 := Finset.prod_le_prod fun i _ => ?_
        _ = aux_sym_3305 ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, aux_sym_5171 := Finset.prod_le_prod fun i _ => ?_
        _ = aux_sym_5171 ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.aux_lem_18012 _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), aux_sym_3305 ^ m * aux_sym_5171 ^ n := Finset.sum_le_sum fun p _ => h_step_12338 p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

private lemma poly_sum_le_lem_10 {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _

private lemma prod_of_sum_lem_2 {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : polyProdDef_11 b (polyProdDef_8 a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, auxDef_4239 a x m i ^ e m)) := by
  have aux_sym_8921 : (polyProdDef_8 a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (polyProdDef_8 a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (poly_sum_le_lem_10 _ e aux_sym_8921).trans hb
  unfold polyProdDef_11
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (polyProdDef_8 a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have aux_sym_5060 : (polyProdDef_8 a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [polyProdDef_8, Polynomial.map_prod]
  have h_step_16576 : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have aux_sym_8200 := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [h_step_16576] at aux_sym_8200
  rw [aux_sym_5060, resultant_C_mul_left, aux_sym_8200, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, auxDef_4239, Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma eq_of_poly_ring_hom_lem_50 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    polyProdDef_11 b (g.map φ) e = (polyProdDef_11 b g e).map φ := by
  rw [show (polyProdDef_11 b g e).map φ = mapRingHom φ (polyProdDef_11 b g e) from rfl]
  unfold polyProdDef_11
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]

private lemma coeff_prod_le_of_mvpoly_lem {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : AuxNs4315 b g) (k : ℕ) :
    (auxDef_12808 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (auxDef_12808 (γ := γ) t).auxDef_14087 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change auxDef_12767 (auxDef_12808 t).size 1 (hasseDeriv m g) ≤ _
    rw [coeff_sum_eq_of_poly_lem_12 (auxDef_12808 t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact coeff_le_of_mvpoly_poly_lem_2 t b ht g hg m k
      _ = _ := by simp
  calc _ = (auxDef_12808 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := coeff_le_of_poly_lem_48 (auxDef_12808 t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.prod_of_finset_lem_2 _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.aux_lem_473 _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he

private lemma le_of_mvpoly_poly_lem_6 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : AuxNs4315 b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((auxDef_12808 t).auxDef_14087 s).size (polyProdDef_11 b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (auxDef_12808 (γ := γ) t).auxDef_14087 s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold polyProdDef_11
  refine poly_le_of_coeff_lem_9 S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (aux_le_lem_3672 (auxDef_12808 t) s _).trans (le_of_mvpoly_lem_53 t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.aux_sym_9371 _ _).trans (Nat.mul_le_mul (poly_le_lem_38 (auxDef_12808 t) s)
        ((aux_le_lem_3672 (auxDef_12808 t) s _).trans (coeff_prod_le_of_mvpoly_lem t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.aux_sym_8302 _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm

private lemma aux_le_lem_7735 (n b : ℕ) (hn : n ≤ b) :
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
      have aux_sym_7858 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have aux_sym_755 : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have aux_sym_6595 : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4

private lemma aux_lem_23262 (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring

private lemma poly_le_of_mvpoly_sum_lem {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : AuxNs4315 b g) :
    (polyProdDef_11 b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := le_of_mvpoly_poly_lem_6 g e he hg 1 (K + 1) le_rfl (by omega)
  rw [aux_lem_23262, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra aux_sym_8036
  have hw : (K + 1) ^ k ≤ ((auxDef_12808 1).auxDef_14087 (K + 1)).size (polyProdDef_11 b g e) :=
    calc (K + 1) ^ k ≤ (auxDef_12808 1).size ((polyProdDef_11 b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (le_of_mvpoly_lem_161 1 le_rfl _ aux_sym_8036)
      _ ≤ _ := coeff_le_of_poly_lem_48 (auxDef_12808 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega

private lemma coeff_of_mvpoly_poly_lem_5 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : AuxNs4315 b g) (k : ℕ) :
    aux_sym_388 (9 * b ^ 3) ((polyProdDef_11 b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (auxDef_12808 t).size ((polyProdDef_11 b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := le_of_mvpoly_poly_lem_6 g e he hg t 1 ht le_rfl
    rw [aux_lem_23262, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := coeff_le_of_poly_lem_48 (auxDef_12808 t) 1 (polyProdDef_11 b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := le_of_mvpoly_lem_118 auxDef_662 (sumDef_233 (K + 1)) aux_le_lem_3316 hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have aux_sym_10106 : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have aux_sym_7858 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have aux_sym_755 : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact aux_sym_10106.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((polyProdDef_11 b g e).coeff k).support,
        (((polyProdDef_11 b g e).coeff k).coeff a).natAbs =
          (auxDef_12808 1).size ((polyProdDef_11 b g e).coeff k) := by
      simp [auxDef_12808, AuxNs2860.lift, mvpolyCoeffSumDef_28, auxDef_662, sumDef_233]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := aux_le_lem_7735 n b hn

theorem aux_sym_5459 : mvpolyPolyRingHomDef_3 :=
  ⟨fun _ _ _ b a x e _ hb => prod_of_sum_lem_2 b a x e hb,
    fun _ _ _ _ φ _ b g e => eq_of_poly_ring_hom_lem_50 φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨poly_le_of_mvpoly_sum_lem g e he hg, coeff_of_mvpoly_poly_lem_5 g e hn he hg⟩⟩

end aux_sym_5167.V.AuxNs1303
