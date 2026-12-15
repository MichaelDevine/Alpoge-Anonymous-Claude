import Proofs.PolynomialRings.ExplicitBoundsMvpolyPolySupp
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338.PolynomialRingsNs592
open MvPolynomial

section IsWittMvpolyPolyLePred10
variable {τ : Type} [Fintype τ]

def mvpolyPolyDerivDef_24 (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1148 (P Q : MvPolynomial τ ℤ) :
    mvpolyPolyDerivDef_24 x v (P + Q) = mvpolyPolyDerivDef_24 x v P + mvpolyPolyDerivDef_24 x v Q := by
  simp [mvpolyPolyDerivDef_24, add_mul, Finset.sum_add_distrib]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_518 (P Q : MvPolynomial τ ℤ) :
    mvpolyPolyDerivDef_24 x v (P - Q) = mvpolyPolyDerivDef_24 x v P - mvpolyPolyDerivDef_24 x v Q := by
  simp [mvpolyPolyDerivDef_24, sub_mul, Finset.sum_sub_distrib]

theorem polynomial_rings_eq_zero_lem_38 (z : ℤ) : mvpolyPolyDerivDef_24 x v (C z) = 0 := by simp [mvpolyPolyDerivDef_24]

theorem mvpoly_poly_deriv_eq_lem_208 [DecidableEq τ] (u : τ) : mvpolyPolyDerivDef_24 x v (X u) = v u := by
  simp [mvpolyPolyDerivDef_24, pderiv_X, Pi.single_apply]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1374 (P Q : MvPolynomial τ ℤ) :
    mvpolyPolyDerivDef_24 x v (P * Q) = aeval x P * mvpolyPolyDerivDef_24 x v Q + aeval x Q * mvpolyPolyDerivDef_24 x v P := by
  simp only [mvpolyPolyDerivDef_24, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem mvpoly_poly_eq_lem_962 (z : ℤ) (P : MvPolynomial τ ℤ) : mvpolyPolyDerivDef_24 x v (C z * P) =
    z * mvpolyPolyDerivDef_24 x v P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1374, polynomial_rings_eq_zero_lem_38]
  simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_16 (P : MvPolynomial τ ℤ) (n : ℕ) :
    mvpolyPolyDerivDef_24 x v (P ^ n) = n * aeval x P ^ (n - 1) * mvpolyPolyDerivDef_24 x v P := by
  simp only [mvpolyPolyDerivDef_24, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem sum_mem_of_mvpoly_poly_lem_70 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    mvpolyPolyDerivDef_24 x v (∑ i ∈ t, f i) = ∑ i ∈ t, mvpolyPolyDerivDef_24 x v (f i) := by
  simp only [mvpolyPolyDerivDef_24, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem deriv_eq_of_mvpoly_poly_lem_180 [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    mvpolyPolyDerivDef_24 x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [mvpolyPolyDerivDef_24]

omit [Fintype τ] in
theorem deriv_sum_eq_of_mvpoly_poly_lem_104 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

omit [Fintype τ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem deriv_sum_eq_of_mvpoly_poly_lem_128 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_24 x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * mvpolyPolyDerivDef_24 x v
        (φ l) := by
  simp only [mvpolyPolyDerivDef_24, deriv_sum_eq_of_mvpoly_poly_lem_104, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_232, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end IsWittMvpolyPolyLePred10

def IsMvpolyPolySuppLePred16 {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_304 {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (IsMvpolyPolySuppLePred16 q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [IsMvpolyPolySuppLePred16, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have mvpoly_poly_tot_deg_le_lem_206 : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [mvpoly_poly_tot_deg_le_lem_206, hc, map_mul, map_pow]
  ring

theorem deriv_sum_eq_of_mvpoly_poly_lem_28 {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (IsMvpolyPolySuppLePred16 q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (mvpolyPolyDerivDef_24 a t) (polynomial_rings_eq_of_mvpoly_poly_lem_304 q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, mvpolyPolyDerivDef_24 a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, mvpoly_poly_eq_lem_962, mvpoly_poly_deriv_eq_lem_208]
  have matrix_linear_eq_lem_13958 : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [deriv_sum_eq_of_mvpoly_poly_lem_128] at h
  simp only [e, matrix_linear_eq_lem_13958] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, mvpoly_poly_eq_lem_962, aeval_X_left_apply] at h
  simpa [mvpolyPolyDerivDef_24] using h

theorem mvpoly_poly_eq_lem_168 {σ : Type} (z : ℤ) : ExplicitBounds.mvpolyPolySuppDef_48 (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, ExplicitBounds.mvpoly_poly_supp_eq_zero_lem_6]

theorem mvpoly_poly_eq_lem_286 {σ : Type} (u : σ) : ExplicitBounds.mvpolyPolySuppDef_48 (X u : MvPolynomial σ ℤ) = 1 :=
  (ExplicitBounds.mvpoly_poly_supp_eq_zero_lem_6 (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem mvpoly_poly_tot_deg_le_lem_64 {σ : Type} (z : ℤ) (u : σ) : ExplicitBounds.mvpolyPolySuppDef_48 (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, ExplicitBounds.mvpoly_poly_supp_eq_zero_lem_6]

theorem mvpoly_poly_tot_deg_le_lem_136 {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem mvpoly_poly_card_le_lem_22 {σ : Type} (P Q : MvPolynomial σ ℤ) : ExplicitBounds.mvpolyPolySuppDef_48 (P - Q) ≤
    ExplicitBounds.mvpolyPolySuppDef_48 P + ExplicitBounds.mvpolyPolySuppDef_48 Q := by
  rw [sub_eq_add_neg]
  exact (ExplicitBounds.mvpoly_poly_supp_le_lem_46 _ _).trans (by rw [ExplicitBounds.mvpoly_poly_supp_le_lem_90])

theorem card_sum_le_of_mvpoly_poly_lem_4 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, ExplicitBounds.mvpolyPolySuppDef_48 (f i) ≤ B) : ExplicitBounds.mvpolyPolySuppDef_48 (∑ i ∈ t, f i) ≤ t.card * B :=
  (ExplicitBounds.sum_le_of_mvpoly_poly_lem_54 _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem tot_deg_sum_le_of_mvpoly_poly_lem_14 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1322 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ExplicitBounds.mvpolyPolySuppDef_48 (rename f P) = ExplicitBounds.mvpolyPolySuppDef_48 P := by
  classical
  unfold ExplicitBounds.mvpolyPolySuppDef_48
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338.PolynomialRingsNs592
