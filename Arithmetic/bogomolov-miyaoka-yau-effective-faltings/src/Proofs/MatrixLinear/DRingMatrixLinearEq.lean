import Proofs.PolynomialRings.DRingCoreArithmeticDeriv

noncomputable section
namespace Arithmetic2.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma matrix_linear_eq_lem_4354 (P Q : R[X][X]) (e : ℕ × ℕ) : polynomialRingsDef_182 (P + Q) e = polynomialRingsDef_182 P e + polynomialRingsDef_182 Q e := by
  simp [polynomialRingsDef_182]

lemma matrix_linear_eq_zero_lem_834 (P : R[X][X]) (e : ℕ × ℕ) : polynomialRingsDef_182 (-P) e = -polynomialRingsDef_182 P e := by
  simp [polynomialRingsDef_182]

lemma sum_eq_zero_lem_220 (e : ℕ × ℕ) : polynomialRingsDef_182 (0 : R[X][X]) e = 0 := by
  simp [polynomialRingsDef_182]

lemma sum_mem_lem_796 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (∑ i ∈ s, f i) e = ∑ i ∈ s, polynomialRingsDef_182 (f i) e := by
  simp [polynomialRingsDef_182]

lemma coeff_eq_lem_410 (c : R) (P : R[X][X]) (e : ℕ × ℕ) : polynomialRingsDef_182 (C (C c) * P) e = c * polynomialRingsDef_182 P e := by
  simp [polynomialRingsDef_182, coeff_C_mul]

lemma matrix_linear_eq_lem_10542 (e f : ℕ × ℕ) : polynomialRingsDef_182 (polynomialRingsDef_1028 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [polynomialRingsDef_182, polynomialRingsDef_1028, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma inj_le_lem_52 (A T : ℕ) : Function.Injective (polynomialRingsDef_730 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [polynomialRingsDef_730, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma mvpoly_poly_supp_le_lem_14 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (polynomialRingsDef_730 A T k).1 ≤ A ∧ (polynomialRingsDef_730 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma matrix_linear_exists_lem_108 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, polynomialRingsDef_730 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [polynomialRingsDef_730]⟩

def sumDef_34 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * polynomialRingsDef_1028 (polynomialRingsDef_730 A T k)

lemma sum_eq_lem_764 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (sumDef_34 A T v) e = ∑ k, if polynomialRingsDef_730 A T k = e then v k else 0 := by
  simp only [sumDef_34, sum_mem_lem_796, coeff_eq_lem_410, matrix_linear_eq_lem_10542, mul_ite, mul_one, mul_zero]

lemma matrix_linear_eq_lem_11076 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    polynomialRingsDef_182 (sumDef_34 A T v) (polynomialRingsDef_730 A T k) = v k := by
  rw [sum_eq_lem_764, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(inj_le_lem_52 A T).ne hl]
  · simp

lemma matrix_linear_eq_zero_lem_20 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : polynomialRingsDef_182 (sumDef_34 A T v) e = 0 := by
  rw [sum_eq_lem_764]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact mvpoly_poly_supp_le_lem_14 A T k

lemma matrix_linear_ne_zero_lem_90 {A T : ℕ} {P : R[X][X]} :
    CoreArithmeticDerivNs A T P ↔ ∀ e : ℕ × ℕ, polynomialRingsDef_182 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [polynomialRingsDef_182, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma matrix_linear_eq_lem_13436 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : CoreArithmeticDerivNs A T (sumDef_34 A T v) :=
  matrix_linear_ne_zero_lem_90.mpr fun _ he => by_contra fun h => he (matrix_linear_eq_zero_lem_20 v h)

lemma matrix_linear_eq_lem_12240 {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticDerivNs A T P) :
    sumDef_34 A T (fun k => polynomialRingsDef_182 P (polynomialRingsDef_730 A T k)) = P := by
  ext i j
  change polynomialRingsDef_182 _ (i, j) = polynomialRingsDef_182 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := matrix_linear_exists_lem_108 (e := (i, j)) h.1 h.2
    rw [← hk, matrix_linear_eq_lem_11076]
  · rw [matrix_linear_eq_zero_lem_20 _ h]
    by_contra hc
    exact h (matrix_linear_ne_zero_lem_90.mp hP (i, j) (Ne.symm hc))

lemma matrix_linear_eq_zero_lem_248 {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticDerivNs A T P)
    (h : ∀ k, polynomialRingsDef_182 P (polynomialRingsDef_730 A T k) = 0) : P = 0 := by
  rw [← matrix_linear_eq_lem_12240 hP]
  simp [h, sumDef_34]

private lemma CoreArithmeticDerivNs.mono {A T A' T' : ℕ} {P : R[X][X]} (h : CoreArithmeticDerivNs A T P) (hA : A ≤ A') (hT : T ≤ T') :
    CoreArithmeticDerivNs A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma matrix_linear_eq_lem_5904 {A T : ℕ} : CoreArithmeticDerivNs A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma CoreArithmeticDerivNs.nat_deg_eq_lem {A T : ℕ} {P : R[X][X]} (c : R) (hP : CoreArithmeticDerivNs A T P) : CoreArithmeticDerivNs A T (C (C c) * P) :=
  matrix_linear_ne_zero_lem_90.mpr fun e he => matrix_linear_ne_zero_lem_90.mp hP e (by rw [coeff_eq_lem_410] at he; exact right_ne_zero_of_mul he)

private lemma CoreArithmeticDerivNs.add {A T : ℕ} {P Q : R[X][X]} (hP : CoreArithmeticDerivNs A T P) (hQ : CoreArithmeticDerivNs A T Q) : CoreArithmeticDerivNs A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma CoreArithmeticDerivNs.mvpoly_poly_eq_lem_14 {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticDerivNs A T P) : CoreArithmeticDerivNs A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma CoreArithmeticDerivNs.core_arithmetic_prop_lem_12 {A T : ℕ} {P Q : R[X][X]} (hP : CoreArithmeticDerivNs A T P) (hQ : CoreArithmeticDerivNs A T Q) : CoreArithmeticDerivNs A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.mvpoly_poly_eq_lem_14

private lemma CoreArithmeticDerivNs.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : CoreArithmeticDerivNs A T P) (hQ : CoreArithmeticDerivNs A' T' Q) :
    CoreArithmeticDerivNs (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma CoreArithmeticDerivNs.mvpoly_poly_deriv_mem_lem {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticDerivNs A T P) : CoreArithmeticDerivNs (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma poly_deriv_supp_eq_lem_4 (u : R[X][X]) (j : ℕ) : (polynomial_rings_prop_lem_1318 u).coeff j = derivative (u.coeff j) := by
  simp only [polynomial_rings_prop_lem_1318, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma CoreArithmeticDerivNs.polynomial_rings_prop_lem_1318 {A T : ℕ} {P : R[X][X]} (hP : CoreArithmeticDerivNs A T P) : CoreArithmeticDerivNs A T (polynomial_rings_prop_lem_1318 P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [poly_deriv_supp_eq_lem_4, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [poly_deriv_supp_eq_lem_4]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma matrix_linear_eq_lem_5756 (P Q : R[X][X]) : polynomial_rings_prop_lem_1318 (P + Q) = polynomial_rings_prop_lem_1318 P + polynomial_rings_prop_lem_1318 Q := by
  ext1 j; simp [poly_deriv_supp_eq_lem_4]

lemma coeff_eq_lem_116 (c : R) (P : R[X][X]) : polynomial_rings_prop_lem_1318 (C (C c) * P) = C (C c) * polynomial_rings_prop_lem_1318 P := by
  ext1 j; simp [poly_deriv_supp_eq_lem_4, coeff_C_mul]

lemma deriv_eq_lem_444 (G P Q : R[X][X]) : derivDef_120 G (P + Q) = derivDef_120 G P + derivDef_120 G Q := by
  simp only [derivDef_120, mvpolyPolyDerivDef_34, matrix_linear_eq_lem_5756, derivative_add]; ring

lemma matrix_linear_eq_lem_9662 (G : R[X][X]) (c : R) (P : R[X][X]) :
    derivDef_120 G (C (C c) * P) = C (C c) * derivDef_120 G P := by
  simp only [derivDef_120, mvpolyPolyDerivDef_34, coeff_eq_lem_116, derivative_C_mul]; ring

lemma sum_mem_lem_1392 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    derivDef_120 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * derivDef_120 G (m k) := by
  classical
  refine Finset.induction_on s (by simp [derivDef_120, mvpolyPolyDerivDef_34, polynomial_rings_prop_lem_1318]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, deriv_eq_lem_444, matrix_linear_eq_lem_9662, ih]

lemma deriv_eq_zero_lem_126 (G : R[X][X]) : derivDef_120 G (derivative G) = 0 := by
  simp [derivDef_120]

lemma matrix_linear_eq_lem_9868 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    polynomialRingsDef_182 (P.map (mapRingHom φ)) e = φ (polynomialRingsDef_182 P e) := by
  simp [polynomialRingsDef_182, coeff_map]

lemma matrix_linear_eq_lem_5834 {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (polynomial_rings_prop_lem_1318 u).map (mapRingHom φ) = polynomial_rings_prop_lem_1318 (u.map (mapRingHom φ)) := by
  ext1 j
  simp [poly_deriv_supp_eq_lem_4, coeff_map, derivative_map]

lemma matrix_linear_eq_lem_12978 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (derivDef_120 G u).map (mapRingHom φ) = derivDef_120 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [derivDef_120, mvpolyPolyDerivDef_34, Polynomial.map_sub, Polynomial.map_mul, matrix_linear_eq_lem_5834, ← derivative_map]

lemma matrix_linear_eq_lem_8670 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (polynomialRingsDef_1028 e : R[X][X]).map (mapRingHom φ) = polynomialRingsDef_1028 e := by
  simp [polynomialRingsDef_1028]

lemma matrix_linear_prop_lem_160 {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma matrix_linear_eq_lem_5274 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (matrixDef_396 a N G).map φ = matrixDef_396 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixDef_396]
  rw [← matrix_linear_eq_lem_9868]
  erw [matrix_linear_prop_lem_160]
  simp only [matrix_linear_eq_lem_12978, matrix_linear_eq_lem_8670, Polynomial.map_neg, Polynomial.map_mul]

lemma matrix_linear_eq_lem_11802 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (matrixDef_508 a N G).map φ = matrixDef_508 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixDef_508]
  rw [← matrix_linear_eq_lem_9868]
  erw [matrix_linear_prop_lem_160]
  simp only [matrix_linear_eq_lem_8670, Polynomial.map_mul, derivative_map]

def matrixLinearDef_1434 (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => polynomialRingsDef_182 u (polynomialRingsDef_730 A T k)) (fun k => polynomialRingsDef_182 w (polynomialRingsDef_730 A' T' k))

def matrixLinearDef_78 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  sumDef_34 A T fun k => v (Fin.castAdd _ k)

def matrixLinearDef_864 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  sumDef_34 A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma matrix_linear_eq_lem_11672 {u : R[X][X]} (w : R[X][X]) (hu : CoreArithmeticDerivNs A T u) :
    matrixLinearDef_78 A T A' T' (matrixLinearDef_1434 A T A' T' u w) = u := by
  simp only [matrixLinearDef_78, matrixLinearDef_1434, Fin.addCases_left]
  exact matrix_linear_eq_lem_12240 hu

lemma matrix_linear_eq_lem_1148 (u : R[X][X]) {w : R[X][X]} (hw : CoreArithmeticDerivNs A' T' w) :
    matrixLinearDef_864 A T A' T' (matrixLinearDef_1434 A T A' T' u w) = w := by
  simp only [matrixLinearDef_864, matrixLinearDef_1434, Fin.addCases_right]
  exact matrix_linear_eq_lem_12240 hw

lemma matrix_linear_eq_lem_13158 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    matrixLinearDef_1434 A T A' T' (matrixLinearDef_78 A T A' T' v) (matrixLinearDef_864 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [matrixLinearDef_1434, matrixLinearDef_78, matrixLinearDef_864, matrix_linear_eq_lem_11076]

lemma matrix_linear_eq_lem_4238 (c : R) (u w : R[X][X]) :
    c • matrixLinearDef_1434 A T A' T' u w = matrixLinearDef_1434 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [matrixLinearDef_1434, coeff_eq_lem_410]

lemma matrix_linear_eq_zero_lem_102 : matrixLinearDef_1434 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [matrixLinearDef_1434, sum_eq_zero_lem_220]

lemma matrix_linear_eq_lem_10960 {u w u' w' : R[X][X]} (hu : CoreArithmeticDerivNs A T u) (hw : CoreArithmeticDerivNs A' T' w) (hu' : CoreArithmeticDerivNs A T u')
    (hw' : CoreArithmeticDerivNs A' T' w') (h : matrixLinearDef_1434 A T A' T' u w = matrixLinearDef_1434 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← matrix_linear_eq_lem_11672 w hu, h, matrix_linear_eq_lem_11672 w' hu'],
    by rw [← matrix_linear_eq_lem_1148 u hw, h, matrix_linear_eq_lem_1148 u' hw']⟩

lemma matrix_linear_prop_lem_204 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    CoreArithmeticDerivNs A T (matrixLinearDef_78 A T A' T' v) :=
  matrix_linear_eq_lem_13436 _ _ _

lemma matrix_linear_prop_lem_2294 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    CoreArithmeticDerivNs A' T' (matrixLinearDef_864 A T A' T' v) :=
  matrix_linear_eq_lem_13436 _ _ _

end Pair

lemma matrix_linear_eq_lem_672 (a N : ℕ) (G : R[X][X]) (v : Fin (polynomialRingsDef_742 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (matrixDef_396 a N G).mulVec v o = polynomialRingsDef_182 (derivDef_120 G (matrixLinearDef_78 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * matrixLinearDef_864 (N - 1) (a * N) (2 * N) (2 * a * N) v) (polynomialRingsDef_730 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), matrixDef_396 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixDef_396, Fin.addCases_left, Fin.addCases_right, matrixLinearDef_78, matrixLinearDef_864, sumDef_34, sum_mem_lem_1392,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, matrix_linear_eq_lem_4354, sum_mem_lem_796]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [coeff_eq_lem_410, mul_comm]
  · rw [mul_left_comm G, matrix_linear_eq_zero_lem_834, matrix_linear_eq_zero_lem_834, coeff_eq_lem_410]
    ring

lemma deriv_eq_lem_420 (a N : ℕ) (G : R[X][X]) (v : Fin (matrixDef_812 a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (matrixDef_508 a N G).mulVec v o = polynomialRingsDef_182 (matrixLinearDef_78 (N - 1) (a * N) (N - 1) (a * N) v * G +
      matrixLinearDef_864 (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (polynomialRingsDef_730 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), matrixDef_508 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixDef_508, Fin.addCases_left, Fin.addCases_right, matrixLinearDef_78, matrixLinearDef_864, sumDef_34, Finset.sum_mul,
    mul_assoc, matrix_linear_eq_lem_4354, sum_mem_lem_796]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [coeff_eq_lem_410, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma matrix_linear_iff_lem_788 (G u w : K[X][X]) : IsDerivEqPred G u w ↔ derivDef_120 G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma matrix_linear_prop_lem_1052 (hG : CoreArithmeticDerivNs N (a * N) G) {u w : K[X][X]} (hu : CoreArithmeticDerivNs (N - 1) (a * N) u)
    (hw : CoreArithmeticDerivNs (2 * N) (2 * a * N) w) : CoreArithmeticDerivNs (3 * N) (3 * a * N) (derivDef_120 G u - G * w) := by
  have hg := hG.mvpoly_poly_deriv_mem_lem
  have h_le_hyp_1668 := hG.polynomial_rings_prop_lem_1318
  have hgt := hg.polynomial_rings_prop_lem_1318
  have hdu : CoreArithmeticDerivNs (2 * N) (2 * a * N) (mvpolyPolyDerivDef_34 G u) :=
    ((hg.mul hu.polynomial_rings_prop_lem_1318).mono (by omega) (le_of_eq (by ring))).core_arithmetic_prop_lem_12
      ((h_le_hyp_1668.mul hu.mvpoly_poly_deriv_mem_lem).mono (by omega) (le_of_eq (by ring)))
  have matrix_linear_eq_lem_5466 : CoreArithmeticDerivNs (2 * N) (2 * a * N) (mvpolyPolyDerivDef_34 G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).core_arithmetic_prop_lem_12
      ((h_le_hyp_1668.mul hg.mvpoly_poly_deriv_mem_lem).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).core_arithmetic_prop_lem_12
    ((hu.mul matrix_linear_eq_lem_5466).mono (by omega) (le_of_eq (by ring)))).core_arithmetic_prop_lem_12 ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma deriv_prop_lem_16 (hG : CoreArithmeticDerivNs N (a * N) G) {x y : K[X][X]} (hx : CoreArithmeticDerivNs (N - 1) (a * N) x)
    (hy : CoreArithmeticDerivNs (N - 1) (a * N) y) : CoreArithmeticDerivNs (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.mvpoly_poly_deriv_mem_lem).mono (by omega) (le_of_eq (by ring)))

lemma matrix_linear_iff_lem_542 (hG : CoreArithmeticDerivNs N (a * N) G) (v : Fin (polynomialRingsDef_742 a N) → K) :
    (matrixDef_396 a N G).mulVec v = 0 ↔ IsDerivEqPred G (matrixLinearDef_78 (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (matrixLinearDef_864 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [matrix_linear_iff_lem_788]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := matrix_linear_prop_lem_204 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := matrix_linear_prop_lem_2294 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := matrix_linear_prop_lem_1052 hG hu hw
    refine matrix_linear_eq_zero_lem_248 hP fun o => ?_
    rw [← matrix_linear_eq_lem_672, h, Pi.zero_apply]
  · intro h
    funext o
    rw [matrix_linear_eq_lem_672, sub_eq_zero.mpr h, sum_eq_zero_lem_220, Pi.zero_apply]

lemma deriv_iff_lem_14 (hG : CoreArithmeticDerivNs N (a * N) G) (v : Fin (matrixDef_812 a N) → K) :
    (matrixDef_508 a N G).mulVec v = 0 ↔ matrixLinearDef_78 (N - 1) (a * N) (N - 1) (a * N) v * G +
      matrixLinearDef_864 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine matrix_linear_eq_zero_lem_248 (deriv_prop_lem_16 hG (matrix_linear_prop_lem_204 (A' := N - 1) (T' := a * N) v)
      (matrix_linear_prop_lem_2294 (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← deriv_eq_lem_420, h, Pi.zero_apply]
  · intro h
    funext o
    rw [deriv_eq_lem_420, h, sum_eq_zero_lem_220, Pi.zero_apply]

lemma finrank_eq_of_matrix_lem_10 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma finrank_le_of_lin_indep_submodule_lem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono mvpoly_poly_submodule_exists_lem_6
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma finrank_le_of_submodule_lem_2 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem matrix_linear_eq_lem_8112 : IsDerivExistsPred12 := by
  intro a N R _ G K _ φ hN hG
  rw [matrix_linear_eq_lem_5274, matrix_linear_eq_lem_11802]
  have : FiniteDimensional K (Fin (polynomialRingsDef_742 a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (matrixDef_812 a N) → K) := inferInstance
  have matrix_iff_lem_44 : ∀ v, v ∈ LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin ↔
      IsDerivEqPred (G.map (mapRingHom φ)) (matrixLinearDef_78 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (matrixLinearDef_864 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_linear_iff_lem_542 hG]
  have matrix_linear_exists_of_matrix_inj_lem_2 : ∀ v, v ∈ LinearMap.ker (matrixDef_508 a N (G.map (mapRingHom φ))).mulVecLin ↔
      matrixLinearDef_78 (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        matrixLinearDef_864 (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, deriv_iff_lem_14 hG]
  have h_step_hyp_58972 : (matrixDef_396 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin) = polynomialRingsDef_742 a N :=
    finrank_eq_of_matrix_lem_10 _
  have h_step_hyp_44050 : (matrixDef_508 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (matrixDef_508 a N (G.map (mapRingHom φ))).mulVecLin) = matrixDef_812 a N :=
    finrank_eq_of_matrix_lem_10 _
  have hg : CoreArithmeticDerivNs (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.mvpoly_poly_deriv_mem_lem
  have hg0 : (matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (polynomialRingsDef_742 a N) → K) ∈ LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (matrix_iff_lem_44 _).mpr ?_
    rw [matrix_linear_eq_lem_11672 _ hg, matrix_linear_eq_lem_1148 _ matrix_linear_eq_lem_5904, matrix_linear_iff_lem_788, deriv_eq_zero_lem_126, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR coeff_ne_zero_of_val_lem => ?_, fun H => ?_, fun x y hx hy hxy coeff_ne_zero_of_val_lem => ?_⟩
  · have hle : LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (polynomialRingsDef_742 a N) → K)} := by
      intro v core_arithmetic_eq_lem_15176
      rw [matrix_iff_lem_44] at core_arithmetic_eq_lem_15176
      obtain ⟨hw0, c, hc⟩ := H _ _ (matrix_linear_prop_lem_204 (A' := 2 * N) (T' := 2 * a * N) v)
        (matrix_linear_prop_lem_2294 (A := N - 1) (T := a * N) v) core_arithmetic_eq_lem_15176
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (polynomialRingsDef_742 a N) → K)).mpr ⟨c, ?_⟩
      have e := matrix_linear_eq_lem_13158 (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← matrix_linear_eq_lem_4238] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (polynomialRingsDef_742 a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have h_eq_hyp_8490 : Module.finrank K (LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (polynomialRingsDef_742 a N) → K) ∈
        LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (matrix_iff_lem_44 _).mpr ?_
      rw [matrix_linear_eq_lem_11672 _ hu, matrix_linear_eq_lem_1148 _ hw]
      exact hR
    have hli : LinearIndependent K ![(matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (polynomialRingsDef_742 a N) → K),
        matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (matrix_linear_eq_lem_10960 hg matrix_linear_eq_lem_5904 matrix_linear_eq_lem_5904 matrix_linear_eq_lem_5904 (h0.trans matrix_linear_eq_zero_lem_102.symm)).1
      · change c • matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          matrixLinearDef_1434 (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [matrix_linear_eq_lem_4238, mul_zero] at hc
        have huw := matrix_linear_eq_lem_10960 (hg.nat_deg_eq_lem c) matrix_linear_eq_lem_5904 hu hw hc
        rcases coeff_ne_zero_of_val_lem with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := finrank_le_of_lin_indep_submodule_lem (V := Fin (polynomialRingsDef_742 a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (matrixDef_396 a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (matrixDef_508 a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v core_arithmetic_eq_lem_15176
      rw [matrix_linear_exists_of_matrix_inj_lem_2] at core_arithmetic_eq_lem_15176
      obtain ⟨hx0, hy0⟩ := H _ _ (matrix_linear_prop_lem_204 (A' := N - 1) (T' := a * N) v)
        (matrix_linear_prop_lem_2294 (A := N - 1) (T := a * N) v) core_arithmetic_eq_lem_15176
      have hv' := matrix_linear_eq_lem_13158 (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, matrix_linear_eq_zero_lem_102] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at h_step_hyp_44050
    omega
  · have core_arithmetic_eq_lem_15176 : (matrixLinearDef_1434 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (matrixDef_812 a N) → K) ∈
        LinearMap.ker (matrixDef_508 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (matrix_linear_exists_of_matrix_inj_lem_2 _).mpr ?_
      rw [matrix_linear_eq_lem_11672 _ hx, matrix_linear_eq_lem_1148 _ hy]
      exact hxy
    have abs_sum_le_lem_246 : (matrixLinearDef_1434 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (matrixDef_812 a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := matrix_linear_eq_lem_10960 hx hy matrix_linear_eq_lem_5904 matrix_linear_eq_lem_5904 (h0.trans matrix_linear_eq_zero_lem_102.symm)
      rcases coeff_ne_zero_of_val_lem with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := finrank_le_of_submodule_lem_2 (V := Fin (matrixDef_812 a N) → K) _ core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    have h_eq_hyp_8490 : 1 ≤ Module.finrank K (LinearMap.ker (matrixDef_508 a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end Arithmetic2.D
