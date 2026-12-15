import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace PolynomialRingsNs1020

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def value_2 : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma mvpoly_poly_eq_lem_820 (p : MvPolynomial (Fin (n + 1)) A) :
    value_2 P p = algebraMap B k (aeval P.val p) := rfl

def mvpolyPolyDerivDef_50 (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((value_2 (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma deriv_sum_eq_of_mvpoly_poly_lem_102 (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    mvpolyPolyDerivDef_50 P z p = ∑ j, z j * value_2 P (pderiv j p) := by
  simp [mvpolyPolyDerivDef_50, smul_eq_mul]

lemma witt_subspace_eq_of_mvpoly_poly_lem_494 (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    mvpolyPolyDerivDef_50 P z (p * q) = value_2 P p * mvpolyPolyDerivDef_50 P z q + value_2 P q * mvpolyPolyDerivDef_50 P z p := by
  simp only [deriv_sum_eq_of_mvpoly_poly_lem_102, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mvpoly_poly_eq_zero_lem_210 (a : Fin n) : value_2 (k := k) P (P.relation a) = 0 := by
  simp [mvpoly_poly_eq_lem_820]

lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_148 {z : Fin (n + 1) → k} (hz : ∀ a, mvpolyPolyDerivDef_50 P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : mvpolyPolyDerivDef_50 P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, witt_subspace_eq_of_mvpoly_poly_lem_494, hz, mvpoly_poly_eq_zero_lem_210]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_160 {z : Fin (n + 1) → k} (hz : ∀ a, mvpolyPolyDerivDef_50 P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    mvpolyPolyDerivDef_50 P z p = mvpolyPolyDerivDef_50 P z q := by
  have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_148 P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def deriv_sum_eq_of_coeff_lem (z : Fin (n + 1) → k) (hz : ∀ a, mvpolyPolyDerivDef_50 P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := mvpolyPolyDerivDef_50 P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_160 P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_160 P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change mvpolyPolyDerivDef_50 P z (P.σ 1) = 0
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_160 P hz (q := 1) (by simp)]
    simp [deriv_sum_eq_of_mvpoly_poly_lem_102]
  leibniz' a b := by
    change mvpolyPolyDerivDef_50 P z (P.σ (a * b)) = a • mvpolyPolyDerivDef_50 P z (P.σ b) + b • mvpolyPolyDerivDef_50 P z (P.σ a)
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_160 P hz (q := P.σ a * P.σ b) (by simp), witt_subspace_eq_of_mvpoly_poly_lem_494]
    simp [mvpoly_poly_eq_lem_820, Algebra.smul_def]

lemma polynomial_rings_eq_lem_1734 (z : Fin (n + 1) → k) (hz : ∀ a, mvpolyPolyDerivDef_50 P z (P.relation a) = 0)
    (m : Fin (n + 1)) : deriv_sum_eq_of_coeff_lem P z hz (P.val m) = z m := by
  change mvpolyPolyDerivDef_50 P z (P.σ (P.val m)) = z m
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_160 P hz (q := MvPolynomial.X m) (by simp), deriv_sum_eq_of_mvpoly_poly_lem_102]
  simp [pderiv_X, Pi.single_apply]

lemma polynomial_rings_ne_zero_lem_140 (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, mvpolyPolyDerivDef_50 P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have diff_det_eq_of_matrix_lem_6 : ((value_2 (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (value_2 (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, h_step_hyp_21172, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
  refine ⟨z, h_step_hyp_21172, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [deriv_sum_eq_of_mvpoly_poly_lem_102, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end PolynomialRingsNs1020

theorem PolynomialRingsNs1020 : IsCoreArithmeticEqPred2324 := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, h_step_hyp_21172, -, hz⟩ := PolynomialRingsNs1020.polynomial_rings_ne_zero_lem_140 P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h_step_hyp_21172
  obtain ⟨w, hw0, h_eq_hyp_1886, hw⟩ := PolynomialRingsNs1020.polynomial_rings_ne_zero_lem_140 P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨PolynomialRingsNs1020.deriv_sum_eq_of_coeff_lem P z hz, PolynomialRingsNs1020.deriv_sum_eq_of_coeff_lem P w hw, P.val j, P.val l, ?_⟩
  rw [PolynomialRingsNs1020.polynomial_rings_eq_lem_1734, PolynomialRingsNs1020.polynomial_rings_eq_lem_1734, PolynomialRingsNs1020.polynomial_rings_eq_lem_1734, PolynomialRingsNs1020.polynomial_rings_eq_lem_1734, h_eq_hyp_1886,
    mul_zero]
  exact mul_ne_zero hj hl

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
