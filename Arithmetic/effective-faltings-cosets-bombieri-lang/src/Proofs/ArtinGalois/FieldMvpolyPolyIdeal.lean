module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.PolynomialRings.DerivationChainDerivEqMvpoly
public import Proofs.PolynomialRings.WittSubspaceNs1084DerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial Matrix Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def mvpolyPolyIdealDef_184 (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def mvpolyPolyIdealDef_18 : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => mvpolyPolyIdealDef_184 ρ i.1)

private def mvpolyPolyMatrixDef_158 : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (mvpolyPolyIdealDef_184 ρ i)

private def mvpolyPolyDerivDef_74 (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((mvpolyPolyMatrixDef_158 T ρ).adjugate *ᵥ fun i => pderiv t (mvpolyPolyIdealDef_184 ρ i.1))

private def mvpolyPolyDetDef_2 (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (mvpolyPolyMatrixDef_158 T ρ).det • pderiv t + ∑ j, mvpolyPolyDerivDef_74 T ρ t j • pderiv j.1

private theorem det_deriv_eq_of_mvpoly_poly_lem_2 (t : ι) (r : MvPolynomial ι ℚ) :
    mvpolyPolyDetDef_2 T ρ t r = (mvpolyPolyMatrixDef_158 T ρ).det * pderiv t r +
      ∑ j, mvpolyPolyDerivDef_74 T ρ t j * pderiv j.1 r := by
  rw [mvpolyPolyDetDef_2, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem artin_galois_eq_zero_lem_140 (t : ι) (i : {i // i ∉ T}) :
    mvpolyPolyDetDef_2 T ρ t (mvpolyPolyIdealDef_184 ρ i.1) = 0 := by
  set J := mvpolyPolyMatrixDef_158 T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (mvpolyPolyIdealDef_184 ρ i.1)
  have matrix_eq_zero_lem_168 : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, mvpolyPolyDerivDef_74 T ρ t j * pderiv j.1 (mvpolyPolyIdealDef_184 ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [mvpolyPolyDerivDef_74, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [det_deriv_eq_of_mvpoly_poly_lem_2, hsum, matrix_eq_zero_lem_168]
  ring

private theorem det_eq_lem_28 (t : ι) {s : ι} (hs : s ∈ T) :
    mvpolyPolyDetDef_2 T ρ t (X s) = if s = t then (mvpolyPolyMatrixDef_158 T ρ).det else 0 := by
  rw [det_deriv_eq_of_mvpoly_poly_lem_2]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem artin_galois_mem_lem_506 (t : ι) :
    ∀ a ∈ mvpolyPolyIdealDef_18 T ρ, mvpolyPolyDetDef_2 T ρ t a ∈ mvpolyPolyIdealDef_18 T ρ := by
  intro a ha
  rw [mvpolyPolyIdealDef_18] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [artin_galois_eq_zero_lem_140]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem det_ne_zero_of_mvpoly_poly_lem {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : IsMvpolyPolyPropPred238 T ρ x) :
    aeval x (mvpolyPolyMatrixDef_158 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun core_arithmetic_eq_lem_15176 ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, mvpolyPolyMatrixDef_158, of_apply,
      mvpolyPolyIdealDef_184, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact abs_sum_le_lem_246 (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_10 {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : IsMvpolyPolyPropPred238 T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (mvpolyPolyIdealDef_18 T ρ).minimalPrimes)
    (h_ideal_hyp_104 : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (core_arithmetic_eq_zero_lem_46 : ∀ r, f r = 0 ↔ r ∈ q) (h_eq_hyp_7502 : IsPolynomialRingsExistsPred198 f) :
    gen (fun l => f (X l)) = ⊤ ∧ Specialises (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (polynomial_rings_eq_of_mvpoly_poly_lem_318 f r).symm
  have h_step_hyp_25176 : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have diff_det_eq_of_matrix_lem_6 : f (mvpolyPolyMatrixDef_158 T ρ).det ≠ 0 := fun h =>
    det_ne_zero_of_mvpoly_poly_lem T ρ hx (RingHom.mem_ker.1 (h_ideal_hyp_104 ((core_arithmetic_eq_zero_lem_46 _).1 h)))
  have det_exists_lem_30 : ∀ t r, f r = 0 → f (mvpolyPolyDetDef_2 T ρ t r) = 0 := fun t r hr =>
    (core_arithmetic_eq_zero_lem_46 _).2 (polynomial_rings_mem_of_ideal_prime_lem_4 _ (artin_galois_mem_lem_506 T ρ t) hq
      ((core_arithmetic_eq_zero_lem_46 r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (mvpolyPolyMatrixDef_158 T ρ).det)⁻¹ • polynomialRingsDef_316 (mvpolyPolyDetDef_2 T ρ t) h_eq_hyp_7502 (det_exists_lem_30 t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, polynomial_rings_eq_lem_4482, det_eq_lem_28 T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ diff_det_eq_of_matrix_lem_6
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := h_eq_hyp_7502 y
    exact div_mem (hmem a) (hmem b)
  · rw [h_step_hyp_25176, core_arithmetic_eq_zero_lem_46] at hg
    have := RingHom.mem_ker.1 (h_ideal_hyp_104 hg)
    rwa [aeval_map_algebraMap] at this
  · rw [h_step_hyp_25176]
    exact (core_arithmetic_eq_zero_lem_46 _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := Arithmetic2.V.WittSubspaceNs1084.polynomial_rings_prop_lem_658 (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem mvpoly_poly_prime_eq_lem : ArtinGaloisMainNs4 := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : mvpolyPolyIdealDef_18 T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (mvpolyPolyIdealDef_184 ρ i.1) = 0
    rw [mvpolyPolyIdealDef_184, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, h_ideal_hyp_104⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have core_arithmetic_eq_zero_lem_46 : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have h_eq_hyp_7502 : IsPolynomialRingsExistsPred198 f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, artin_galois_eq_zero_of_mvpoly_poly_lem_10 T ρ hx hq h_ideal_hyp_104 f core_arithmetic_eq_zero_lem_46 h_eq_hyp_7502⟩

end Arithmetic2.V.EffectiveForm.Field
