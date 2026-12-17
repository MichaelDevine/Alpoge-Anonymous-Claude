module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.Derivation.DerivationMvpolyLinearMapEq
public import Proofs.Derivation.DerivationMvpolyRingHomEq10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial Matrix aux_sym_5167.V.AuxNs417.AuxNs4726.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def mvpolyAlgHomDef_27 (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def mvpolyIdealDef_5 : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => mvpolyAlgHomDef_27 ρ i.1)

private def mvpolyMatrixDef_27 : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (mvpolyAlgHomDef_27 ρ i)

private def mvpolyMatrixDef_26 (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((mvpolyMatrixDef_27 T ρ).adjugate *ᵥ fun i => pderiv t (mvpolyAlgHomDef_27 ρ i.1))

private def auxDef_413 (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (mvpolyMatrixDef_27 T ρ).det • pderiv t + ∑ j, mvpolyMatrixDef_26 T ρ t j • pderiv j.1

private theorem mvpoly_det_eq_lem_6 (t : ι) (r : MvPolynomial ι ℚ) :
    auxDef_413 T ρ t r = (mvpolyMatrixDef_27 T ρ).det * pderiv t r +
      ∑ j, mvpolyMatrixDef_26 T ρ t j * pderiv j.1 r := by
  rw [auxDef_413, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem aux_eq_zero_lem_354 (t : ι) (i : {i // i ∉ T}) :
    auxDef_413 T ρ t (mvpolyAlgHomDef_27 ρ i.1) = 0 := by
  set J := mvpolyMatrixDef_27 T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (mvpolyAlgHomDef_27 ρ i.1)
  have aux_sym_5952 : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, mvpolyMatrixDef_26 T ρ t j * pderiv j.1 (mvpolyAlgHomDef_27 ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [mvpolyMatrixDef_26, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [mvpoly_det_eq_lem_6, hsum, aux_sym_5952]
  ring

private theorem det_eq_lem_4 (t : ι) {s : ι} (hs : s ∈ T) :
    auxDef_413 T ρ t (X s) = if s = t then (mvpolyMatrixDef_27 T ρ).det else 0 := by
  rw [mvpoly_det_eq_lem_6]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem aux_mem_lem_1049 (t : ι) :
    ∀ a ∈ mvpolyIdealDef_5 T ρ, auxDef_413 T ρ t a ∈ mvpolyIdealDef_5 T ρ := by
  intro a ha
  rw [mvpolyIdealDef_5] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [aux_eq_zero_lem_354]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem det_aeval_ne_zero_lem {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : mvpolyFinsetAevalDef_14 T ρ x) :
    aeval x (mvpolyMatrixDef_27 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun aux_sym_6589 ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, mvpolyMatrixDef_27, of_apply,
      mvpolyAlgHomDef_27, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact aux_sym_10642 (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem aeval_eq_zero_of_mvpoly_ideal_lem {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : mvpolyFinsetAevalDef_14 T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (mvpolyIdealDef_5 T ρ).minimalPrimes)
    (h_step_38416 : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (aux_sym_706 : ∀ r, f r = 0 ↔ r ∈ q) (h_step_43002 : ringHomDef_67 f) :
    gen (fun l => f (X l)) = ⊤ ∧ AuxNs3351 (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (aeval_eq_of_mvpoly_ring_hom_lem_5 f r).symm
  have h_step_22276 : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have aux_sym_6395 : f (mvpolyMatrixDef_27 T ρ).det ≠ 0 := fun h =>
    det_aeval_ne_zero_lem T ρ hx (RingHom.mem_ker.1 (h_step_38416 ((aux_sym_706 _).1 h)))
  have aux_sym_5181 : ∀ t r, f r = 0 → f (auxDef_413 T ρ t r) = 0 := fun t r hr =>
    (aux_sym_706 _).2 (mem_of_derivation_ideal_lem_20 _ (aux_mem_lem_1049 T ρ t) hq
      ((aux_sym_706 r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (mvpolyMatrixDef_27 T ρ).det)⁻¹ • derivationLinearMapRingHomDef_4 (auxDef_413 T ρ t) h_step_43002 (aux_sym_5181 t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, aux_eq_lem_10096, det_eq_lem_4 T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ aux_sym_6395
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := h_step_43002 y
    exact div_mem (hmem a) (hmem b)
  · rw [h_step_22276, aux_sym_706] at hg
    have := RingHom.mem_ker.1 (h_step_38416 hg)
    rwa [aeval_map_algebraMap] at this
  · rw [h_step_22276]
    exact (aux_sym_706 _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := aux_sym_5167.V.AuxNs6103.of_derivation_lem_100 (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem aux_lem_1053 : AuxNs5184 := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : mvpolyIdealDef_5 T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (mvpolyAlgHomDef_27 ρ i.1) = 0
    rw [mvpolyAlgHomDef_27, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, h_step_38416⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have aux_sym_706 : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have h_step_43002 : ringHomDef_67 f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, aeval_eq_zero_of_mvpoly_ideal_lem T ρ hx hq h_step_38416 f aux_sym_706 h_step_43002⟩

end aux_sym_5167.V.aux_sym_7037.Field
