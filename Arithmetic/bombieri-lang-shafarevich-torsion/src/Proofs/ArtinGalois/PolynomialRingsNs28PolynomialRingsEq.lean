module

public import Proofs.PolynomialRings.PolynomialRingsNs28MvpolyPolyCoeff

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open MvPolynomial Arithmetic2.AbelianHeights

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {σ : Type*} {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsHomogeneous m) (κ : ℂ) (v : σ → ℂ) :
    aeval (κ • v) p = κ ^ m * aeval v p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : (d.sum fun _ e => e) = m := by
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hd)
  rw [Finsupp.sum] at IsPolyCoeffNatDegLePred6
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  have deriv_coeff_nat_deg_le_lem_6 : (d.prod fun _ e => κ ^ e) = κ ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  rw [deriv_coeff_nat_deg_le_lem_6]
  ring

private theorem artin_galois_prop_of_mvpoly_poly_lem_244 {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (κ : ℂ) (v : σ → ℂ) (W : ℂ) :
    (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        κ ^ (k * (q.natDegree - i)) * aeval v (q.coeff i) * W ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomial_rings_eq_of_mvpoly_poly_lem_662 (hq i)]

private theorem artin_galois_prop_of_mvpoly_poly_lem_10 {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)}
    {k : ℕ} (hk : 0 < k) (h_step_hyp_18768 : q.Monic)
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (v : σ → ℂ) {W : ℂ}
    (h : (q.map (aeval (R := ℚ) ((0 : ℂ) • v)).toRingHom).eval W = 0) : W = 0 := by
  rw [artin_galois_prop_of_mvpoly_poly_lem_244 hq, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h
  · simp only [Nat.sub_self, mul_zero, pow_zero, h_step_hyp_18768.coeff_natDegree, map_one, one_mul] at h
    exact eq_zero_of_pow_eq_zero h
  · intro i hi
    have : k * (q.natDegree - i) ≠ 0 :=
      (Nat.mul_pos hk (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))).ne'
    rw [zero_pow this, zero_mul, zero_mul]

private theorem artin_galois_prop_of_mvpoly_poly_lem_78 {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) {κ : ℂ} (hκ : κ ≠ 0)
    (v : σ → ℂ) {W : ℂ} (h : (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W = 0) :
    (q.map (aeval (R := ℚ) v).toRingHom).eval (W / κ ^ k) = 0 := by
  rw [artin_galois_prop_of_mvpoly_poly_lem_244 hq] at h
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have hmul : κ ^ (k * q.natDegree) *
      ∑ i ∈ Finset.range (q.natDegree + 1), aeval v (q.coeff i) * (W / κ ^ k) ^ i = 0 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : k * q.natDegree = k * (q.natDegree - i) + k * i := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hsplit, pow_add, div_pow, ← pow_mul]
    field_simp
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hκ)

theorem artin_galois_prop_of_mvpoly_poly_lem_226 {g M : ℕ}
    (h : ∀ f : Frame g M, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (abelianHeightsDef_282 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0) :
    IsMatrixExistsPred74 g M := by
  intro τ hτ L _ _ i y ⟨κ, hκ⟩
  choose q h_step_hyp_18768 hhom witt_subspace_prop_of_mvpoly_poly_lem_138 using h
  have hk : 0 < abelianHeightsDef_282 g := by unfold abelianHeightsDef_282; omega
  have h_coeff_eq_hyp_52 (f : Frame g M) :
      ((q f).map (aeval (R := ℚ) (κ • (i ∘ y))).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0 := by
    rw [← hκ]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 f τ hτ
  let := i.toAlgebra
  let α : Frame g M → ℂ := fun f => matrixDetMatrixDef_8 M τ f / κ ^ abelianHeightsDef_282 g
  have hint (f : Frame g M) : IsIntegral L (α f) := by
    by_cases h_le_hyp_5262 : κ = 0
    · simp [α, h_le_hyp_5262, zero_pow hk.ne', isIntegral_zero]
    refine ⟨(q f).map (aeval (R := ℚ) y).toRingHom, (h_step_hyp_18768 f).map _, ?_⟩
    have key := artin_galois_prop_of_mvpoly_poly_lem_78 (hhom f) h_le_hyp_5262 (i ∘ y) (h_coeff_eq_hyp_52 f)
    rw [Polynomial.eval_map] at key
    rw [Polynomial.eval₂_map]
    convert key using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun c => ?_) <;>
      simp [RingHom.algebraMap_toAlgebra]
  let L' := IntermediateField.adjoin L (Set.range α)
  have : FiniteDimensional L L' :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨f, rfl⟩; exact hint f)
  have : NumberField L' := NumberField.of_module_finite L L'
  refine ⟨L', inferInstance, inferInstance, inferInstance, L'.val.toRingHom,
    fun f => ⟨α f, IntermediateField.subset_adjoin L _ ⟨f, rfl⟩⟩, RingHom.ext fun _ => rfl,
    κ ^ abelianHeightsDef_282 g, funext fun f => ?_⟩
  change matrixDetMatrixDef_8 M τ f = κ ^ abelianHeightsDef_282 g * (matrixDetMatrixDef_8 M τ f / κ ^ abelianHeightsDef_282 g)
  by_cases h_le_hyp_5262 : κ = 0
  · have hW := artin_galois_prop_of_mvpoly_poly_lem_10 hk (h_step_hyp_18768 f) (hhom f) (i ∘ y) (h_le_hyp_5262 ▸ h_coeff_eq_hyp_52 f)
    simp [hW]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ h_le_hyp_5262)]

theorem artin_galois_eq_lem_1410 : IsPolynomialRingsEqPred774 := by
  intro H g hg
  obtain ⟨M₀, h_step_hyp_8892, hH⟩ := H g hg
  exact ⟨M₀, h_step_hyp_8892, fun M hM hdvd => artin_galois_prop_of_mvpoly_poly_lem_226 (hH M hM hdvd)⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
