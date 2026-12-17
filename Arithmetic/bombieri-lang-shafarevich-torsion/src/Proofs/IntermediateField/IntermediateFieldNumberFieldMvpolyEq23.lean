module

public import Proofs.MvPolynomial.MvpolyPolyCoeff

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

open MvPolynomial aux_sym_5167.aux_sym_6953

private theorem aeval_eq_of_mvpoly_lem_114 {σ : Type*} {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsHomogeneous m) (κ : ℂ) (v : σ → ℂ) :
    aeval (κ • v) p = κ ^ m * aeval v p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : (d.sum fun _ e => e) = m := by
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hd)
  rw [Finsupp.sum] at aux_sym_8921
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  have aux_sym_5406 : (d.prod fun _ e => κ ^ e) = κ ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  rw [aux_sym_5406]
  ring

private theorem poly_finset_mem_of_mvpoly_lem {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (κ : ℂ) (v : σ → ℂ) (W : ℂ) :
    (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        κ ^ (k * (q.natDegree - i)) * aeval v (q.coeff i) * W ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_of_mvpoly_lem_114 (hq i)]

private theorem eq_zero_of_mvpoly_poly_lem {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)}
    {k : ℕ} (hk : 0 < k) (h_step_16576 : q.Monic)
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (v : σ → ℂ) {W : ℂ}
    (h : (q.map (aeval (R := ℚ) ((0 : ℂ) • v)).toRingHom).eval W = 0) : W = 0 := by
  rw [poly_finset_mem_of_mvpoly_lem hq, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h
  · simp only [Nat.sub_self, mul_zero, pow_zero, h_step_16576.coeff_natDegree, map_one, one_mul] at h
    exact eq_zero_of_pow_eq_zero h
  · intro i hi
    have : k * (q.natDegree - i) ≠ 0 :=
      (Nat.mul_pos hk (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))).ne'
    rw [zero_pow this, zero_mul, zero_mul]

private theorem aeval_eval_eq_zero_of_mvpoly_lem_2 {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) {κ : ℂ} (hκ : κ ≠ 0)
    (v : σ → ℂ) {W : ℂ} (h : (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W = 0) :
    (q.map (aeval (R := ℚ) v).toRingHom).eval (W / κ ^ k) = 0 := by
  rw [poly_finset_mem_of_mvpoly_lem hq] at h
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

theorem of_mvpoly_poly_lem_62 {g M : ℕ}
    (h : ∀ f : Frame g M, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (auxDef_4242 g * (q.natDegree - i))) ∧
      ∀ τ, AuxNs1421 τ →
        (q.map (aeval (R := ℚ) (matrixComplexDef_138 M τ)).toRingHom).eval (auxDef_8630 M τ f) = 0) :
    numberFieldMatrixRingHomDef_4 g M := by
  intro τ hτ L _ _ i y ⟨κ, hκ⟩
  choose q h_step_16576 hhom aux_sym_5102 using h
  have hk : 0 < auxDef_4242 g := by unfold auxDef_4242; omega
  have h_step_47028 (f : Frame g M) :
      ((q f).map (aeval (R := ℚ) (κ • (i ∘ y))).toRingHom).eval (auxDef_8630 M τ f) = 0 := by
    rw [← hκ]
    exact aux_sym_5102 f τ hτ
  let := i.toAlgebra
  let α : Frame g M → ℂ := fun f => auxDef_8630 M τ f / κ ^ auxDef_4242 g
  have hint (f : Frame g M) : IsIntegral L (α f) := by
    by_cases h_step_18868 : κ = 0
    · simp [α, h_step_18868, zero_pow hk.ne', isIntegral_zero]
    refine ⟨(q f).map (aeval (R := ℚ) y).toRingHom, (h_step_16576 f).map _, ?_⟩
    have key := aeval_eval_eq_zero_of_mvpoly_lem_2 (hhom f) h_step_18868 (i ∘ y) (h_step_47028 f)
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
    κ ^ auxDef_4242 g, funext fun f => ?_⟩
  change auxDef_8630 M τ f = κ ^ auxDef_4242 g * (auxDef_8630 M τ f / κ ^ auxDef_4242 g)
  by_cases h_step_18868 : κ = 0
  · have hW := eq_zero_of_mvpoly_poly_lem hk (h_step_16576 f) (hhom f) (i ∘ y) (h_step_18868 ▸ h_step_47028 f)
    simp [hW]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ h_step_18868)]

theorem aux_lem_4671 : auxDef_6915 := by
  intro H g hg
  obtain ⟨M₀, h_step_7816, hH⟩ := H g hg
  exact ⟨M₀, h_step_7816, fun M hM hdvd => of_mvpoly_poly_lem_62 (hH M hM hdvd)⟩

end aux_sym_5167.aux_sym_6953.AuxNs109
