import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1194

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IsAlgClosed K]
  {W σ : Type} [AddCommGroup W] [Module K W]
  (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))

omit [IsAlgClosed K] in
theorem artin_galois_eq_of_mvpoly_poly_lem_344 (u : F) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (u • φ) = algebraMap F K u • map (algebraMap F K) φ := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

omit [IsAlgClosed K] in
theorem artin_galois_eq_of_mvpoly_poly_lem_106 (c : Ω) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (c • φ) = algebraMap Ω K c • map (algebraMap F K) φ := by
  ext β
  rw [coeff_map, coeff_smul, coeff_smul, coeff_map, Algebra.smul_def, map_mul, smul_eq_mul,
    ← IsScalarTower.algebraMap_apply]

omit [IsAlgClosed K] in
theorem artin_galois_eq_lem_8074 {D D' : ArtinGaloisNs28 K} {V : ValuationSubring K} (h : matrix_linear_le_lem_4 D V = matrix_linear_le_lem_4 D' V) :
    coeffSumDef_2 F G e m I D V = coeffSumDef_2 F G e m I D' V := by
  simp only [coeffSumDef_2, IsCoreArithmeticExistsPred16, h]

theorem artin_galois_mem_of_mvpoly_poly_lem_32 (D : ArtinGaloisNs28 K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ coeffSumDef_2 F G e m I (D + core_arithmetic_eq_lem_154 K {1, u}) V) (h' : u • φ ∈ coeffSumDef_2 F G e m I (D + core_arithmetic_eq_lem_154 K {1, u}) V) :
    φ ∈ coeffSumDef_2 F G e m I D V := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  have h2 := h'.2
  simp only [IsCoreArithmeticExistsPred16, artin_galois_eq_of_mvpoly_poly_lem_344] at h1 h2 ⊢
  rw [core_arithmetic_le_lem_6606, val_eq_lem_262] at h1 h2
  rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
  · rwa [max_eq_left hu, mul_one] at h1
  · rw [max_eq_right hu] at h2
    have core_arithmetic_eq_lem_15176 : V.valuation (algebraMap F K u) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu)
    have hu0 : algebraMap F K u ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (by rw [h0, map_zero])
    have := witt_subspace_iff_lem_2 (algebraMap F K u)⁻¹ (γ' := matrix_linear_le_lem_4 D V) (le_of_eq ?_) h2
    · rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at this
    · rw [map_inv₀, mul_comm, mul_assoc, mul_inv_cancel₀ core_arithmetic_eq_lem_15176, mul_one]

theorem artin_galois_mem_of_mvpoly_poly_lem_36 (D : ArtinGaloisNs28 K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ coeffSumDef_2 F G e m I D V) (ψ : MvPolynomial σ F) (h' : ψ ∈ coeffSumDef_2 F G e m I D V) :
    φ + u • ψ ∈ coeffSumDef_2 F G e m I (D + core_arithmetic_eq_lem_154 K {1, u}) V := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rcases Finset.mem_union.mp (support_add hα) with h1 | h1
    · exact h.1 h1
    · exact h'.1 (support_smul h1)
  · simp only [IsCoreArithmeticExistsPred16, map_add, artin_galois_eq_of_mvpoly_poly_lem_344]
    rw [core_arithmetic_le_lem_6606, val_eq_lem_262]
    exact add_mem (val_le_lem_248 (le_mul_of_one_le_right' (le_max_left _ _)) subset_rfl h.2)
      (witt_subspace_iff_lem_2 _ (by rw [mul_comm]; exact mul_le_mul' le_rfl (le_max_right _ _)) h'.2)

omit [IsAlgClosed K] in
theorem supp_abs_eq_lem (D : ArtinGaloisNs28 K) : Closed2 Ω (coeffSumDef_2 F G e m I D) := fun V =>
  ⟨⟨by simp, by simp only [IsCoreArithmeticExistsPred16, map_zero]; exact zero_mem _⟩,
    fun φ h ψ h' => ⟨fun α hα => by
      rcases Finset.mem_union.mp (support_add hα) with h1 | h1
      · exact h.1 h1
      · exact h'.1 h1, by simp only [IsCoreArithmeticExistsPred16, map_add]; exact add_mem h.2 h'.2⟩,
    fun c hc φ h => ⟨fun α hα => h.1 (support_smul hα), by
      simp only [IsCoreArithmeticExistsPred16, artin_galois_eq_of_mvpoly_poly_lem_106]
      exact witt_subspace_iff_lem_2 _ (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)) h.2⟩⟩

end ArtinGaloisNs1194

open ArtinGaloisNs1194 in
theorem ArtinGaloisNs1194 : IsArtinGaloisEqPred1142 := by
  intro hL L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ W σ _ _ _ o G e M hM m I
  have := hx.closed
  have key : ∀ D, letI := idealDef_278 o I
      MatrixLinearNs130 L (coeffSumDef_2 F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω)
        fun α => mono M α + D := by
    intro D V hV φ hφ
    refine ⟨fun h0 => ?_, fun α hα => ?_⟩
    · ext β
      by_cases hβ : β ∈ I
      · simpa using h0 ⟨β, hβ⟩
      · exact (notMem_support_iff.mp fun h => hβ (hφ.1 h)).trans (by simp)
    · show V.valuation (algebraMap F K (φ.coeff α.1)) ≤ matrix_linear_le_lem_4 (mono M α.1 + D) V
      rw [← coeff_map]
      refine hL L Ω K t x ht hx W σ o G e M hM V hV m D _ hφ.2 α.1 fun β hβ => ?_
      rw [coeff_map]
      by_cases h_ideal_mem_hyp_56 : β ∈ I
      · have := hα ⟨β, h_ideal_mem_hyp_56⟩ hβ
        simp only [LinearMap.restrictScalars_apply, lcoeff_apply] at this
        rw [this, map_zero]
      · rw [notMem_support_iff.mp fun h => h_ideal_mem_hyp_56 (hφ.1 h), map_zero]
  exact ⟨⟨fun D D' h V hV => artin_galois_eq_lem_8074 G e m I (h V hV),
    fun D u V φ h h' => artin_galois_mem_of_mvpoly_poly_lem_32 G e m I D u V φ h h',
    fun D u V φ h ψ h' => artin_galois_mem_of_mvpoly_poly_lem_36 G e m I D u V φ h ψ h',
    ⟨idealDef_278 o I, fun α => (lcoeff F α.1).restrictScalars Ω, key⟩⟩,
    fun D => ⟨supp_abs_eq_lem G e m I D, key D⟩⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
