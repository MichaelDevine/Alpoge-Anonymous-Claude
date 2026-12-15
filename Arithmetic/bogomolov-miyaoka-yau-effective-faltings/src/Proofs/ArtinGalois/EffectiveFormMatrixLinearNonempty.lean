import Proofs.ArtinGalois.EffectiveFormMatrixLinearLe
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace ArtinGaloisNs1310
open MvPolynomial V.SchemeSetting SearchHeights

def matrix_linear_nonempty_lem_12 (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem deriv_val_exists_of_mvpoly_poly_lem (E : List SearchProcedure) (x y : ℕ → ℂ) (hy : ∀ c ∈ E, c.val (coreArithmeticDef_1216 x y) = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)) :
    ∃ θ : ℂ, IsIntegral (IntermediateField.adjoin ℚ (Set.range x)) θ ∧
      ∃ q : ℕ → Polynomial (IntermediateField.adjoin ℚ (Set.range x)), ∀ θ' : ℂ,
        Polynomial.aeval θ' (minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ) = 0 →
          ∀ c ∈ E, c.val (coreArithmeticDef_1216 x fun i => if i < core_arithmetic_lt_lem_330 E then Polynomial.aeval θ' (q i) else 0) = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let S : Set ℂ := Set.range fun i : Fin (core_arithmetic_lt_lem_330 E) => y i
  have hint : ∀ s ∈ S, IsIntegral K s := by
    rintro _ ⟨i, rfl⟩
    exact (halg i).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K S) := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K S)
  have h_step_hyp_14612 : IsIntegral K α := IsIntegral.of_finite K α
  have hθ : IsIntegral K (α : ℂ) := h_step_hyp_14612.map (IntermediateField.val _)
  have hq : ∀ i, ∃ q : Polynomial K, i < core_arithmetic_lt_lem_330 E → Polynomial.aeval (α : ℂ) q = y i := by
    intro i
    by_cases hi : i < core_arithmetic_lt_lem_330 E
    · have hmem : (⟨y i, IntermediateField.subset_adjoin K S ⟨⟨i, hi⟩, rfl⟩⟩ : IntermediateField.adjoin K S) ∈
          (Algebra.adjoin K {α} : Subalgebra K (IntermediateField.adjoin K S)) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_14612.isAlgebraic, hα]
        exact Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨q, hq⟩ := hmem
      refine ⟨q, fun _ => ?_⟩
      have h1 : ((Polynomial.aeval α q : IntermediateField.adjoin K S) : ℂ) = y i := congrArg Subtype.val hq
      rw [← h1]
      exact Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin K S)) α q
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨α, hθ, q, fun θ' h_step_hyp_27092 c hc => ?_⟩
  let F := IntermediateField.adjoin K {(α : ℂ)}
  let g : F := IntermediateField.AdjoinSimple.gen K (α : ℂ)
  let v : ℕ → F := IsMatrixLinearLePred76 (fun j => algebraMap K F (matrix_linear_nonempty_lem_12 x j)) fun i => if i < core_arithmetic_lt_lem_330 E then Polynomial.aeval g (q i) else 0
  have core_arithmetic_eq_lem_15176 : c.val v = 0 := by
    apply Subtype.ext
    have e := artin_galois_eq_lem_8756 (IntermediateField.val F) v c
    simp only [IntermediateField.coe_val] at e
    rw [ZeroMemClass.coe_zero, ← e, polynomial_rings_eq_lem_1426, ← hy c hc, artin_galois_eq_lem_7180]
    refine artin_galois_eq_lem_4594 E hc _ _ _ fun j hj => ?_
    · simp only [hj, ite_true]
      rw [← hq j hj]
      exact (Polynomial.aeval_algHom_apply (IntermediateField.val F) g (q j)).symm
  let σ : F →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hθ).symm
    ⟨θ', (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hθ, h_step_hyp_27092⟩⟩
  have hσ : σ g = θ' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hθ _
  have h1 := congrArg σ core_arithmetic_eq_lem_15176
  rw [map_zero, ← artin_galois_eq_lem_8756 σ, polynomial_rings_eq_lem_1426] at h1
  rw [artin_galois_eq_lem_7180]
  refine Eq.trans ?_ h1
  congr 1
  funext j
  unfold IsMatrixLinearLePred76
  by_cases h2 : j % 2 = 0
  · simp [h2, matrix_linear_nonempty_lem_12]
  · by_cases h3 : j / 2 < core_arithmetic_lt_lem_330 E
    · simp only [h2, h3, ite_true, ite_false]
      rw [← Polynomial.aeval_algHom_apply, hσ]
    · simp [h2, h3]

end ArtinGaloisNs1310
end Arithmetic2.EffectiveForm
