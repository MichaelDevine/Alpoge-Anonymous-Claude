import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom14
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs3005
open MvPolynomial V.aux_sym_956 AuxNs5782

def aux_sym_8060 (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem aux_sym_168 (E : List AuxNs44) (x y : ℕ → ℂ) (hy : ∀ c ∈ E, c.val (aux_sym_4646 x y) = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)) :
    ∃ θ : ℂ, IsIntegral (IntermediateField.adjoin ℚ (Set.range x)) θ ∧
      ∃ q : ℕ → Polynomial (IntermediateField.adjoin ℚ (Set.range x)), ∀ θ' : ℂ,
        Polynomial.aeval θ' (minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ) = 0 →
          ∀ c ∈ E, c.val (aux_sym_4646 x fun i => if i < aux_sym_4440 E then Polynomial.aeval θ' (q i) else 0) = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let S : Set ℂ := Set.range fun i : Fin (aux_sym_4440 E) => y i
  have hint : ∀ s ∈ S, IsIntegral K s := by
    rintro _ ⟨i, rfl⟩
    exact (halg i).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K S) := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K S)
  have h_step_12877 : IsIntegral K α := IsIntegral.of_finite K α
  have hθ : IsIntegral K (α : ℂ) := h_step_12877.map (IntermediateField.val _)
  have hq : ∀ i, ∃ q : Polynomial K, i < aux_sym_4440 E → Polynomial.aeval (α : ℂ) q = y i := by
    intro i
    by_cases hi : i < aux_sym_4440 E
    · have hmem : (⟨y i, IntermediateField.subset_adjoin K S ⟨⟨i, hi⟩, rfl⟩⟩ : IntermediateField.adjoin K S) ∈
          (Algebra.adjoin K {α} : Subalgebra K (IntermediateField.adjoin K S)) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_12877.isAlgebraic, hα]
        exact Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨q, hq⟩ := hmem
      refine ⟨q, fun _ => ?_⟩
      have h1 : ((Polynomial.aeval α q : IntermediateField.adjoin K S) : ℂ) = y i := congrArg Subtype.val hq
      rw [← h1]
      exact Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin K S)) α q
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨α, hθ, q, fun θ' h_step_23956 c hc => ?_⟩
  let F := IntermediateField.adjoin K {(α : ℂ)}
  let g : F := IntermediateField.AdjoinSimple.gen K (α : ℂ)
  let v : ℕ → F := aux_sym_4537 (fun j => algebraMap K F (aux_sym_8060 x j)) fun i => if i < aux_sym_4440 E then Polynomial.aeval g (q i) else 0
  have aux_sym_6589 : c.val v = 0 := by
    apply Subtype.ext
    have e := aux_eq_lem_13763 (IntermediateField.val F) v c
    simp only [IntermediateField.coe_val] at e
    rw [ZeroMemClass.coe_zero, ← e, aux_eq_lem_3434, ← hy c hc, aux_lem_23003]
    refine eq_of_list_lem_69 E hc _ _ _ fun j hj => ?_
    · simp only [hj, ite_true]
      rw [← hq j hj]
      exact (Polynomial.aeval_algHom_apply (IntermediateField.val F) g (q j)).symm
  let σ : F →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hθ).symm
    ⟨θ', (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hθ, h_step_23956⟩⟩
  have hσ : σ g = θ' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hθ _
  have h1 := congrArg σ aux_sym_6589
  rw [map_zero, ← aux_eq_lem_13763 σ, aux_eq_lem_3434] at h1
  rw [aux_lem_23003]
  refine Eq.trans ?_ h1
  congr 1
  funext j
  unfold aux_sym_4537
  by_cases h2 : j % 2 = 0
  · simp [h2, aux_sym_8060]
  · by_cases h3 : j / 2 < aux_sym_4440 E
    · simp only [h2, h3, ite_true, ite_false]
      rw [← Polynomial.aeval_algHom_apply, hσ]
    · simp [h2, h3]

end AuxNs3005
end aux_sym_5167.aux_sym_7037
