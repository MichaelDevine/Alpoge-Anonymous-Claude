import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F
open MvPolynomial

private theorem polynomial_rings_subset_lem_72 (S : Set ℂ) (hS : S.Countable) :
    ∃ K' : Subfield ℂ, IsAlgClosed K' ∧ (K' : Set ℂ).Countable ∧ S ⊆ K' := by
  let L := Subfield.closure S
  refine ⟨(algebraicClosure L ℂ).toSubfield, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (R := L) (K := algebraicClosure L ℂ)
  · have hL : Countable L := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max S).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype) le_rfl)
    have hA : Countable {x : ℂ // IsAlgebraic L x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebraic.cardinalMk_le_max L ℂ).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hL) le_rfl)
    have h_closed_hyp_32 : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [h_closed_hyp_32]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem polynomial_rings_subset_lem_64 {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    IsMvpolyPolyCoeffExistsPred32 θ K₁ ⊆ IsMvpolyPolyCoeffExistsPred32 θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end MatrixLinearNs2372.F

theorem MatrixLinearNs2372.F.mvpoly_poly_eq_lem_1022 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.ArtinGaloisNs2836 := by
  open MatrixLinearNs2372.F MvPolynomial in
  intro hN1 _ _ h_le_hyp_3118 hP2 h_eq_hyp_1636 A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS K hKc h_le_hyp_14488 V hV p hp h_step_hyp_51478 c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, h_tot_deg_le_hyp_12, mvpoly_poly_submodule_exists_lem_6⟩
  have h_eq_hyp_6980 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', h_step_hyp_12278, h_compact_hyp_18, hsub⟩ := MatrixLinearNs2372.F.polynomial_rings_subset_lem_72
    ((K : Set ℂ) ∪ Set.range (linear_recurrence_le_lem θ c₀ p ∘ j)) (h_eq_hyp_6980.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨h_step_hyp_52980, -⟩ := h_le_hyp_3118 A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (polynomial_rings_iff_lem_218 θ) h_step_hyp_52980
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, h_step_hyp_50860, -⟩ := h_eq_hyp_1636 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS
  have hQb : IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers X := (hS.sub X hS.top).2
  obtain ⟨p', h_mem_hyp_8, h_step_hyp_50406⟩ := hgen W (K' : Set ℂ) hW h_compact_hyp_18
  have h_mem_hyp_4232 : p ∈ core_arithmetic_eq_lem_236 X θ (K' : Set ℂ) p' := h_step_hyp_50406 hpW
  have h_mem_hyp_2056 : p' ∈ X := (h_step_hyp_50406 h_mem_hyp_8).1
  have h_step_hyp_42924 : θ p' c₀ ≠ 0 := by
    intro h0
    have sumDef_264 : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ IsMvpolyPolyCoeffExistsPred32 θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using h_mem_hyp_4232.2 _ sumDef_264 (by simpa using h0)
  have log_height_finrank_le_lem_62 : ∀ i, linear_recurrence_le_lem θ c₀ p' (j i) = linear_recurrence_le_lem θ c₀ p (j i) := by
    intro i
    have h := (hWV h_mem_hyp_8).2 i
    simp only [linear_recurrence_le_lem] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' h_step_hyp_12278 p' h_mem_hyp_2056).2 c₀ h_step_hyp_42924).2 (dim X (polynomial_rings_iff_lem_218 θ) W) |>.mp
    (hmono W _ h_step_hyp_50406)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact log_height_finrank_le_lem_62 i
  have hrange : Set.range (linear_recurrence_le_lem θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (log_height_finrank_le_lem_62 i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have matrix_eq_zero_lem_168 : AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K h_le_hyp_14488 p' h_mem_hyp_2056).2 c₀ h_step_hyp_42924).2 _ |>.mpr ⟨_, matrix_eq_zero_lem_168⟩
  have hpp' : core_arithmetic_eq_lem_236 X θ K p ⊆ core_arithmetic_eq_lem_236 X θ K p' := by
    rintro τ ⟨h_step_hyp_56442, hτ⟩
    exact ⟨h_step_hyp_56442, fun f hf h_finite_hyp_176 => hτ f hf (h_mem_hyp_4232.2 f (MatrixLinearNs2372.F.polynomial_rings_subset_lem_64 θ hKK' hf) h_finite_hyp_176)⟩
  have hss : core_arithmetic_eq_lem_236 X θ K p ⊂ core_arithmetic_eq_lem_236 X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have h_subset_hyp_150 : core_arithmetic_eq_lem_236 X θ K p' ⊆ V := by
    obtain ⟨T, hT, h_step_hyp_53082⟩ := hV
    have h_mem_hyp_964 : p' ∈ V := (hWV h_mem_hyp_8).1
    rw [h_step_hyp_53082] at h_mem_hyp_964 ⊢
    rintro τ ⟨h_step_hyp_56442, hτ⟩
    exact ⟨h_step_hyp_56442, fun f hf => hτ f (hT hf) (h_mem_hyp_964.2 f hf)⟩
  have hlt := h_step_hyp_51478.2.2 _ (hloc hQb K h_le_hyp_14488 p' h_mem_hyp_2056).1 hss h_subset_hyp_150
  have hd := (h_step_hyp_50860 K h_le_hyp_14488 p hp).2 (core_arithmetic_eq_lem_236 X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (h_step_hyp_50860 K h_le_hyp_14488 p' h_mem_hyp_2056).2 (core_arithmetic_eq_lem_236 X θ K p') ⟨h_mem_hyp_2056, fun _ _ h => h⟩ subset_rfl
  have hj := mvpoly_poly_submodule_exists_lem_6 p' h_mem_hyp_8
  omega
