import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

namespace aux_sym_9078.F
open MvPolynomial

private theorem subfield_complex_subset_lem (S : Set ℂ) (hS : S.Countable) :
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
    have h_step_10179 : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [h_step_10179]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem subset_of_complex_lem_6 {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    mvpolyComplexCoeffDef_14 θ K₁ ⊆ mvpolyComplexCoeffDef_14 θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_12784 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_9809 := by
  open aux_sym_9078.F MvPolynomial in
  intro hN1 _ _ h_step_11496 hP2 h_step_9506 A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS K hKc h_step_52409 V hV p hp h_step_45595 c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, h_step_9116, aux_sym_2720⟩
  have h_step_40018 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', h_step_10821, h_step_40701, hsub⟩ := aux_sym_9078.F.subfield_complex_subset_lem
    ((K : Set ℂ) ∪ Set.range (aux_sym_138 θ c₀ p ∘ j)) (h_step_40018.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨h_step_46910, -⟩ := h_step_11496 A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (aux_sym_4243 θ) h_step_46910
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, h_step_45035, -⟩ := h_step_9506 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS
  have hQb : mvpolyComplexCoeffDef_7 θ aux_sym_4014 X := (hS.sub X hS.top).2
  obtain ⟨p', h_step_145, h_step_44610⟩ := hgen W (K' : Set ℂ) hW h_step_40701
  have h_step_54551 : p ∈ aux_decl_367 X θ (K' : Set ℂ) p' := h_step_44610 hpW
  have h_step_26487 : p' ∈ X := (h_step_44610 h_step_145).1
  have h_step_37913 : θ p' c₀ ≠ 0 := by
    intro h0
    have aux_sym_4336 : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ mvpolyComplexCoeffDef_14 θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using h_step_54551.2 _ aux_sym_4336 (by simpa using h0)
  have aux_sym_8683 : ∀ i, aux_sym_138 θ c₀ p' (j i) = aux_sym_138 θ c₀ p (j i) := by
    intro i
    have h := (hWV h_step_145).2 i
    simp only [aux_sym_138] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' h_step_10821 p' h_step_26487).2 c₀ h_step_37913).2 (dim X (aux_sym_4243 θ) W) |>.mp
    (hmono W _ h_step_44610)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (aux_sym_138 θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact aux_sym_8683 i
  have hrange : Set.range (aux_sym_138 θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (aux_sym_8683 i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have aux_sym_5952 : AlgebraicIndependent K (aux_sym_138 θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K h_step_52409 p' h_step_26487).2 c₀ h_step_37913).2 _ |>.mpr ⟨_, aux_sym_5952⟩
  have hpp' : aux_decl_367 X θ K p ⊆ aux_decl_367 X θ K p' := by
    rintro τ ⟨h_step_49954, hτ⟩
    exact ⟨h_step_49954, fun f hf h_step_42272 => hτ f hf (h_step_54551.2 f (aux_sym_9078.F.subset_of_complex_lem_6 θ hKK' hf) h_step_42272)⟩
  have hss : aux_decl_367 X θ K p ⊂ aux_decl_367 X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have h_step_30044 : aux_decl_367 X θ K p' ⊆ V := by
    obtain ⟨T, hT, h_step_46993⟩ := hV
    have h_step_11921 : p' ∈ V := (hWV h_step_145).1
    rw [h_step_46993] at h_step_11921 ⊢
    rintro τ ⟨h_step_49954, hτ⟩
    exact ⟨h_step_49954, fun f hf => hτ f (hT hf) (h_step_11921.2 f hf)⟩
  have hlt := h_step_45595.2.2 _ (hloc hQb K h_step_52409 p' h_step_26487).1 hss h_step_30044
  have hd := (h_step_45035 K h_step_52409 p hp).2 (aux_decl_367 X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (h_step_45035 K h_step_52409 p' h_step_26487).2 (aux_decl_367 X θ K p') ⟨h_step_26487, fun _ _ h => h⟩ subset_rfl
  have hj := aux_sym_2720 p' h_step_145
  omega
