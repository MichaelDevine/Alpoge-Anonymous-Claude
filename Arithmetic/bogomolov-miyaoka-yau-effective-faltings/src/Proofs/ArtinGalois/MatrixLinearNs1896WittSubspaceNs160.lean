import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem WittSubspaceNs160 : IsWittSubspaceEqPred878 := by
  intro h_step_hyp_26658 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_step_hyp_9172 A A' h_le_hyp_2876
  have := hx.closed
  let Q' : Submodule K (W ⧸ A) := A'.map A.mkQ
  let b := Module.finBasis K Q'
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap)
  let π : W →ₗ[K] (Fin (finrank K Q') → K) := g ∘ₗ A.mkQ
  have hπ : ∀ v (core_arithmetic_eq_lem_15176 : v ∈ A'), π v = b.equivFun ⟨A.mkQ v, Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176⟩ := fun v core_arithmetic_eq_lem_15176 => by
    have := LinearMap.congr_fun hg ⟨A.mkQ v, Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176⟩
    simpa [π] using this
  have det_exists_lem_30 : A' ⊓ LinearMap.ker π = A := by
    apply le_antisymm
    · intro v core_arithmetic_eq_lem_15176
      have h0 := LinearMap.mem_ker.mp core_arithmetic_eq_lem_15176.2
      rw [hπ v core_arithmetic_eq_lem_15176.1] at h0
      have h1 : (⟨A.mkQ v, Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176.1⟩ : Q') = 0 :=
        b.equivFun.injective (by rw [h0, map_zero])
      have h2 := congrArg Subtype.val h1
      simpa [Submodule.Quotient.mk_eq_zero] using h2
    · intro v core_arithmetic_eq_lem_15176
      refine ⟨h_le_hyp_2876 core_arithmetic_eq_lem_15176, LinearMap.mem_ker.mpr ?_⟩
      simp [π, (Submodule.Quotient.mk_eq_zero A).mpr core_arithmetic_eq_lem_15176]
  have hsurj : ∀ y, ∃ v ∈ A', π v = y := fun y => by
    obtain ⟨v, core_arithmetic_eq_lem_15176, hv'⟩ := Submodule.mem_map.mp (b.equivFun.symm y).2
    refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [hπ v core_arithmetic_eq_lem_15176]
    have : (⟨A.mkQ v, Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176⟩ : Q') = b.equivFun.symm y := Subtype.ext hv'
    rw [this, LinearEquiv.apply_symm_apply]
  have htop : A'.map π = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hsurj y
    exact Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176
  let j : Submodule K (Fin (finrank K Q') → K) → Submodule K W := fun C => A' ⊓ C.comap π
  have h_step_hyp_39076 : ∀ C, (j C).map π = C := fun C => by
    apply le_antisymm
    · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact core_arithmetic_eq_lem_15176.2
    · intro y hy
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hsurj y
      exact Submodule.mem_map_of_mem ⟨core_arithmetic_eq_lem_15176, hy⟩
  have h_le_hyp_9166 : ∀ C, A' ⊓ LinearMap.ker π ≤ j C := fun C v core_arithmetic_eq_lem_15176 =>
    ⟨core_arithmetic_eq_lem_15176.1, show π v ∈ C by rw [LinearMap.mem_ker.mp core_arithmetic_eq_lem_15176.2]; exact C.zero_mem⟩
  have h_coeff_ne_zero_hyp_6 : ∀ C, A ≤ j C := fun C v core_arithmetic_eq_lem_15176 => h_le_hyp_9166 C (det_exists_lem_30.symm ▸ core_arithmetic_eq_lem_15176)
  have h_mem_hyp_3722 : ∀ C, ∀ w ∈ A', j (C ⊔ K ∙ π w) = j C ⊔ K ∙ w := fun C w hw => by
    apply le_antisymm
    · intro v core_arithmetic_eq_lem_15176
      have hv' : π v ∈ C ⊔ K ∙ π w := core_arithmetic_eq_lem_15176.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine Submodule.mem_sup.mpr ⟨v - a • w, ⟨A'.sub_mem core_arithmetic_eq_lem_15176.1 (A'.smul_mem a hw), ?_⟩, a • w,
        Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, by abel⟩
      show π (v - a • w) ∈ C
      rw [map_sub, map_smul, ← hyz]
      simpa using hy
    · refine sup_le (inf_le_inf_left _ (Submodule.comap_mono le_sup_left)) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hw, (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _) : π w ∈ C ⊔ K ∙ π w)⟩
  have h_finrank_hyp_18 : ∀ C, finrank K (j C) = finrank K A + finrank K C := fun C => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (j C))
    rw [LinearMap.range_domRestrict, h_step_hyp_39076] at h1
    have h3 : j C ⊓ LinearMap.ker π = A := by
      apply le_antisymm
      · intro v core_arithmetic_eq_lem_15176
        rw [← det_exists_lem_30]
        exact ⟨core_arithmetic_eq_lem_15176.1.1, core_arithmetic_eq_lem_15176.2⟩
      · intro v core_arithmetic_eq_lem_15176
        exact ⟨h_coeff_ne_zero_hyp_6 C core_arithmetic_eq_lem_15176, (det_exists_lem_30.symm ▸ core_arithmetic_eq_lem_15176 : v ∈ A' ⊓ LinearMap.ker π).2⟩
    have h2 : finrank K (LinearMap.ker (π.domRestrict (j C))) = finrank K A := by
      rw [LinearMap.ker_domRestrict]
      have e := (Submodule.equivMapOfInjective (j C).subtype Subtype.val_injective
        ((LinearMap.ker π).comap (j C).subtype)).finrank_eq
      rw [Submodule.map_comap_subtype, h3] at e
      exact e
    omega
  have hj0 : j ⊥ = A := by
    simp only [j, Submodule.comap_bot]
    exact det_exists_lem_30
  obtain ⟨G', E, hG', core_arithmetic_exists_lem_630⟩ := h_step_hyp_26658 L Ω K t x ht hx W (Fin (finrank K Q') → K) G A' π
  refine ⟨finrank K Q', G', D + E, j, ⟨by rw [hG' h_step_hyp_9172.span, htop], ⟨by rw [hj0, sub_self], by rw [hj0, sub_self]⟩,
    fun C w' M' hst => ?_⟩, by simp [j], fun C => ⟨h_coeff_ne_zero_hyp_6 C, inf_le_left, h_finrank_hyp_18 C⟩⟩
  obtain ⟨w, hw, rfl⟩ := hsurj w'
  have h := (core_arithmetic_exists_lem_630 (j C) w hw (M' - E) (h_le_hyp_9166 C) inf_le_left).mpr (by rw [h_step_hyp_39076, sub_add_cancel]; exact hst)
  have h' := h_step_hyp_9172.step _ _ _ h
  rw [h_mem_hyp_3722 C w hw]
  have e1 : c (j C ⊔ K ∙ w) - c A - (c (j C) - c A) = c (j C ⊔ K ∙ w) - c (j C) := by abel
  have e2 : M' - (D + E) = M' - E - D := by abel
  rw [e1, e2]
  exact ⟨h'.1, by linarith [h'.2]⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
