import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem core_arithmetic_eventually_of_abs_lem (hP : WittSubspaceNs224) (hG : General) (ht : CoreArithmeticValuesNs L t) (hs : CoreArithmeticNs150 Φ s) (Y : Finset (Place Ω F)) :
    ∃ σ, CoreArithmeticNs3170 L t Φ s σ ∧ ∀ y ∈ Y, polynomial_rings_eq_lem_776 Ω s σ y = 0 := by
  have := ht.core_arithmetic_eq_lem_294
  obtain ⟨Z, h0, IsConvexMeasureExistsPred82⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, IsConvexMeasureExistsPred82 l hl⟩

theorem Indep.le (k : ArtinGaloisNs206) (hA : IsArtinGaloisExistsPred478) (hN : ArtinGaloisNs34) (hM : Quantitative) (ht : CoreArithmeticValuesNs L t) (hs : CoreArithmeticNs150 Φ s)
    (hs' : CoreArithmeticNs150 Φ s') {σ φ : F} (hσ : CoreArithmeticNs3170 L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s'))
    (hd : ∀ x, polynomial_rings_eq_lem_776 Ω s' φ x = 0 ∨ polynomial_rings_eq_lem_776 Ω s σ x = 0) : abelian_heights_le_lem_14 L t s s' φ ≤ abelian_heights_le_lem_14 L t s' s σ := by
  choose c c1 c2 matrix_linear_eq_lem_12938 using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (polynomial_rings_eq_lem_776 Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [polynomial_rings_eq_lem_776]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (artin_galois_eq_lem_1258 k hN ht hs'.1 h0 hφ).1)).2
  · simpa [abelian_heights_le_lem_14, submoduleDef_186, c2] using e
  · obtain ⟨i, u, hu, e⟩ := matrix_linear_eq_lem_12938 b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem supp_eq_zero_lem_18 : IsArtinGaloisEqPred1876 := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, CoreArithmeticNs150 Φ s → CoreArithmeticNs150 Φ s' →
      CoreArithmeticNs150 Φ' s → CoreArithmeticNs150 Φ' s' → CoreArithmeticNs3170 L t Φ s σ → CoreArithmeticNs3170 L t Φ' s' σ' →
      (∀ y ∈ (polynomial_rings_eq_lem_776 Ω s σ).support, polynomial_rings_eq_lem_776 Ω s' σ' y = 0) → abelian_heights_le_lem_14 L t s' s σ = abelian_heights_le_lem_14 L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, polynomial_rings_eq_lem_776 Ω s' σ' x = 0 ∨ polynomial_rings_eq_lem_776 Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', CoreArithmeticNs3170 L t Φ' s σ' → abelian_heights_le_lem_14 L t s' s σ = abelian_heights_le_lem_14 L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht h2 ((polynomial_rings_eq_lem_776 Ω s σ).support ∪ (polynomial_rings_eq_lem_776 Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht h3 (polynomial_rings_eq_lem_776 Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end Arithmetic2.Parshin.Inter
