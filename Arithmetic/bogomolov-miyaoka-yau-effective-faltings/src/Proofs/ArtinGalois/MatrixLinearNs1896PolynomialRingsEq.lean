import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs462

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem polynomial_rings_eq_lem_5426 (hl : MatrixLinearNs1578) : Nonempty (Place Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : MatrixLinearNs232 Ω F).prime_spectrum_abs_mem_lem
  have hm : PolynomialRingsNs910 Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : val_iff_lem_160 Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [SchemesCurvesNs8.deg_ne_lem] at hd

theorem submodule_eq_lem_428 (hb : Base) (hl : MatrixLinearNs1578) (E : SchemesCurvesNs8 Ω F)
    (hE : 2 * (genus Ω F : ℤ) ≤ E.deg_ne_lem) :
    ∃ S₀ : Finset F, ArtinGaloisMemNs S₀ ∧ Submodule.span Ω (S₀ : Set F) = matrixDef_200 Ω E ∧
      val_iff_lem_160 Ω S₀ = E := by
  have := hb.1.val_fld_3990 Ω F E
  have hiff := hb.1.val_fld_2362 Ω F
  obtain ⟨P₀⟩ := polynomial_rings_eq_lem_5426 (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (matrixDef_200 Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : matrixDef_200 Ω E) : F) with h_eq_hyp_2056
  have hmem : ∀ s ∈ S₀, s ∈ matrixDef_200 Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have h_mem_hyp_2074 : Submodule.span Ω (S₀ : Set F) = matrixDef_200 Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : matrixDef_200 Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (matrixDef_200 Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.val_fld_6142 Ω F E P₀ hE)
  have hnz : ArtinGaloisMemNs S₀ := by
    have hpos : 0 < Module.finrank Ω (matrixDef_200 Ω E) := by omega
    let i : Fin (Module.finrank Ω (matrixDef_200 Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, h_mem_hyp_2074, ?_⟩
  obtain ⟨h_finrank_le_hyp_46, -, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, h_step_hyp_30152⟩ := (polynomial_rings_le_of_mvpoly_poly_lem_152 P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ matrixDef_200 Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | coeff_ne_zero_of_val_lem
      · rcases (hiff _ s).1 (h_finrank_le_hyp_46 s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, coeff_ne_zero_of_val_lem.symm] using h
    have := hb.1.val_fld_3990 Ω F (E - Finsupp.single P 1)
    have hle : matrixDef_200 Ω E ≤ matrixDef_200 Ω (E - Finsupp.single P 1) := h_mem_hyp_2074 ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.val_fld_6142 Ω F E P hE
    omega

end ArtinGaloisNs462

theorem ArtinGaloisNs462 : IsArtinGaloisEqPred2214 := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := ArtinGaloisNs462.polynomial_rings_eq_lem_5426 (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (val_iff_lem_160 Ω (S j)).deg_ne_lem := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (2 * (genus Ω F : ℤ) + ∑ j, (val_iff_lem_160 Ω (S j)).deg_ne_lem) :
      SchemesCurvesNs8 Ω F) = 2 * (genus Ω F : ℤ) + ∑ j, (val_iff_lem_160 Ω (S j)).deg_ne_lem := polynomial_rings_eq_lem_1690 _ _
  obtain ⟨S₀, hnz, h_mem_hyp_2074, h_step_hyp_42908⟩ := ArtinGaloisNs462.submodule_eq_lem_428 hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [h_step_hyp_42908, h_mem_hyp_2074], (hS j).2, ?_⟩⟩
  rw [h_step_hyp_42908, hE]
  have := Finset.single_le_sum (f := fun j => (val_iff_lem_160 Ω (S j)).deg_ne_lem)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end Arithmetic2.Parshin.MatrixLinearNs1896
