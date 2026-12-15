import Proofs.ArtinGalois.FieldArtinGalois324
import Proofs.ArtinGalois.FieldArtinGaloisEqPart3
import Proofs.ArtinGalois.FieldMvpolyPolyCoeff

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

theorem core_arithmetic_eq_lem_21622 : IsArtinGaloisEqPred904 := by
  intro c pl gp ge polynomial_rings_eq_lem_3886 matrixLinearDef_510 ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.ArtinGaloisNs134 j Φ τ j' := hE
  have := (polynomial_rings_eq_lem_3886 F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.genus.1 hj.1
  obtain ⟨h_eq_hyp_8490, h2', -⟩ := gp _ _ g j' D.genus.2 hj'
  have hA := artin_galois_prop_lem_324 hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.core_arithmetic_eq_lem_24118.val_fld_5536 F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, IsArtinGaloisExistsPred56 j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.genus.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.mvpoly_poly_coeff_eq_zero_lem_16 c pl gp polynomial_rings_eq_lem_3886 matrixLinearDef_510 hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.artin_galois_ne_zero_lem_280 polynomial_rings_eq_lem_3886 hf
  refine ⟨C₀, μ, Φ, h₀, artin_galois_eq_of_surj_lem_14 (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (regularOff j)).toRingEquiv
  · have core_arithmetic_eq_lem_15176 := ((c.core_arithmetic_eq_lem_24118.val_fld_5560 _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.core_arithmetic_eq_lem_24118.val_fld_5536 D.κ g _).2 _ core_arithmetic_eq_lem_15176 rfl
    rwa [abs_ne_lem_4 (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ h_eq_hyp_8490]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.matrix_linear_mem_of_mvpoly_poly_lem polynomial_rings_eq_lem_3886 hτ hf e

end Arithmetic2.MilnorWood.Field
