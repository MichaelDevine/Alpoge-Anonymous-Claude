import Proofs.ArtinGalois.FieldSubmodule24
import Proofs.ArtinGalois.FieldArtinGaloisNs134

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem MatrixLinearNs112.ArtinGaloisNs134.mvpoly_poly_coeff_eq_zero_lem_16 {D : MatrixLinearNs112 F K g} {j : K →ₐ[F] F⸨X⸩} {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩}
    {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩} (hE : D.ArtinGaloisNs134 j Φ τ j') (c : ConvexMeasureNs20) (pl : WittSubspaceNs188) (gp : IsArtinGaloisExistsPred10)
    (polynomial_rings_eq_lem_3886 : Regular2) (matrixLinearDef_510 : PolynomialRingsNs18) (hΦ : IsCoeffEqZeroPred6 μ Φ) (hτ : Function.Surjective τ) (hj : ∃ t, (j t).order = 1)
    (hj' : ∃ t, (j' t).order = 1) {d : ℕ} (hd : 2 * g ≤ d) : ∃ y ∈ (regularOff j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩),
      CoreArithmeticEchelonNs2 d y ∧ ConvexMeasureNs78 (algebraMap D.O F).range y := by
  have := (polynomial_rings_eq_lem_3886 F K g D).1
  have hP := (pl F K g j D.genus.1 hj).1
  obtain ⟨hf, e, -⟩ := finrank_exists_lem_50 c j hP (gp F K g j D.genus.1 hj).1 hd
  obtain ⟨_, e', z, hz, hm⟩ :=
    finrank_exists_lem_50 c j' (pl _ _ g j' D.genus.2 hj').1 (gp _ _ g j' D.genus.2 hj').1 hd
  obtain ⟨W, hW, hdim⟩ := matrixLinearDef_510 F K g D _ hf
  have low : ∀ {f : D.V} {y : D.O⸨X⸩}, f.1 ∈ submoduleDef_24 j d → y.map D.O.subtype = Φ (j f.1) →
      ∀ n < -(d : ℤ), y.coeff n = 0 := fun hf hy n hn =>
    Subtype.ext ((congrArg (HahnSeries.coeff · n) hy).trans ((hΦ _ _ hf.2).1 n hn))
  have key : W = submoduleDef_24 j' d := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h, y, hy, hy'⟩ := hE f hf.1
    exact ⟨h, fun n hn => by rw [← hy', HahnSeries.map_coeff, low hf hy n hn, map_zero]⟩
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hz)
  obtain ⟨-, y, hy, hy'⟩ := hE f hf.1
  obtain ⟨b, hb⟩ := ((artin_galois_iff_of_surj_lem hτ (y.coeff (-(d : ℤ)))).1 (by
    rw [← HahnSeries.map_coeff, hy', hm.1]; exact one_ne_zero)).exists_left_inv
  have co : ∀ n, (algebraMap F F⸨X⸩ b * Φ (j f.1)).coeff n = (b * y.coeff n : D.O) := fun n => by
    simp [← hy, LaurentSeries.algebraMap_apply]
  exact ⟨algebraMap F F⸨X⸩ b * Φ (j f.1), mul_mem (Subalgebra.algebraMap_mem _ _)
    ⟨_, (hP _).2 ⟨f, hf.1, rfl⟩, rfl⟩, ⟨by rw [co, hb]; rfl,
    fun n hn => by rw [co, low hf hy n hn, mul_zero]; rfl⟩, fun n => ⟨b * y.coeff n, (co n).symm⟩⟩

end Arithmetic2.MilnorWood.Field
