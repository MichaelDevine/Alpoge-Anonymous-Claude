module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial GeneratedCotangent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def PolynomialRingsNs1216.mvpolyPolyDef_616 (ω : PolynomialRingsNs1216 ρ) :
    ArtinGaloisHelpersNs4 fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  val_ne_lem_10 _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem PolynomialRingsNs1504.mvpolyPolyDef_616 {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : PolynomialRingsNs1216 ρ}
    (h : PolynomialRingsNs1504 g θ ρ ω) : GeneratedCotangent.PolynomialRingsNs1504 g θ _ ω.mvpolyPolyDef_616 := by
  obtain ⟨h1, h2, -, h4, h5, core_arithmetic_eq_lem_23628, -, h_dvd_hyp_98⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, core_arithmetic_eq_lem_23628, fun _ => ⟨1, Arithmetic2.V.EffectiveForm.mvpoly_poly_eq_lem_34 g, map_one _⟩, h_dvd_hyp_98⟩
  simp only [Fintype.card_unit]
  omega

def polynomialRingsDef_450 (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (EffectiveForm.coreArithmeticDef_2228 G m + 1)

end Corollaries.LogCotangent
