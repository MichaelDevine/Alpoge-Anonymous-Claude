module
public import Proofs.CoreArithmetic.CurveReductionMatrix60
public import Proofs.MatrixLinear.CurveReductionSubmoduleIffMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {E : F[X][Y]}
  (hE : ArtinGaloisNs1122 x y E) (h_step_hyp_53932 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size E ≤ G^[i] b)
include hG hE h_step_hyp_53932

theorem ArtinGaloisNs1122.submodule_sum_iff_of_card_lem {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, CombinatoricsGraphNs782 F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (coreArithmeticDef_1356 F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := ArtinGaloisNs1122.matrix_prop_lem_60 hG hE h_step_hyp_53932 hι hu
  obtain ⟨z, hzs, hz⟩ := submodule_iff_of_matrix_card_lem hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end Arithmetic2.CurveReduction
