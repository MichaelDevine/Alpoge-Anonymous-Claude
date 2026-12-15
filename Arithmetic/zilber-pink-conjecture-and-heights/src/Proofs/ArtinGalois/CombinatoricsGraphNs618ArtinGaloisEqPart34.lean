module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart93
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1666
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA artinGaloisDef_970 : κ → ℕ} {S : κ → WittSubspaceNs8 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)}
  {V : ∀ α, towerBound → Θ α} {Ps : Finset (CoreArithmeticNs226 L)}

theorem artin_galois_eq_of_inj_lem_40 {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {CoreArithmeticNs428 : ∀ γ, towerBound → C γ} (h : MatrixLinearNs1134 fun o γ => CoreArithmeticNs428 γ o) {f : κ → ι} (hf : Function.Injective f) :
    MatrixLinearNs1134 fun o α => CoreArithmeticNs428 (f α) o := by
  classical
  have h₀ := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h₀
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem artin_galois_prop_lem_1932 (U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps) :
    letI := U.lv.prop_fld_1292; MatrixLinearNs1134 (fun o γ => U.lv.prop_fld_274 γ o) := by
  letI := U.lv.prop_fld_1292
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 U.lv.val_fld_5478

open Classical in
theorem artin_galois_prop_of_inj_lem_2 (U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps) {f : κ → ArtinGaloisStruct538 κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.prop_fld_1292; MatrixLinearNs1134 (fun o α => U.lv.prop_fld_274 (f α) o) := by
  letI := U.lv.prop_fld_1292
  exact artin_galois_eq_of_inj_lem_40 (CoreArithmeticNs428 := fun γ => U.lv.prop_fld_274 γ) (artin_galois_prop_lem_1932 U) hf

open Classical in
theorem disjoint_exists_lem_62 (U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.prop_fld_1292; ∃ W : κ → towerBound → convexMeasureDef_696 w.D ω, MatrixLinearNs1134 (fun o => ((fun γ => U.lv.prop_fld_274 γ o), (fun α => W α o))) := by
  letI := U.lv.prop_fld_1292
  obtain ⟨E, hE, hI⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (κ → convexMeasureDef_696 w.D ω) (artin_galois_prop_lem_1932 U).1
  exact ⟨fun α o => E o α, convex_measure_iff_lem_102.2 ⟨artin_galois_prop_lem_1932 U, hE, hI.symm⟩⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1666
