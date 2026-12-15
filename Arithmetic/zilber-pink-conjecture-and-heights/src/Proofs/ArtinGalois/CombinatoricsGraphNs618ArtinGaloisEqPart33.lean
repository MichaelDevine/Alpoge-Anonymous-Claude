module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisCardPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs534
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem artin_galois_eq_lem_3560 {q q' : ℕ} (h : q = q') {A : towerBound → convexMeasureDef_696 w.D q} {B : towerBound → convexMeasureDef_696 w.D q'} (hAB : HEq A B) :
    w.artinGaloisDef_1058 1 A = w.artinGaloisDef_1058 1 B := by
  subst h
  rw [eq_of_heq hAB]

open AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150 in
theorem artin_galois_prop_lem_584 {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers a)
    {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {MatrixLinearNs298 : ℝ} {MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y)}
    (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) {h_step_hyp_47204 : ν → ℕ} [∀ γ, NeZero (h_step_hyp_47204 γ)] (hK' : K.IsArtinGaloisPropPred120 h_step_hyp_47204 a)
    (hQ : ∀ γ, γ ≠ x → h_step_hyp_47204 γ = AlgebraicNumbers γ) {o : ℝ} (Λ' : w.ConvexMeasureNs1988 sc ν h_step_hyp_47204 a o) (X' : ∀ γ, towerBound → convexMeasureDef_696 w.D (h_step_hyp_47204 γ))
    (hX' : ∀ γ, MatrixLinearNs1134 (X' γ)) (h_step_hyp_30444 : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim (w.artinGaloisDef_1058 1 (X' x)) fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) (Λ'.IsConvexMeasureExistsPred2 X') := by
  have hω : w.ArtinGaloisNs846 sc.ω := K.exp_eventually_lem_18.2.2.1.2.1
  have h := CombinatoricsGraphNs232.ArtinGaloisNs2986.tensor_liouville_eq_of_matrix_lem w hω (IsCoreArithmeticExistsPred320 x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.artin_galois_eq_lem_7010 hX')
  obtain ⟨-, -, -, -, -, hUy, h_step_hyp_24086, ha⟩ := h_step_hyp_56438
  have ha' : MatrixLinearNs2022.a = fun i => a ((IsCoreArithmeticExistsPred320 x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (CoreArithmeticNs706 x y ⊕ Unit) => α.elim (w.artinGaloisDef_1058 1 (X' x)) fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) =
      fun β => w.artinGaloisDef_1058 1 (X' ((IsCoreArithmeticExistsPred320 x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inl γ)) = w.artinGaloisDef_1058 1 (X' γ.1)
      rw [h_step_hyp_24086]
      exact (artin_galois_eq_lem_3560 (hQ γ.1 γ.2.1) (h_step_hyp_30444 γ.1 γ.2.1)).symm
    · show w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr ())) = w.artinGaloisDef_1058 1 (X' y)
      rw [hUy]
      exact (artin_galois_eq_lem_3560 (hQ y hxy.symm) (h_step_hyp_30444 y hxy.symm)).symm
  rw [ha', hV]
  exact h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs534
