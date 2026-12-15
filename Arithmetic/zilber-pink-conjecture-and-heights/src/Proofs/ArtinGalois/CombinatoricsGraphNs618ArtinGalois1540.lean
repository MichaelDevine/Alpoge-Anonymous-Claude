module

public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNe
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1678
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1540 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) (α : κ) :
    card_abs_prod_le_lem (fun o => artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α)) o ≠ artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) ≤ sc.τ / 4 := by
  have hc : IsArtinGaloisPropPred70 w X pos W (pos α) = w.zmodDef_188 1 (X (pos α)) (w.artinGaloisDef_1058 1 (W α)) := by
    unfold IsArtinGaloisPropPred70
    split_ifs with h
    · rw [show h.choose = α from hG.inj h.choose_spec]
    · exact absurd ⟨α, rfl⟩ h
  have h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X (pos α)) (W α)) := by
    let f : ((∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) × (κ → convexMeasureDef_696 w.D ω)) →+ convexMeasureDef_696 w.D (AlgebraicNumbers (pos α)) × convexMeasureDef_696 w.D ω :=
      ((Pi.evalAddMonoidHom (fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos α)).comp (AddMonoidHom.fst _ _)).prod
        ((Pi.evalAddMonoidHom (fun _ : κ => convexMeasureDef_696 w.D ω) α).comp (AddMonoidHom.snd _ _))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      refine ⟨(Function.update 0 (pos α) x, Function.update 0 α y), ?_⟩
      simp [f]
    exact MatrixLinearNs1134.comp hG.val_fld_4476 (convex_measure_prop_of_surj_lem_8 f hf)
  have core_arithmetic_eq_lem_15176 := ArtinGaloisNs2788.card_ne_lem_22 w h_le_hyp_4652 1
  simp only [Int.cast_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one] at core_arithmetic_eq_lem_15176
  have hQ : (0 : ℝ) < AlgebraicNumbers (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (Fintype.card w.D : ℝ) * ω / AlgebraicNumbers (pos α) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hQ]
    have := hG.side α
    linarith only [this]
  refine le_trans ?_ (core_arithmetic_eq_lem_15176.trans hb)
  unfold card_abs_prod_le_lem
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro he
  apply ho
  simp only [artinGaloisDef_854, hc, he, map_add]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1678
