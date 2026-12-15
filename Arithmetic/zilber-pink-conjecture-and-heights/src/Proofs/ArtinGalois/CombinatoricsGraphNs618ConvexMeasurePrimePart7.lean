module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Drop
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CombinatoricsGraphNs232.convex_measure_prop_of_prime_zmod_lem_14 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G)
    {β : L ≃ₐ[ℚ] L} {q₁ : ℕ} [NeZero q₁] (h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q₁)) {Z : towerBound → convexMeasureDef_696 w.D q₁}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {V₂ : towerBound → 𝓞 L} (hV₂ : Loc V₂) {f g : Nat.Primes → ℝ → ℝ≥0}
    (h_step_hyp_26500 : ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)))
    (hst : ConvexMeasureShapesNs ω S 1 (fun P => Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → towerBound → ZMod ((P : ℕ) ^ 1)),
      w.CombinatoricsGraphNs150 P 1 (tau_2 S) (Sum.elim E E') (Sum.elim (fun _ => w.artinGaloisDef_1058 β Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => w.artinGaloisDef_1058 β Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.ConvexMeasureNs1088 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
      (Sum.elim (fun _ => w.artinGaloisDef_1058 β Z) (fun _ => V₂)) B e) :
    w.ConvexMeasureNs74 ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)) β (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_card_le_hyp_42 : MatrixLinearNs1134 fun o (_ : Unit) => Z o := convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 (Equiv.funUnique Unit (convexMeasureDef_696 w.D q₁)).symm
  have core_arithmetic_prop_lem_2528 : w.ArtinGaloisNs2378 ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)) (fun _ => w.artinGaloisDef_1058 β Z) :=
    AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_3100 w hS hreg.2.1 h_step_hyp_26500 h_eq_hyp_5914 (X := fun _ => Z) h_card_le_hyp_42
  have h_step_hyp_48912 : Loc (w.artinGaloisDef_1058 β Z) := IsConvexMeasureExistsPred82.1.convex_measure_eq_lem_7476 fun ω ω' e => by simp [CombinatoricsGraphNs232.artinGaloisDef_1058, e]
  have matrix_linear_eq_lem_4026 : w.ArtinGaloisNs2378 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
      (Sum.elim (fun _ => w.artinGaloisDef_1058 β Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact h_step_hyp_48912
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by
    nlinarith [hreg.1.2.1, hreg.1.1, pow_pos (by linarith [hreg.1.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg matrix_linear_eq_lem_4026 core_arithmetic_prop_lem_2528 hind (by linarith) (by linarith)
  exact CombinatoricsGraphNs232.artin_galois_prop_of_prime_lem_20 h_step_hyp_26500 hreg.2.1 (X := fun _ => Z) h_card_le_hyp_42 h1

end AnalyticZeroFree.Field.Quantitative
