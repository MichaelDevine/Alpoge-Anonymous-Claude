module
public import Proofs.ConvexMeasure.ConvexMeasureNs1160Zmod196
import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1160

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private def convexMeasureDef_552 (G : Type) (κ m : ℕ) : G × MatrixLinearNs1586 κ m ≃ ZmodStruct6 G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def zmodDef_60 (G : Type) (κ m N₁ : ℕ) : (ZmodStruct6 G κ m → ZMod N₁) ≃ (G → MatrixLinearNs1586 κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem convex_measure_eq_lem_1508 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : ConvexMeasureNs1988 w Γ) (A : towerBound → G → Γ) (hA : MatrixLinearNs1134 A) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 lam id u).Y A =
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 lam) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => u)).Y A := by
  set Z : G → towerBound → Γ := fun g o => A o g with h_step_hyp_32496
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : towerBound => ()) := ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 h_step_hyp_26658.1)
  have hC : ∀ g, ConvexMeasureConeNs22 (absDef_476 w.A (Z g)) := fun g => core_arithmetic_mem_lem_642 w.A (Z g)
  have hN : ∀ g, ∀ y ∈ absDef_476 w.A (Z g), ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (Z g) y := fun g y hy => ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ absDef_476 w.A (Z g) := fun g => ⟨u.fix _ (IsConvexMeasureExistsPred82 g), u.mean _ (IsConvexMeasureExistsPred82 g)⟩
  have hp : ∀ g, (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) lam).Y (Z g) ∈ absDef_476 w.A (Z g) := fun g =>
    ⟨(ConvexMeasureNs1988.coreArithmeticDef_2316 lam).fix _ (IsConvexMeasureExistsPred82 g), (ConvexMeasureNs1988.coreArithmeticDef_2316 lam).mean _ (IsConvexMeasureExistsPred82 g)⟩
  have hr := (sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) h_step_hyp_26658 hI hC hN hu hp (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)
    (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)).2.2.2
  have hF : core_arithmetic_prop_lem_1546 Finset.univ (fun g => lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z g)) =
      lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω g => Z g ω) := by
    rw [← zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_26658 h_step_hyp_26658.1, AnalyticZeroFree.coreArithmeticDef_1216, AnalyticZeroFree.convex_measure_eq_lem_336]
    simp only [Pi.one_apply, one_smul]
  show (core_arithmetic_prop_lem_1546 Finset.univ fun g => u.Y (Z g) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (Z g o)) =
    lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun g => u.Y (Z g)
  have hr' : (core_arithmetic_prop_lem_1546 Finset.univ fun g => u.Y (Z g) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (Z g o)) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun g => u.Y (Z g)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun g => lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z g)) :=
    hr.symm
  rw [hr', hF, convex_measure_eq_lem_5090]

private theorem convex_measure_eq_of_zmod_lem_638 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : ZmodStruct6 G κ m → ConvexMeasureNs1988 w (ZMod N₁)) (a : ℝ≥0) (X : towerBound → ZmodStruct6 G κ m → ZMod N₁) (hX : MatrixLinearNs1134 X) :
    (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_60 G κ m N₁) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun g : G => ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : MatrixLinearNs1586 κ m => y ((g, β.1), β.2)))).Y X =
      (ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 y)).Y X := by
  set V : ZmodStruct6 G κ m → towerBound → ZMod N₁ := fun α o => X o α with h_step_hyp_56340
  obtain ⟨hV, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) h_step_hyp_26658 (x := fun α => (y α).Y (V α))
    (fun α => ⟨convex_measure_eq_lem_3976 ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (core_arithmetic_prop_lem_1546 Finset.univ fun g => a • core_arithmetic_prop_lem_1546 Finset.univ fun β : MatrixLinearNs1586 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • core_arithmetic_prop_lem_1546 Finset.univ fun α => (y α).Y (V α)
  have e1 : core_arithmetic_prop_lem_1546 Finset.univ (fun α => (y α).Y (V α)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun g : G => core_arithmetic_prop_lem_1546 Finset.univ fun β : MatrixLinearNs1586 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.core_arithmetic_eq_lem_23568 (convexMeasureDef_552 G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(convexMeasureDef_552 G κ m).symm α, (convexMeasureDef_552 G κ m).apply_symm_apply α⟩ hα)]
    exact hK.core_arithmetic_eq_lem_576 (fun q => hmem _)
  rw [e1, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]

theorem convex_measure_prop_of_zmod_lem_24 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (u : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N))
    (y : ZmodStruct6 G κ m → ConvexMeasureNs1988 w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) u
      (ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : MatrixLinearNs1586 κ m => y ((g, β.1), β.2))) δ) :
    Le (zmodDef_196 𝓔 N N₁) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 lam id u)
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 lam) (ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := PolynomialRingsNs52.sqrt_sum_eq_lem (act := fun _ : G => zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : MatrixLinearNs1586 κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := PolynomialRingsNs52.convex_measure_eq_lem_6596 hpi (PolynomialRingsNs52.convex_measure_eq_lem_4216 (zmodDef_60 G κ m N₁))
  have hc : Le (zmodDef_196 𝓔 N N₁) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => u)
      (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_60 G κ m N₁) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun g : G => ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : MatrixLinearNs1586 κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_60 G κ m N₁) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun g : G => ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : MatrixLinearNs1586 κ m => y ((g, β.1), β.2))))
      (ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.coreArithmeticDef_34 y)) 0 := fun X hX => by rw [convex_measure_eq_of_zmod_lem_638 y a X hX, dist_self]
  have hc' := PolynomialRingsNs52.convex_measure_prop_lem_1752 hc hn
  have hb : ∀ d, Function.Bijective fun x => zmodDef_196 𝓔 N N₁ x d := hc.1
  have hp := PolynomialRingsNs52.convex_measure_prop_of_inj_bij_lem (w := w) hb lam id id (fun d x => zmodDef_196 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (zmodDef_196 𝓔 N N₁) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := G → MatrixLinearNs2330 𝓔 N) lam)
      (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := ZmodStruct6 G κ m → ZMod N₁) lam) 0 := by
    rw [ConvexMeasureNs1096.convex_measure_eq_lem_3066 lam, ConvexMeasureNs1096.convex_measure_eq_lem_3066 lam]
    exact hp
  have ha := PolynomialRingsNs52.core_arithmetic_le_lem_86 hp' hc'
  have hn2 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 lam) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => u))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 lam id u) 0 := fun A hA => by rw [convex_measure_eq_lem_1508 lam u A hA, dist_self]
  have hl := PolynomialRingsNs52.convex_measure_prop_lem_472 ha hn2
  refine ⟨hl.1, fun A X h_log_hyp_334 => ?_⟩
  have hd := hl.2 A X h_log_hyp_334
  obtain ⟨hA, -, -⟩ := convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) from h_log_hyp_334)
  obtain ⟨hA', h_step_hyp_36920⟩ := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun o g => A o g from hA)
  obtain ⟨matrixLinearDef_936⟩ := ‹Nonempty G›
  obtain ⟨E, hE, h_step_hyp_8266⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs1586 κ m → ZMod N₁) (h_step_hyp_36920.1 matrixLinearDef_936)
  have h0 := (h matrixLinearDef_936).2 (fun o => A o matrixLinearDef_936) E (convex_measure_iff_lem_102.2 ⟨hA' matrixLinearDef_936, hE, h_step_hyp_8266.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end ConvexMeasureNs1160

end ArtinDedekindLSeries.MatrixLinearNs28
