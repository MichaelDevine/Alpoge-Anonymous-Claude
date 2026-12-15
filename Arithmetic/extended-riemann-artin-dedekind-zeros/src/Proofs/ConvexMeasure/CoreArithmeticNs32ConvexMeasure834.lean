module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ConvexMeasureNs990ConvexMeasureEq
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2
import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def convexMeasureDef_834 (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace ConvexMeasureNs1546

theorem convex_measure_mem_lem_350 {Γ ι : Type} (Z : towerBound → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ absDef_476 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ absDef_476 w.A Z := by
  induction l with
  | nil => exact (core_arithmetic_mem_lem_642 w.A Z).zero
  | cons i l ih => exact (core_arithmetic_mem_lem_642 w.A Z).box _ (hu i) _ ih

theorem convex_measure_eq_lem_1666 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ absDef_476 w.A (Z k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  | cons i l ih =>
    show core_arithmetic_prop_lem_1546 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((sum_eq_lem_1954 w.A IsConvexMeasureExistsPred82 (fun k => hu k i)
      fun k => convex_measure_mem_lem_350 (Z k) l (u k) fun j => hu k j).2).symm

theorem convex_measure_eq_lem_394 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ absDef_476 w.A (Z k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => core_arithmetic_prop_lem_1546 s (u k)) = core_arithmetic_prop_lem_1546 s fun i => core_arithmetic_prop_lem_1546 Finset.univ fun k => u k i :=
  convex_measure_eq_lem_1666 IsConvexMeasureExistsPred82 s.toList u hu

theorem convex_measure_eq_lem_336 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • core_arithmetic_prop_lem_1546 s x = core_arithmetic_prop_lem_1546 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem zmod_eq_lem_162 (v : Node2) :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred2 a.2 (polynomial_rings_eq_lem_6924 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // IsZmodZmodEqPred2 a.2 (polynomial_rings_eq_lem_6924 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((polynomial_rings_eq_lem_6924 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [IsZmodZmodEqPred2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem convex_measure_mem_of_zmod_lem_10 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (X : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : MatrixLinearNs1134 X) :
    Y.Y (fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1))) ∈ absDef_476 w.A X ∧
      (∀ i, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) ∈ absDef_476 w.A X) ∧
      ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (X o).2) ∈ absDef_476 w.A X := by
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1)) := hX.comp (zmod_eq_lem_162 v)
  have hL : ∀ i, Loc fun o => IsZmodZmodLePred6 i (X o).2 := fun i => hX.1.comp fun x => IsZmodZmodLePred6 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(convex_measure_eq_lem_6708 (hL i)).mono fun ω ω' h => by simp only [h], (convex_measure_eq_lem_3042 (hL i)).integrable_integral_eq_of_tendsto_lem⟩, ?_⟩
  refine ⟨ConvexMeasureNs506.convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_3042 hL2).integrable_integral_eq_of_tendsto_lem, mul_zero]

end ConvexMeasureNs1546

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem convex_measure_eq_of_zmod_lem_402 (v : Node2) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, ConvexMeasureNs1988 w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    MatrixLinearExpansionNs (wittSubspaceDef_20 q' v ρ₀ (tensorLiouvilleDef_10 (convexMeasureDef_834 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 q)) (ConvexMeasureNs1988.coreArithmeticDef_34 Y)))
      (tensorLiouvilleDef_10 (convexMeasureDef_834 q') (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => wittSubspaceDef_20 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := sum_eq_zero_of_submodule_card_lem (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hUX.symm⟩
  have hV : MatrixLinearNs1134 fun o (φ : Φ) => (convexMeasureDef_834 q' (X o) φ, convexMeasureDef_834 q (U o) φ) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((Equiv.prodCongr (convexMeasureDef_834 q') (convexMeasureDef_834 q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (mvpoly_poly_eq_lem_28 X U) h_le_hyp_10292
  obtain ⟨h_step_hyp_53682, h_step_hyp_58730⟩ := (convex_measure_iff_lem_316 (E := fun φ o => (convexMeasureDef_834 q' (X o) φ, convexMeasureDef_834 q (U o) φ))).1 hV
  have hmem := fun φ => ConvexMeasureNs1546.convex_measure_mem_of_zmod_lem_10 v ρ₀ (Y φ) _ (h_step_hyp_53682 φ)
  have hL : (wittSubspaceDef_20 q' v ρ₀ (tensorLiouvilleDef_10 (convexMeasureDef_834 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 q)) (ConvexMeasureNs1988.coreArithmeticDef_34 Y))).Y X =
      absDef_484 X (zmodDef_268 v ρ₀ (tensorLiouvilleDef_10 (convexMeasureDef_834 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 q)) (ConvexMeasureNs1988.coreArithmeticDef_34 Y)) (mvpoly_poly_eq_lem_28 X U)) :=
    matrix_linear_eq_lem_12342 _ X U h_le_hyp_10292
  have hR : (tensorLiouvilleDef_10 (convexMeasureDef_834 q') (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => wittSubspaceDef_20 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ fun φ => absDef_484 (fun o => convexMeasureDef_834 q' (X o) φ)
        (zmodDef_268 v ρ₀ (Y φ) (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_834 q' (X o) φ) (fun o => convexMeasureDef_834 q (U o) φ))) := by
    show core_arithmetic_prop_lem_1546 _ _ = _
    exact convex_measure_eq_lem_5068 fun φ _ => matrix_linear_eq_lem_12342 _ _ _ (h_step_hyp_53682 φ)
  rw [hL, hR, ← ConvexMeasureNs990.convex_measure_eq_lem_5184
    (fun φ => zmodDef_268 v ρ₀ (Y φ) (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_834 q' (X o) φ) (fun o => convexMeasureDef_834 q (U o) φ)))
    (fun o φ => convexMeasureDef_834 q' (X o) φ) (fun o φ => convexMeasureDef_834 q (U o) φ) hV
    (fun φ => ⟨convex_measure_eq_zero_of_zmod_lem_2 v ρ₀ (Y φ) _ (h_step_hyp_53682 φ), convex_measure_prop_of_zmod_lem_30 v ρ₀ (Y φ) _ (h_step_hyp_53682 φ)⟩)]
  have val_fld_1424 : IsConvexMeasureEqPred184 X (fun o (φ : Φ) => convexMeasureDef_834 q' (X o) φ) := fun ω ω' h => (convexMeasureDef_834 q').injective h
  have val_fld_2760 : IsConvexMeasureEqPred184 (fun o (φ : Φ) => convexMeasureDef_834 q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [convex_measure_eq_lem_4194 val_fld_1424 val_fld_2760]
  congr 1
  have hb : ∀ φ, (core_arithmetic_prop_lem_1546 (Finset.range r) fun i =>
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ)) ∈
        absDef_476 w.A (fun o => (convexMeasureDef_834 q' (X o) φ, convexMeasureDef_834 q (U o) φ)) := fun φ =>
    ConvexMeasureNs1546.convex_measure_mem_lem_350 _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((core_arithmetic_prop_lem_1546 (Finset.range r) fun i =>
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ)) ⊞₂
        ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => convexMeasureDef_834 q (U o) φ) ∈
        absDef_476 w.A (fun o => (convexMeasureDef_834 q' (X o) φ, convexMeasureDef_834 q (U o) φ)) := fun φ =>
    (core_arithmetic_mem_lem_642 w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ) := by
    intro i
    have hI : CombinatoricsGraphNs454 fun (φ : Φ) o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ) :=
      core_arithmetic_eq_lem_23552 h_step_hyp_58730 fun φ z => IsZmodZmodLePred6 i z.2
    have h_lt_hyp_576 : ∀ φ : Φ, Loc fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ) := fun φ =>
      (h_step_hyp_53682 φ).1.comp fun z => IsZmodZmodLePred6 i z.2
    have h1 : IsConvexMeasureEqPred184 (fun ω (φ : Φ) => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U ω) φ)) (fun o => IsZmodZmodLePred6 i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : IsConvexMeasureEqPred184 (fun o => IsZmodZmodLePred6 i (U o)) (fun ω (φ : Φ) => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((artin_galois_eq_lem_10080 w.A hI h_lt_hyp_576).trans (convex_measure_eq_lem_5488 h1 h2)).symm
  have hU' : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U =
      core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => convexMeasureDef_834 q (U o) φ := by
    have hI : CombinatoricsGraphNs454 fun (φ : Φ) o => convexMeasureDef_834 q (U o) φ := core_arithmetic_eq_lem_23552 h_step_hyp_58730 fun φ z => z.2
    have h_lt_hyp_576 : ∀ φ : Φ, Loc fun o => convexMeasureDef_834 q (U o) φ := fun φ => (h_step_hyp_53682 φ).1.comp Prod.snd
    have h1 : IsConvexMeasureEqPred184 (fun ω (φ : Φ) => convexMeasureDef_834 q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : IsConvexMeasureEqPred184 U (fun ω (φ : Φ) => convexMeasureDef_834 q (U ω) φ) := fun ω ω' h => (convexMeasureDef_834 q).injective h
    exact ((artin_galois_eq_lem_10080 w.A hI h_lt_hyp_576).trans (convex_measure_eq_lem_5488 h1 h2)).symm
  calc zmodDef_268 v ρ₀ (tensorLiouvilleDef_10 (convexMeasureDef_834 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 q)) (ConvexMeasureNs1988.coreArithmeticDef_34 Y)) (mvpoly_poly_eq_lem_28 X U)
      = core_arithmetic_prop_lem_1546 Finset.univ (fun φ => (Y φ).Y fun o =>
            IsZmodZmodEqPred2 (convexMeasureDef_834 q (U o) φ) (polynomial_rings_eq_lem_6924 v (lift (convexMeasureDef_834 q' (X o) φ)))) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => core_arithmetic_prop_lem_1546 Finset.univ fun φ =>
              IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ)) ⊞₂
            ρ₀ • core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => convexMeasureDef_834 q (U o) φ) := by
        show _ ⊞₂ (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U o)) ⊞₂
          ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) = _
        rw [hU', convex_measure_eq_lem_5068 fun i _ => hrows i]
        rfl
    _ = core_arithmetic_prop_lem_1546 Finset.univ (fun φ => (Y φ).Y fun o =>
            IsZmodZmodEqPred2 (convexMeasureDef_834 q (U o) φ) (polynomial_rings_eq_lem_6924 v (lift (convexMeasureDef_834 q' (X o) φ)))) ⊞₂
          (core_arithmetic_prop_lem_1546 Finset.univ (fun φ => core_arithmetic_prop_lem_1546 (Finset.range r) fun i =>
              IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ)) ⊞₂
            core_arithmetic_prop_lem_1546 Finset.univ fun φ => ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => convexMeasureDef_834 q (U o) φ) := by
        rw [ConvexMeasureNs1546.convex_measure_eq_lem_394 h_step_hyp_58730 (Finset.range r)
          (fun φ i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          ConvexMeasureNs1546.convex_measure_eq_lem_336]
    _ = core_arithmetic_prop_lem_1546 Finset.univ fun φ => (Y φ).Y (fun o =>
            IsZmodZmodEqPred2 (convexMeasureDef_834 q (U o) φ) (polynomial_rings_eq_lem_6924 v (lift (convexMeasureDef_834 q' (X o) φ)))) ⊞₂
          ((core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (convexMeasureDef_834 q (U o) φ)) ⊞₂
            ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => convexMeasureDef_834 q (U o) φ) := by
        rw [(sum_eq_lem_1954 w.A h_step_hyp_58730 hb fun φ => (hmem φ).2.2).2]
        exact (sum_eq_lem_1954 w.A h_step_hyp_58730 (fun φ => (hmem φ).1) hbc).2
    _ = core_arithmetic_prop_lem_1546 Finset.univ fun φ =>
          zmodDef_268 v ρ₀ (Y φ) (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_834 q' (X o) φ) (fun o => convexMeasureDef_834 q (U o) φ)) := rfl

end ArtinDedekindLSeries.CoreArithmeticNs32
