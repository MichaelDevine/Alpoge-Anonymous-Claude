module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1688ConvexMeasureExists
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogCardNe
public import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureVarsNs

section Vars

variable {Γ₁ Γ₂ : Type}

theorem artin_galois_eq_lem_6532 {Z : towerBound → Γ₁} {Z' : towerBound → Γ₂} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem convex_measure_eq_lem_4722 {Z : towerBound → Γ₁} {Z' : towerBound → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (mvpoly_poly_eq_lem_28 Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := matrix_eq_zero_lem_168 fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem artin_galois_le_lem_270 {P P' : towerBound → Prop} (h : ∀ o, P o → P' o) : card_abs_prod_le_lem P ≤ card_abs_prod_le_lem P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def artin_galois_eq_lem_7100 (v : Node2) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)))
  invFun p := (p.1, IsZmodZmodEqPred2 p.2 (-polynomial_rings_eq_lem_6924 v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [IsZmodZmodEqPred2])
  right_inv p := Prod.ext rfl (funext fun α => by simp [IsZmodZmodEqPred2])

theorem convex_measure_eq_of_zmod_lem_660 (v : Node2) {X : towerBound → ∀ α, ZMod (q' α)} {U : towerBound → ∀ α, ZMod (q α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o => IsZmodZmodEqPred2 (U o) (polynomial_rings_eq_lem_6924 v (lift (X o)))) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (artin_galois_eq_lem_7100 v)

theorem convex_measure_eq_of_zmod_lem_418 (v : Node2) {X : towerBound → ∀ α, ZMod (q' α)} {A : towerBound → ∀ α, ZMod (q α)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o => IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (X o)))) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (artin_galois_eq_lem_7100 v).symm

def IsZmodZmodEqPred22 (ρ₀ : ℝ≥0) (U : towerBound → ∀ α, ZMod (q α)) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U o)) ⊞₂
    ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U

theorem zmod_eq_lem_712 (ρ₀ : ℝ≥0) {U : towerBound → ∀ α, ZMod (q α)} (hU : Loc U) : ConvexMeasureConeNs2 U (IsZmodZmodEqPred22 (w := w) ρ₀ U) := by
  refine ConvexMeasureNs1908.convex_measure_eq_lem_178 ?_ (ConvexMeasureNs1908.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hU) ρ₀)
  exact ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (closed_abs_eq_lem_2 U).1 fun i _ =>
    ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (artin_galois_eq_lem_6532 hU fun _ _ h => congrArg (IsZmodZmodLePred6 i) h)) fun _ _ h => congrArg (IsZmodZmodLePred6 i) h

theorem zmod_eq_zero_lem_68 (ρ₀ : ℝ≥0) {U : towerBound → ∀ α, ZMod (q α)} (hU : Loc U) : (IsZmodZmodEqPred22 (w := w) ρ₀ U).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold IsZmodZmodEqPred22
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ hU, mul_zero, add_zero, AnalyticZeroFree.artin_galois_eq_zero_lem_582]
  exact Finset.sum_eq_zero fun i _ =>
    PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (artin_galois_eq_lem_6532 hU fun _ _ h => congrArg (IsZmodZmodLePred6 i) h)

theorem convex_measure_le_of_log_prod_lem {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : towerBound → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : card_abs_prod_le_lem (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => π (U o)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => π (U' o)) ≤ 2 * artinGaloisDef_72 τ S := by
  classical
  have hl : ∀ {V : towerBound → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    artin_galois_eq_lem_6532 hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : towerBound → ∀ α, ZMod (q α)}, card_abs_prod_le_lem (fun o => V o ≠ V' o) ≤ τ →
      card_abs_prod_le_lem (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (artin_galois_le_lem_270 fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : card_abs_prod_le_lem (fun o => U' o ≠ U o) ≤ τ :=
    (artin_galois_le_lem_270 fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact AnalyticZeroFree.combinatorics_graph_le_of_log_card_lem_2 w.A.toConvexMeasureNs210 (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem convex_measure_prop_of_log_prod_lem_12 (ρ₀ : ℝ≥0) {U U' : towerBound → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : card_abs_prod_le_lem (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (IsZmodZmodEqPred22 (w := w) ρ₀ U) (IsZmodZmodEqPred22 ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * artinGaloisDef_72 τ S := by
  have artin_galois_le_lem_3434 : ∀ i : ℕ, dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U o))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U' o)) ≤ 2 * artinGaloisDef_72 τ S := fun i =>
    convex_measure_le_of_log_prod_lem (IsZmodZmodLePred6 i) hU hU' hτ h hS
  have h_step_hyp_31388 : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U') ≤ 2 * artinGaloisDef_72 τ S :=
    convex_measure_le_of_log_prod_lem id hU hU' hτ h hS
  unfold IsZmodZmodEqPred22
  calc _ ≤ dist (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U o))
          (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U' o)) +
        dist (ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U') := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U o))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (U' o)) +
        ρ₀ * dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 U') :=
      add_le_add (sum_le_lem_206 _ _ _) (le_of_eq (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * artinGaloisDef_72 τ S + ρ₀ * (2 * artinGaloisDef_72 τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => artin_galois_le_lem_3434 i) (mul_le_mul_of_nonneg_left h_step_hyp_31388 ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * artinGaloisDef_72 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem convex_measure_eq_of_zmod_lem_524 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {X : towerBound → ∀ α, ZMod (q' α)}
    {U : towerBound → ∀ α, ZMod (q α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)) :
    (wittSubspaceDef_20 q' v ρ₀ Y).Y X = absDef_484 X (Y.Y (fun o => IsZmodZmodEqPred2 (U o) (polynomial_rings_eq_lem_6924 v (lift (X o)))) ⊞₂ IsZmodZmodEqPred22 ρ₀ U) :=
  PolynomialRingsNs52.matrix_linear_eq_lem_12342 (IsZmodZmodPropPred44 v ρ₀ Y) X U h

theorem convex_measure_eq_of_zmod_lem_304 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {X : towerBound → ∀ α, ZMod (q' α)}
    {A : towerBound → ∀ α, ZMod (q α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) :
    (wittSubspaceDef_20 q' v ρ₀ Y).Y X =
      absDef_484 X (Y.Y A ⊞₂ IsZmodZmodEqPred22 ρ₀ fun o => IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (X o)))) := by
  rw [convex_measure_eq_of_zmod_lem_524 v ρ₀ Y (convex_measure_eq_of_zmod_lem_418 v h)]
  have hb : (fun o => IsZmodZmodEqPred2 (IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (X o)))) (polynomial_rings_eq_lem_6924 v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [IsZmodZmodEqPred2]
  rw [hb]

end ConvexMeasureVarsNs

open ConvexMeasureVarsNs

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem convex_measure_prop_of_zmod_lem_28 (v : Node2) (ρ₀ : ℝ≥0) {Y Y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {e : ℝ} (h : MatrixLinearExpansionNs Y Y' e) :
    MatrixLinearExpansionNs (wittSubspaceDef_20 q' v ρ₀ Y) (wittSubspaceDef_20 q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.mpr ⟨hX, hU, hUX.symm⟩
  have hA := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (convex_measure_eq_of_zmod_lem_660 v h_le_hyp_10292)
  rw [convex_measure_eq_of_zmod_lem_524 v ρ₀ Y h_le_hyp_10292, convex_measure_eq_of_zmod_lem_524 v ρ₀ Y' h_le_hyp_10292]
  exact (ConvexMeasureNs1908.convex_measure_le_lem_992 _ _ _).trans ((ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _).trans (h _ hA))

theorem convex_measure_prop_of_log_prod_lem_4 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    TensorLiouvilleNs16 (wittSubspaceDef_20 q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ h_le_hyp_8702 _ hτ
  obtain ⟨A, hA, h_log_hyp_334⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) (convex_measure_eq_lem_4722 hX.1 hX'.1)
  have h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A) := convex_measure_iff_lem_102.mpr
    ⟨hX, hA, (h_log_hyp_334.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 A) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X X')).symm⟩
  have h_step_hyp_17824 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X' A) := convex_measure_iff_lem_102.mpr
    ⟨hX', hA, (h_log_hyp_334.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 A) (CombinatoricsGraphNs104.inj_eq_lem_156 X X')).symm⟩
  have h_eq_hyp_9734 : ∀ Z : towerBound → ∀ α, ZMod (q' α),
      IsConvexMeasureEqPred184 (fun o => IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (Z o)))) (mvpoly_poly_eq_lem_28 A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : towerBound → ∀ α, ZMod (q' α), Loc Z → Loc fun o => IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (Z o))) :=
    fun Z IsConvexMeasureExistsPred82 => artin_galois_eq_lem_6532 (convex_measure_eq_lem_4722 hA.1 IsConvexMeasureExistsPred82) (h_eq_hyp_9734 Z)
  have hfix : ∀ Z : towerBound → ∀ α, ZMod (q' α), Loc Z →
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A Z) (Y.Y A ⊞₂ IsZmodZmodEqPred22 ρ₀ fun o => IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (Z o)))) := fun Z IsConvexMeasureExistsPred82 =>
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureConeNs2.mono (Y.fix A hA) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 A Z))
      (ConvexMeasureConeNs2.mono (zmod_eq_lem_712 ρ₀ (hloc Z IsConvexMeasureExistsPred82)) (h_eq_hyp_9734 Z))
  rw [convex_measure_eq_of_zmod_lem_304 v ρ₀ Y h_step_hyp_31534, convex_measure_eq_of_zmod_lem_304 v ρ₀ Y h_step_hyp_17824,
    ← ConvexMeasureNs1908.convex_measure_eq_lem_3882 h_log_hyp_334 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X X') (hfix X hX.1),
    ← ConvexMeasureNs1908.convex_measure_eq_lem_3882 h_log_hyp_334 (CombinatoricsGraphNs104.inj_eq_lem_156 X X') (hfix X' hX'.1)]
  have h_step_hyp_34028 : card_abs_prod_le_lem (fun o => IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (X o))) ≠ IsZmodZmodEqPred2 (A o) (-polynomial_rings_eq_lem_6924 v (lift (X' o))))
      ≤ τ := (artin_galois_le_lem_270 fun o ho he => ho (by rw [he])).trans hτ
  have hd := convex_measure_prop_of_log_prod_lem_12 (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) h_le_hyp_8702 h_step_hyp_34028 hS
  calc _ ≤ _ := ConvexMeasureNs1908.convex_measure_le_lem_992 _ _ _
    _ ≤ _ := ConvexMeasureNs1908.core_arithmetic_ne_zero_lem_660 _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * artinGaloisDef_72 τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * artinGaloisDef_72 τ S := (zero_add _).symm

theorem log_card_le_lem_26 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (v : Node2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : WittSubspaceNs42 Y R D o) :
    WittSubspaceNs42 (wittSubspaceDef_20 q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.prop_fld_2148]) 6) (Real.log_nonneg (by linarith [hr.prop_fld_1016]))
  have hpre := ConvexMeasureNs1688.convex_measure_prop_of_log_prod_lem_8 (q' := q') hr v ρ₀ hρ hσ h_step_hyp_15786 hH (by linarith) (by linarith) h
  refine witt_subspace_prop_lem_1006 (log_prop_lem_2 hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.prop_fld_2226]
  · linarith
  · linarith

theorem convex_measure_le_of_zmod_lem_44 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    coreArithmeticDef_414 (wittSubspaceDef_20 q' v ρ₀ Y) ≤ coreArithmeticDef_414 Y := by
  obtain ⟨X, -, -, hX, -⟩ := disjoint_exists_lem_62 (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.mpr ⟨hX, hU, hUX.symm⟩
  have hA := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (convex_measure_eq_of_zmod_lem_660 v h_le_hyp_10292)
  rw [PolynomialRingsNs52.matrix_linear_exists_lem_1344 _ X hX, PolynomialRingsNs52.matrix_linear_exists_lem_1344 Y _ hA, convex_measure_eq_of_zmod_lem_524 v ρ₀ Y h_le_hyp_10292]
  have hQ : absDef_484 X (IsZmodZmodEqPred22 (w := w) ρ₀ U) = 0 := by
    rw [disjoint_abs_eq_lem_4 hUX.symm (zmod_eq_lem_712 ρ₀ hU.1)]
    have hm := CoreArithmeticNs24.convex_measure_le_lem_900 (A := w.A) (IsZmodZmodEqPred22 ρ₀ U)
    rw [zmod_eq_zero_lem_68 ρ₀ hU.1, abs_zero] at hm
    exact CoreArithmeticNs3666.convex_measure_iff_lem_82.mp (le_antisymm hm (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _))
  calc norm_integral_eq_of_measurable_lem (absDef_484 X (Y.Y _ ⊞₂ IsZmodZmodEqPred22 ρ₀ U)) = dist (absDef_484 X (Y.Y _ ⊞₂ IsZmodZmodEqPred22 ρ₀ U)) (absDef_484 X (IsZmodZmodEqPred22 ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ IsZmodZmodEqPred22 ρ₀ U) (IsZmodZmodEqPred22 ρ₀ U) := ConvexMeasureNs1908.convex_measure_le_lem_992 _ _ _
    _ = norm_integral_eq_of_measurable_lem (Y.Y _) := by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090, dist_comm, CoreArithmeticNs3666.convex_measure_le_lem_3588]

end ArtinDedekindLSeries.CoreArithmeticNs32
