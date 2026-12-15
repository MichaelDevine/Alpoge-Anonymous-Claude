module

public import Proofs.ConvexMeasure.ConvexMeasureNs1746ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureDefsNsDefsConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1772ConvexMeasureInj
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.CombinatoricsGraphNs1006

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs
  ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1746

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section MatrixLinearExpansionNs

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_5956 {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem convex_measure_eq_lem_3854 {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e) (h' : MatrixLinearExpansionNs y' y'' e') :
    MatrixLinearExpansionNs y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem convex_measure_iff_lem_332 {y y' : ConvexMeasureNs1988 w Γ} (h : ∀ X, MatrixLinearNs1134 X → y.Y X = y'.Y X) : MatrixLinearExpansionNs y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem combinatorics_graph_prop_lem_406 {t t' : ℕ → ConvexMeasureNs1988 w Γ} (h : ∀ i, MatrixLinearExpansionNs (t i) (t' i) 0) (n : ℕ) :
    MatrixLinearExpansionNs (log_card_sum_le_lem t n) (log_card_sum_le_lem t' n) 0 := by
  induction n with
  | zero => exact convex_measure_iff_lem_332 fun _ _ => rfl
  | succ n ih =>
    have := MatrixLinearExpansionNs.add ih (h n)
    rw [add_zero] at this
    exact this

end MatrixLinearExpansionNs

theorem convex_measure_eq_lem_5488 {Γ Δ Δ' : Type} (X : towerBound → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f' (X o)) := by
  unfold IsMvpolyPolyIdealEqZeroPred12
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem matrix_abs_ne_zero_lem {m : ℕ} (Z : Fin (m + 1) → ℤ) : sumDef_528 (0 : ℤ) Z = Z := by
  funext i
  simp only [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section ComplexAnalyticNs64

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem combinatorics_graph_prop_of_log_card_lem_14 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {witt_fld : Type} (ψ : Γ → witt_fld) (g : witt_fld → ι → ℤ) (hg : ∀ γ j, polynomial_rings_eq_lem_6924 v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (h_step_hyp_15398 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        IsWittProdEqZeroPred v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        IsWittProdEqZeroPred v T p.1 p.2).card) ≤ H) :
    Le (IsZmodZmodPropPred28 v T) (IsAbsIffPred10 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (IsAbsIffPred10 1 ψ : ConvexMeasureNs1988 w Γ) (2 * artinGaloisDef_72 τ H) := by
  refine ⟨zmod_eq_of_bij_lem_24 v T, fun A X h_log_hyp_334 => ?_⟩
  simp only [convex_measure_prop_lem_1630, one_smul]
  exact ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1772.convex_measure_prop_of_inj_bij_lem_2 (zmod_eq_of_bij_lem_24 v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (IsWittProdEqZeroPred v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [IsZmodZmodPropPred28, IsZmodZmodEqPred2, IsWittProdEqZeroPred, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) h_step_hyp_15398 hτ hH A X h_log_hyp_334

def CombinatoricsGraphNs496 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        IsWittProdEqZeroPred v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        IsWittProdEqZeroPred v T p.1 p.2).card) ≤ H

theorem zmod_eq_lem_536 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, IsConvexMeasureLePred98 v i x = g i (h i x)) {τ H : ℝ} (hR : CombinatoricsGraphNs496 v T q q' τ H) :
    Le (IsZmodZmodPropPred28 v T)
      (log_card_sum_le_lem (fun i => IsAbsIffPred10 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodLePred6 i p.2) r)
      (log_card_sum_le_lem (fun i => IsAbsIffPred10 1 fun γ => h i (T γ)) r : ConvexMeasureNs1988 w Γ) (r * (2 * artinGaloisDef_72 τ H)) := by
  have := convex_measure_prop_of_bij_card_lem_2 (zmod_eq_of_bij_lem_24 v T) r fun i _ =>
    combinatorics_graph_prop_of_log_card_lem_14 (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem zmod_eq_lem_1114 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : CombinatoricsGraphNs496 v T q q' τ H) :
    Le (IsZmodZmodPropPred28 v T) (IsAbsIffPred10 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (IsAbsIffPred10 ρ₀ T : ConvexMeasureNs1988 w Γ) (ρ₀ * (2 * artinGaloisDef_72 τ H)) := by
  have h1 := convex_measure_eq_lem_1682 (combinatorics_graph_prop_of_log_card_lem_14 (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => polynomial_rings_eq_lem_6924 v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := convex_measure_prop_lem_1752 (convex_measure_prop_lem_472 h1 (convex_measure_iff_lem_332 (y' := IsAbsIffPred10 ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [ConvexMeasureNs1988.smul, convex_measure_prop_lem_1630, one_smul]))
    (convex_measure_iff_lem_332 (y' := IsAbsIffPred10 ρ₀ T) fun X _ => by simp only [ConvexMeasureNs1988.smul, convex_measure_prop_lem_1630, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem combinatorics_graph_iff_of_zmod_lem (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    IsZmodZmodLePred6 i A = IsZmodZmodLePred6 i B ↔ IsConvexMeasureLePred98 (some 0) i (lift A) = IsConvexMeasureLePred98 (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), IsConvexMeasureLePred98 (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change sumDef_528 (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [matrix_abs_ne_zero_lem]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem combinatorics_graph_prop_of_zmod_lem_26 (v : Node2) (ρ₀ : ℝ≥0) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, IsConvexMeasureLePred98 v i x = g i (h i x))
    {τ H : ℝ} (hR : CombinatoricsGraphNs496 v T q q' τ H) :
    Le (IsZmodZmodPropPred28 v T) (IsZmodZmodPropPred44 (q' := q') v ρ₀ Y)
      (add (log_card_sum_le_lem (fun i => IsAbsIffPred10 1 fun γ => h i (T γ)) r) (IsAbsIffPred10 ρ₀ T) : ConvexMeasureNs1988 w Γ)
      ((r + ρ₀) * (2 * artinGaloisDef_72 τ H)) := by
  have artin_galois_le_lem_3434 : ∀ i, MatrixLinearExpansionNs (w := w)
      (IsAbsIffPred10 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodLePred6 i p.2)
      (IsAbsIffPred10 1 fun p => IsConvexMeasureLePred98 (some 0) i (lift p.2)) 0 := fun i => convex_measure_iff_lem_332 fun X _ => by
    simp only [convex_measure_prop_lem_1630]
    rw [convex_measure_eq_lem_5488 X _ _ fun a a' => combinatorics_graph_iff_of_zmod_lem i a.2 a'.2]
  have hC := convex_measure_eq_lem_3854 (combinatorics_graph_prop_lem_406 artin_galois_le_lem_3434 r)
    (convex_measure_eq_lem_5956 (convex_measure_prop_lem_1174 r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have val_fld_5668 := MatrixLinearExpansionNs.add (convex_measure_iff_lem_332 (y := IsZmodZmodEqPred10 (q' := q') v Y) fun _ _ => rfl)
    (MatrixLinearExpansionNs.add hC (convex_measure_iff_lem_332 (y := IsAbsIffPred10 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : MatrixLinearExpansionNs (add (IsZmodZmodEqPred10 (q' := q') v Y) (add (convexMeasureDef_10 r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (IsAbsIffPred10 ρ₀ fun p => p.2)))
      (IsZmodZmodPropPred44 v ρ₀ Y) 0 := convex_measure_iff_lem_332 fun X _ => by
    simp only [add, ConvexMeasureNs1988.convexMeasureDef_800, IsZmodZmodEqPred10, ConvexMeasureNs1988.tensorLiouvilleDef_10, ArtinGaloisStruct12, IsZmodZmodPropPred44, zmodDef_268, convexMeasureDef_10, convexMeasureDef_194, convex_measure_prop_lem_1630]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact convex_measure_eq_lem_5488 X _ _ fun a a' => (combinatorics_graph_iff_of_zmod_lem i a.2 a'.2).symm
  have h_le_hyp_668 : MatrixLinearExpansionNs (add (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ) (add (log_card_sum_le_lem (fun i => IsAbsIffPred10 1 fun γ => h i (T γ)) r) (IsAbsIffPred10 ρ₀ T)))
      (add (log_card_sum_le_lem (fun i => IsAbsIffPred10 1 fun γ => h i (T γ)) r) (IsAbsIffPred10 ρ₀ T)) 0 :=
    convex_measure_iff_lem_332 fun X _ => by simp [add, ConvexMeasureNs1988.convexMeasureDef_800, mvpoly_poly_eq_lem_20]
  have hle := core_arithmetic_le_lem_86 (convex_measure_prop_of_zmod_lem_234 v T Y) (core_arithmetic_le_lem_86 (zmod_eq_lem_536 v T h g hg hR) (zmod_eq_lem_1114 v T ρ₀ hR))
  have := convex_measure_prop_lem_1752 (convex_measure_prop_lem_472 hle (convex_measure_eq_lem_3854 val_fld_5668 hL2)) h_le_hyp_668
  exact polynomial_rings_prop_lem_1776 this (le_of_eq (by ring))

end ComplexAnalyticNs64

end ArtinDedekindLSeries.CoreArithmeticNs32.CombinatoricsGraphNs1006
