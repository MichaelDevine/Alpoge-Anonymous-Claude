module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1206
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsAbsZmodPropPred2 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, convexMeasureDef_696 D (q i)) : ∀ i, convexMeasureDef_696 D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def IsAbsZmodPropPred4 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, convexMeasureDef_696 D (q i)) : ∀ i, convexMeasureDef_696 D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def mvpolyPolyDef_60 (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, convexMeasureDef_696 D (q i)) ≃ (∀ i, convexMeasureDef_696 D (q i)) where
  toFun := IsAbsZmodPropPred2 q
  invFun := IsAbsZmodPropPred4 q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [IsAbsZmodPropPred2, IsAbsZmodPropPred4]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [IsAbsZmodPropPred2, IsAbsZmodPropPred4]

def absDef_342 (E : SchemesCurvesNs564 L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) :
    ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)
  | none => V none
  | some k => E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none)

theorem artin_galois_prop_lem_570 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)} (hV : E.IsArtinGaloisPropPred54 V) : E.IsArtinGaloisPropPred54 (absDef_342 E V) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV (mvpolyPolyDef_60 E.w.D q)
  have he : (fun o i => absDef_342 E V i o) = fun o => mvpolyPolyDef_60 E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
  rw [he]
  exact h

theorem zmod_eq_lem_760 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058]
  rw [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem artin_galois_eq_lem_5072 (E : SchemesCurvesNs564 L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : towerBound) :
    E.tensor_liouville_le_lem_2 r (absDef_342 E V (some k)) o = E.tensor_liouville_le_lem_2 r (V (some k)) o + E.tensor_liouville_le_lem_2 r (V none) o := by
  funext j
  simp only [zmod_eq_lem_760, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show absDef_342 E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem artin_galois_eq_lem_500 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (r : ℕ) (o : towerBound) :
    E.matrixDef_884 (IsMatrixNePred2 μ) r X none o = E.tensor_liouville_le_lem_2 r (X none) o := by
  simp only [SchemesCurvesNs564.matrixDef_884, SchemesCurvesNs564.IsMatrixNePred2]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem artin_galois_eq_lem_1090 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (r : ℕ) (k : μ) (o : towerBound) :
    E.matrixDef_884 (IsMatrixNePred2 μ) r X (some k) o = E.tensor_liouville_le_lem_2 r (X (some k)) o + E.tensor_liouville_le_lem_2 r (X none) o := by
  simp only [SchemesCurvesNs564.matrixDef_884, SchemesCurvesNs564.IsMatrixNePred2]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun o ho => h o ho)

theorem convex_measure_ne_lem_36 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le _ _

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1206

end
