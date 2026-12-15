module

public import Proofs.ArtinGalois.ArtinGaloisNs1206AbsZmodPred2
public import Proofs.ArtinGalois.ArtinGaloisNs810AbsZmodAbs
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart31

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1628
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1206

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsAbsLePred62 (E : SchemesCurvesNs564 L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none) else V (some k)

theorem artin_galois_prop_of_card_lem_32 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : ConvexMeasureNs884 L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (hc : 1 ≤ E.matrixDef_284)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (h_eq_hyp_5914 : ∀ i, E.ArtinGaloisNs1154 m s (q i))
    (h_step_hyp_57970 : ∀ i, E.SchemesCurvesNs40 m r (q i)) (hV : E.IsArtinGaloisPropPred54 V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (h_eq_hyp_636 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none)) o ≠
      E.w.artinGaloisDef_1058 1 (V (some k)) o + E.w.artinGaloisDef_1058 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q (IsAbsLePred62 E (insert k S) V)))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q (IsAbsLePred62 E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have matrix_eq_zero_lem_168 : ∀ T : Finset μ, E.IsArtinGaloisPropPred54 (IsAbsLePred62 E T V) := by
    intro T
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV (ArtinGaloisNs810.IsArtinGaloisPropPred118 E.w.D T q)
    have he : (fun o i => IsAbsLePred62 E T V i o) =
        fun o => ArtinGaloisNs810.IsArtinGaloisPropPred118 E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [IsAbsLePred62, ArtinGaloisNs810.IsArtinGaloisPropPred118, ArtinGaloisNs810.IsAbsZmodAbsMemPred, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [IsAbsLePred62, ArtinGaloisNs810.IsArtinGaloisPropPred118, ArtinGaloisNs810.IsAbsZmodAbsMemPred, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
    rw [he]
    exact h
  have coeff_ne_zero_of_val_lem : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.artinGaloisDef_332 (fun _ => s) q (IsAbsLePred62 E T V) =
      (E.ℛ.matrix_linear_exists_lem_470 s (q (some k)) (IsAbsLePred62 E T V (some k)) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s (q none) (V none)) ⊞₂
        core_arithmetic_prop_lem_1546 ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.matrix_linear_exists_lem_470 s (q i) (IsAbsLePred62 E T V i)) := by
    intro T
    unfold SchemesCurvesNs564.artinGaloisDef_332
    exact (ArtinGaloisNs810.artin_galois_eq_lem_3708 E (fun _ => s) q (IsAbsLePred62 E T V) h_eq_hyp_5914 (matrix_eq_zero_lem_168 T)).convex_measure_eq_lem_3348
      (Finset.mem_univ _) (Finset.mem_univ _) coeff_ne_zero_of_val_lem
  have h_prod_mem_hyp_4 : core_arithmetic_prop_lem_1546 ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.matrix_linear_exists_lem_470 s (q i) (IsAbsLePred62 E (insert k S) V i)) =
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.matrix_linear_exists_lem_470 s (q i) (IsAbsLePred62 E S V i)) := by
    apply MatrixLinearNs2036.convex_measure_eq_lem_5068
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : IsAbsLePred62 E (insert k S) V (some j) = IsAbsLePred62 E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [IsAbsLePred62, hj, hjk]
      rw [h1]
  have schemes_curves_mem_lem_272 : IsAbsLePred62 E (insert k S) V (some k) = E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none) := by
    simp [IsAbsLePred62]
  have core_arithmetic_exists_lem_758 : IsAbsLePred62 E S V (some k) = V (some k) := by
    simp [IsAbsLePred62, hk]
  rw [hsplit (insert k S), hsplit S, h_prod_mem_hyp_4, schemes_curves_mem_lem_272, core_arithmetic_exists_lem_758]
  refine (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans ?_
  refine (AnalyticZeroFree.convex_measure_le_lem_2710 _ _ _).trans ?_
  have hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (V (some k)) (V none)) :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs1502.core_arithmetic_prop_lem_680 V hV coeff_ne_zero_of_val_lem
  have hX' : MatrixLinearNs1134 (E.mvpoly_poly_deriv_exists_lem_52 (V (some k)) (V none)) :=
    (hXY.matrix_linear_eq_lem_2346 (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).computable_eq_lem_10
  have ht := ArtinGaloisNs1098.artin_galois_prop_lem_3100 E (h_eq_hyp_5914 (some k))
  exact E.ℛ.convex_measure_le_of_zmod_lem_128 hc ht ht (fun _ _ _ => le_rfl) (h_eq_hyp_5914 (some k)).2.2.2.2 (h_eq_hyp_5914 none).2.2.2.2
    (h_eq_hyp_5914 (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using h_eq_hyp_636)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1628

end
