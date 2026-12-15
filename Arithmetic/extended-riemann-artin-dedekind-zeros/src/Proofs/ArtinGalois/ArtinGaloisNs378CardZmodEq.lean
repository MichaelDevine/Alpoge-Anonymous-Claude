module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeConvexMeasureNs1206
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.CoreArithmetic.FieldArtinGaloisExists
public import Proofs.ArtinGalois.FieldGaloisArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_zmod_eq_of_prime_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (h_eq_hyp_1520 : (P : ℕ) ^ n ≤ q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ]
    {Z : towerBound → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.artinGaloisDef_1058 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : convexMeasureDef_696 w.D q ≃ (Unit → convexMeasureDef_696 w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : MatrixLinearNs1134 fun o (_ : Unit) => X o := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e1
  have h_diff_hyp : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_step_hyp_38636 : Indep (fun o (_ : Unit) => X o) (fun _ : towerBound => ()) := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_6748 hX1.1
  obtain ⟨F, polyPrimeDef_2, h_eq_hyp_1298, -, hpr⟩ := core_arithmetic_exists_lem_980 (σ := Unit) (m := m) (fun _ => w.matrix_linear_eq_of_mvpoly_poly_lem 1)
    (q := fun _ => q) (X := fun _ => X) hX1 h_diff_hyp h_step_hyp_38636 (fun _ => h_eq_hyp_1520)
  let e2 : (Unit → convexMeasureDef_696 w.D m × (w.D → Fin (q / m))) ≃
      (Unit → convexMeasureDef_696 w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val_fld_2760 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 e2
  have hF : MatrixLinearNs1134 fun o (u : Unit) => F u o :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o (u : Unit) => polyPrimeDef_2 u o) val_fld_2760
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  have h_step_hyp_4904 : MatrixLinearNs1134 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2 :=
    artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb hF
  have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.matrix_linear_exists_lem_470 P n (τ' • a) = mvpoly_poly_fld_6 τ' a := fun τ' a => by rw [hrd]; rfl
  let V : towerBound → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o))
  have hV : IsConvexMeasureEqPred184 V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.matrix_linear_exists_lem_470 P n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)) h
  obtain ⟨E, h_step_hyp_57612, h_step_hyp_10636, h_step_hyp_29080⟩ := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_ne_lem_66 hXZ hV h_step_hyp_4904
  have key : ∀ o, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) =
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F () o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 () o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F () o) τ' = w.matrix_linear_exists_lem_470 P n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o))
    rw [hg, ho, map_add, map_zsmul, sum_zmod_eq_lem_6]
    simp only [euclidMatrixSumDef, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : card_abs_prod_le_lem (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc card_abs_prod_le_lem (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2) ≠ V o)
        ≤ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) ≠
            core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F () o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 () o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert h_step_hyp_57612, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc card_abs_prod_le_lem (fun o => E o ((), τ') ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 X o))
        ≤ card_abs_prod_le_lem (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := h_step_hyp_29080
      _ ≤ _ := h0
  · exact h_step_hyp_10636.mono (fun ω ω' h => congrArg Prod.fst h) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs378
