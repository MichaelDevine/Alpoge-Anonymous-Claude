module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodDef_110 (w : CombinatoricsGraphNs232 L) {κ : Type} {r : ℕ} (q₂ m q₃ : ℕ) (v : ℤ) (Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q₂)
    (U : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D m) : κ × Fin (r + 1) × w.D → towerBound → ZMod q₃ :=
  fun ν o => ConvexMeasureNs188.sumDef_528 (v : ZMod q₃)
    (fun l => ((((Z (ν.1, l) o ν.2.2).val + q₂ * (U (ν.1, l) o ν.2.2).val : ℕ)) : ZMod q₃)) ν.2.1

theorem combinatorics_graph_eq_lem_3866 (w : CombinatoricsGraphNs232 L) {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ} {q₂ m q₃ : ℕ} [NeZero q₂]
    [NeZero m] [NeZero q₃] (h_le_hyp_5302 : q₃ = q₂ * m) (v : ℤ) (Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q₂)
    (U : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D m) (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o ν => Z ν o) fun o ν => U ν o)) :
    MatrixLinearNs1134 fun o ν => zmodDef_110 w q₂ m q₃ v Z U ν o := by
  classical
  subst h_le_hyp_5302
  have norm_le_lem_540 : 0 < q₂ := Nat.pos_of_ne_zero (NeZero.ne q₂)
  have h_step_hyp_27402 : Function.Injective fun matrixLinearDef_184 : ZMod q₂ × ZMod m =>
      (((matrixLinearDef_184.1.val + q₂ * matrixLinearDef_184.2.val : ℕ)) : ZMod (q₂ * m)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have ha' := ZMod.val_lt a'
    have hb' := ZMod.val_lt b'
    have hlt : a.val + q₂ * b.val < q₂ * m := by nlinarith
    have hlt' : a'.val + q₂ * b'.val < q₂ * m := by nlinarith
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h2
    have e1 : a.val = a'.val := by
      have h3 := congrArg (· % q₂) h2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h3
      exact h3
    have e2 : b.val = b'.val := by
      rw [e1] at h2
      exact Nat.eq_of_mul_eq_mul_left norm_le_lem_540 (Nat.add_left_cancel h2)
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have h_step_hyp_22448 : Function.Injective (ConvexMeasureNs188.sumDef_528 (r := r) ((v : ℤ) : ZMod (q₂ * m))) := by
    have diff_det_eq_of_matrix_lem_6 : (ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m))).det = 1 := by
      rw [Matrix.det_of_upperTriangular]
      · simp [ConvexMeasureNs188.matrixDef_820]
      · intro i j hij
        simp [ConvexMeasureNs188.matrixDef_820, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    intro x y hxy
    unfold ConvexMeasureNs188.sumDef_528 at hxy
    have hinv : (ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m)) = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [diff_det_eq_of_matrix_lem_6]; exact isUnit_one)
    calc x = ((ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m))).mulVec x := by
          rw [hinv, Matrix.one_mulVec]
      _ = ((ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * ConvexMeasureNs188.matrixDef_820 r ((v : ℤ) : ZMod (q₂ * m))).mulVec y := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [hinv, Matrix.one_mulVec]
  let Φ : ((κ × Fin (r + 1) → convexMeasureDef_696 w.D q₂) × (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) →
      (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := fun mvpolyPolyDef_1280 ν =>
    ConvexMeasureNs188.sumDef_528 ((v : ℤ) : ZMod (q₂ * m))
      (fun l => (((mvpolyPolyDef_1280.1 (ν.1, l) ν.2.2).val + q₂ * (mvpolyPolyDef_1280.2 (ν.1, l) ν.2.2).val : ℕ) : ZMod (q₂ * m))) ν.2.1
  have hΦ : Function.Injective Φ := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have key : ∀ β ι l, z (β, l) ι = z' (β, l) ι ∧ u (β, l) ι = u' (β, l) ι := by
      intro β ι l
      have h1 := h_step_hyp_22448 (a₁ := fun l => (((z (β, l) ι).val + q₂ * (u (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (a₂ := fun l => (((z' (β, l) ι).val + q₂ * (u' (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (funext fun i => congrFun h (β, i, ι))
      have h2 := h_step_hyp_27402 (a₁ := (z (β, l) ι, u (β, l) ι)) (a₂ := (z' (β, l) ι, u' (β, l) ι)) (congrFun h1 l)
      exact ⟨(Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext fun ν => funext fun ι => (key ν.1 ι ν.2).1, funext fun ν => funext fun ι => (key ν.1 ι ν.2).2⟩
  have hcard : Fintype.card ((κ × Fin (r + 1) → convexMeasureDef_696 w.D q₂) × (κ × Fin (r + 1) → convexMeasureDef_696 w.D m)) =
      Fintype.card (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← mul_pow]
    ring
  have hbij := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ, hcard⟩
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hZU (Equiv.ofBijective Φ hbij)
  exact ⟨h.1, fun c => (h.2 c).trans (by congr!)⟩

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666
