module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsLogPrimeInjEqZeroPred (w : CombinatoricsGraphNs232 L) {k : ℕ} (E : w.ArtinGaloisNs1830 k) : ℝ :=
  2 * E.PolynomialRingsNs1248 * (∑ v, w.height_2 (E.z v) + w.artinGaloisDef_1328 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248))

private theorem convex_measure_ne_zero_lem_80 {K : Type} [Field K] (s : OnePoint K) : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  | coe a => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]

private theorem matrix_linear_ne_zero_lem_246 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 t).2 - (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, sub_eq_zero] using hab

private theorem matrix_linear_dvd_of_prime_inj_lem (w : CombinatoricsGraphNs232 L) {k : ℕ} (E : w.ArtinGaloisNs1830 k) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint)
    (nd : Fin k → OnePoint (PrimeZmodPrimeStruct P)) (hnd : Function.Injective nd)
    (artin_galois_le_lem_3434 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 v' 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have diff_det_eq_of_matrix_lem_6 : w.ι P hP (E.submoduleZmodDef_2 v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at diff_det_eq_of_matrix_lem_6
  have hx := artin_galois_le_lem_3434 v
  have hy := artin_galois_le_lem_3434 v'
  simp only [IsMatrixMatrixEqPred14] at hx hy
  set a0 : PrimeZmodPrimeStruct P := w.ι P hP (E.submoduleZmodDef_2 v 0 0)
  set a1 : PrimeZmodPrimeStruct P := w.ι P hP (E.submoduleZmodDef_2 v 0 1)
  set matrix_linear_eq_lem_4104 : PrimeZmodPrimeStruct P := w.ι P hP (E.submoduleZmodDef_2 v' 0 0)
  set mvpoly_poly_eq_lem_1986 : PrimeZmodPrimeStruct P := w.ι P hP (E.submoduleZmodDef_2 v' 0 1)
  set x := ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)
  set y := ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v')
  have hb : matrix_linear_eq_lem_4104 ≠ 0 ∨ mvpoly_poly_eq_lem_1986 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h_deg_hyp_22 : w.ι P hP (E.submoduleZmodDef_2 v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at h_deg_hyp_22
    have e0 : w.ι P hP (E.submoduleZmodDef_2 v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.submoduleZmodDef_2 v' 0 1) = 0 := hcon.2
    rw [e0, e1] at h_deg_hyp_22
    simp at h_deg_hyp_22
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : matrix_linear_eq_lem_4104 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : mvpoly_poly_eq_lem_1986 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := matrix_linear_ne_zero_lem_246 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have polynomial_rings_lt_lem_106 : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, polynomial_rings_lt_lem_106] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

open Classical in
theorem prime_inj_ne_zero_lem (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {k : ℕ} (E : w.ArtinGaloisNs1830 k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (nd : Fin k → OnePoint (PrimeZmodPrimeStruct P)), Function.Injective nd →
      (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.zmodZmodDef P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : L × L), p ≠ 0 →
        norm_integral_eq_of_measurable_lem ((E.h w.W.mass).convex_measure_eq_lem_120 p) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.ConvexMeasureNs2124 (2 * (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E / ω.Λ) fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint,
      ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.zmodZmodDef P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : L × L), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm_integral_eq_of_measurable_lem ((E.h w.W.mass).convex_measure_eq_lem_120 p) ^ 2 + 1 := by
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, hsum, h_step_hyp_26672⟩ := w.val_fld_6436.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (nd : Fin k → OnePoint (PrimeZmodPrimeStruct P)), Function.Injective nd →
      (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.zmodZmodDef P (E.z v)) → ∀ (s : OnePoint (PrimeZmodPrimeStruct P)) (p : L × L), p ≠ 0 →
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          norm_integral_eq_of_measurable_lem ((E.h w.W.mass).convex_measure_eq_lem_120 p) ^ 2 + 2 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) := by
    intro P hP nd hnd artin_galois_le_lem_3434 z hz s p hp
    let pr := w.convexMeasureDef_482 P hP
    let E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k :=
      { g := fun v => (E.submoduleZmodDef_2 v).map (w.ι P hP)
        det := fun v => by rw [det_eq_of_matrix_lem_76 _ _ (E.one v)]; exact one_ne_zero
        IsMatrixLePred24 := fun v v' hvv' => artin_galois_prop_lem_1294 _ (matrix_linear_dvd_of_prime_inj_lem w E P hP nd hnd artin_galois_le_lem_3434 hvv')
        z := fun v => w.primeDef_126 pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.artin_galois_eq_of_prime_lem_52 hP]; exact w.artin_galois_eq_lem_8712 hP (E.int v) }
    have h_exp_le_hyp_114 : E.ArtinGaloisNs1788 pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s = E'.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) := by
      refine convex_measure_eq_lem_7620 (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := artin_galois_le_lem_3434 v
        simp only [IsMatrixMatrixEqPred14] at this
        simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E', Matrix.map_apply]
        exact this
      · intro v
        show w.primeDef_126 pr (E.z v) = z (nd v)
        rw [hz v, w.artin_galois_eq_of_prime_lem_52 hP]
    rw [h1]
    exact (h_step_hyp_26672 pr E' h_exp_le_hyp_114).1 p (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) hp (convex_measure_ne_zero_lem_80 s)
  refine ⟨fun P hP nd hnd artin_galois_le_lem_3434 z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd artin_galois_le_lem_3434 z hz s p hp]
    linarith [h_step_hyp_11650 (w.convexMeasureDef_482 P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.IsMultiplicativeSpectrumPoint then IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact h_step_hyp_11650 _
      · exact le_rfl
    set mvpoly_poly_det_exists_lem_2 : ℝ := (Fintype.card w.D : ℝ) with h_diff_on_diff_hyp_6
    have h_step_hyp_2834 : ∑ P ∈ ω.S, g P * Real.log P ≤ mvpoly_poly_det_exists_lem_2 * IsLogPrimeInjEqZeroPred w E := by
      let pa : ω.S → CoreArithmeticNs226 L := fun P => w.convexMeasureDef_482 P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have h_eq_hyp_322 : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = mvpoly_poly_det_exists_lem_2 * (IsSumPrimeExistsPred2 (pa P) * w.galoisLogCardDef (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 P.2)
        have h_step_hyp_12426 : mvpoly_poly_det_exists_lem_2 ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [h_diff_on_diff_hyp_6]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = mvpoly_poly_det_exists_lem_2 * (a * (l / mvpoly_poly_det_exists_lem_2)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, mvpoly_poly_det_exists_lem_2 * (IsSumPrimeExistsPred2 (pa P) * w.galoisLogCardDef (pa P)) := Finset.sum_congr rfl h_eq_hyp_322
        _ = mvpoly_poly_det_exists_lem_2 * ∑ r ∈ ω.S.attach.image pa, IsSumPrimeExistsPred2 r * w.galoisLogCardDef r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ mvpoly_poly_det_exists_lem_2 * IsLogPrimeInjEqZeroPred w E := by
            have h_step_hyp_12426 : 0 ≤ mvpoly_poly_det_exists_lem_2 := by rw [h_diff_on_diff_hyp_6]; positivity
            gcongr
            exact hsum _
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω g hg0 (K := 1 / 2) (by norm_num) h_step_hyp_2834)
      (le_of_eq (by ring)) ?_
    intro P _ h_step_hyp_13988 hP nd hnd artin_galois_le_lem_3434 z hz s p hp
    have hlt : IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) < 1 / 2 := by
      have := h_step_hyp_13988
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd artin_galois_le_lem_3434 z hz s p hp]
    linarith

end AnalyticZeroFree.Field.Quantitative
