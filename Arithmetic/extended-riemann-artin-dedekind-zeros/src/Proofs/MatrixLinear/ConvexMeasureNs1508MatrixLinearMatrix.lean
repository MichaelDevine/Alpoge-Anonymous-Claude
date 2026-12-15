module
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.LiftDataInj48Part2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

open Classical in
theorem matrix_linear_prop_of_matrix_det_lem_42 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ)
    {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (h_le_hyp_10888 : 1 ≤ Hn) (diff_on_diff_exists_lem_8 : Real.log Hn ≤ S) {R : ℕ} (y : Fin k → A.M.F) (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R)
    (hfin : ∀ v, A.ConvexMeasureReductionNs2 (y v)) (hρ : (k : ℝ) * R ≤ S) (hB : ∑ v, d.D (y v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ω.ConvexMeasureNs2124 δ fun P => ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : PrimeZmodPrimeStruct P) → ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F,
        dist (A.primeDef_126 P ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254)
            (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
  classical
  have h_nat_deg_eq_hyp_32 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    obtain ⟨u₀, u₁, huv⟩ := id hp
    intro K _
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := matrixDetDef_88 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy hfin Hn hH with hE
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy
  have h_log_le_hyp_294 : E.H = Hn := rfl
  have h_step_hyp_38760 : E.submoduleZmodDef_2 = submoduleZmodDef_2 := rfl
  have h_eq_hyp_752 : ∀ v, E.z v = y v := fun _ => rfl
  have h_step_hyp_40508 : ∑ v, d.D (E.z v) ≤ S := hB
  have h_step_hyp_53190 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_le_hyp_2402 : (E.PolynomialRingsNs1248 : ℝ) ≤ S := by rw [h_eq_hyp_1778]; exact hρ
  have h_lt_hyp_1264 : (0 : ℝ) < Hn := by exact_mod_cast h_le_hyp_10888
  have h_le_hyp_1880 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_10888
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_24526, h_step_hyp_38424⟩ := hA.goodReduction E
  have h_lt_hyp_746 : (0 : ℝ) < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) with hX
  have h_mem_hyp_1612 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have diff_on_diff_exists_lem_8 : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.PolynomialRingsNs1248) = Real.log 2 + Real.log E.H + Real.log E.PolynomialRingsNs1248 := by
          have h_ne_zero_hyp_280 : (0 : ℝ) < E.H := by rw [h_log_le_hyp_294]; exact h_lt_hyp_1264
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_ne_zero_hyp_280.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.PolynomialRingsNs1248 ≤ E.PolynomialRingsNs1248 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [h_log_le_hyp_294]; exact diff_on_diff_exists_lem_8
        linarith
    have h_log_le_hyp_998 : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
      rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by
          have : 0 < E.PolynomialRingsNs1248 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [h_log_le_hyp_294]; exact h_le_hyp_1880
        nlinarith
    have core_arithmetic_prop_lem_2620 : ∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_hyp_53190 h_le_hyp_2402 2
      have h2 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_step_hyp_40508, h2, h3]
    have h_eq_zero_hyp_18 : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + 2000 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := rfl
      _ ≤ 2 * E.PolynomialRingsNs1248 * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 P / δ ^ 2
  have core_arithmetic_eq_zero_lem_46 : ∀ P, 0 ≤ f P := fun P => by have := h_step_hyp_11650 P; positivity
  have h_step_hyp_41832 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.PolynomialRingsNs1248 * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.PolynomialRingsNs1248 / δ ^ 2 * ∑ P ∈ ω.S, IsSumPrimeExistsPred2 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.PolynomialRingsNs1248 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (h_step_hyp_24526 ω.S) (by positivity)
      _ = 16 * E.PolynomialRingsNs1248 * X / δ ^ 2 := by ring
  set F := E.convex_measure_eq_lem_120 (primeDef p) with hF
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω f core_arithmetic_eq_zero_lem_46 (K := 1) one_pos h_step_hyp_41832)
    (core_arithmetic_le_lem_4020 hS hδ h_step_hyp_53190 h_le_hyp_2402 h_mem_hyp_1612 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs polynomial_rings_eq_lem_5442 z
  show dist (A.primeDef_126 P F.matrix_linear_eq_lem_3254) _ ≤ _
  have h_eq_hyp_2212 : 4 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have artin_galois_le_lem_3434 : ∀ v, ((submoduleZmodDef_2 v 0 0 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 ∨ ((submoduleZmodDef_2 v 0 1 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 := by
    intro v
    by_contra hc
    push Not at hc
    have h1 := congrArg (fun x : ℤ => (x : PrimeZmodPrimeStruct P)) ((Matrix.det_fin_two (submoduleZmodDef_2 v)).symm.trans (diff_det_eq_of_matrix_lem_6 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := core_arithmetic_ne_zero_lem_628 (h_nat_deg_eq_hyp_32 (PrimeZmodPrimeStruct P)) polynomial_rings_eq_lem_5442
  have h_step_hyp_39116 : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, core_arithmetic_eq_lem_23794 (artin_galois_le_lem_3434 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [mvpolyPolySumDef_34, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_step_hyp_4994 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 : ℤ) : PrimeZmodPrimeStruct P) = 0 :=
      (CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) P _).2 hdvd
    push_cast at hm
    apply core_arithmetic_eq_lem_23794 (artin_galois_le_lem_3434 v) (hnd v)
    have hw := hnd w
    simp only [mvpolyPolySumDef_34] at hw
    rcases artin_galois_le_lem_3434 w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((submoduleZmodDef_2 v 0 0 : ℤ) : PrimeZmodPrimeStruct P) * hw - (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd w)).1 * hm + ((submoduleZmodDef_2 v 0 1 : ℤ) : PrimeZmodPrimeStruct P) * hw
  obtain ⟨E', h_exp_le_hyp_114⟩ := E.convex_measure_exists_of_prime_lem_4 P h_step_hyp_4994
  have h_step_hyp_34240 : E'.MatrixLinearNs2764 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_nat_deg_eq_hyp_32 (PrimeZmodPrimeStruct P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_step_hyp_39116 v
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, h_step_hyp_38760, matrixMatrixDef_262, mvpolyPolySumDef_34] using this
  have h_step_hyp_5626 : dist (A.primeDef_126 P F) (E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P))) < δ / 2 := by
    have h := (h_step_hyp_38424 P E' h_exp_le_hyp_114).2 p h_step_hyp_34240
    have h0 := dist_nonneg (x := A.primeDef_126 P F) (y := E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)))
    nlinarith only [h, h0, h_eq_hyp_2212, prop_fld_1244]
  let z' : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.primeDef_126 P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.primeDef_126 P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dite_eq_left_iff, dif_pos h]
    rw [hinj h.choose_spec]
  have h_lt_hyp_1960 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s = E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
    rw [convex_measure_eq_lem_7620 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, core_arithmetic_eq_lem_770 E' _ hc0, core_arithmetic_eq_lem_13646 E' h_step_hyp_34240]
    · have := hnd v
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, h_step_hyp_38760, matrixMatrixDef_262, mvpolyPolySumDef_34] using this
    · rw [h_exp_le_hyp_114.2.1 v, hz' v, h_eq_hyp_752 v]
  have h_step_hyp_8962 : mass_2 ((A.res P).M.Sub Unit) = 1 := CoreArithmeticNs24.convex_measure_eq_lem_1214 (A.res P)
  have hGH : dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) := by
    calc dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_lt_hyp_1960]; exact h_step_hyp_5626.le
          · exact sum_eq_zero_lem_60 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have h_abs_sum_le_hyp : (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem = ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem := by
    rw [sum_mem_lem_2038 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_mem_hyp_3636 : dist (A.primeDef_126 P F).matrix_linear_eq_lem_3254 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) +
        |(convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem| := by
    set G := A.primeDef_126 P F
    set H := convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s
    have h1 := FilteredRingGrading.convex_measure_le_lem_2794 h_step_hyp_8962 G.matrix_linear_eq_lem_3254 H
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 h_step_hyp_8962, FilteredRingGrading.convex_measure_eq_zero_lem_532 h_step_hyp_8962] at h1
    have h2 := FilteredRingGrading.abs_le_lem_1176 h_step_hyp_8962 G H
    have h3 := dist_nonneg (x := G.matrix_linear_eq_lem_3254) (y := H.matrix_linear_eq_lem_3254)
    have h4 := dist_nonneg (x := G.matrix_linear_eq_lem_3254) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have core_arithmetic_eq_lem_23628 := abs_nonneg H.integrable_integral_eq_of_tendsto_lem
    have h7 := sq_abs H.integrable_integral_eq_of_tendsto_lem
    have hb2 : dist G.matrix_linear_eq_lem_3254 H.matrix_linear_eq_lem_3254 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have matrix_linear_eq_lem_2406 : dist G.matrix_linear_eq_lem_3254 H ^ 2 ≤ (dist G H + |H.integrable_integral_eq_of_tendsto_lem|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, core_arithmetic_eq_lem_23628]
    nlinarith only [matrix_linear_eq_lem_2406, h4, h5, core_arithmetic_eq_lem_23628]
  calc dist (A.primeDef_126 P F.matrix_linear_eq_lem_3254) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.primeDef_126 P F).matrix_linear_eq_lem_3254 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.core_arithmetic_eq_zero_lem_838]
    _ ≤ dist (A.primeDef_126 P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) +
        |(convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem| := h_mem_hyp_3636
    _ ≤ δ / 2 + ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
        rw [h_abs_sum_le_hyp] at *
        linarith
    _ ≤ ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508
