module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
public import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMatrixMatrix212
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.LiftDataInj48Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs2808

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

set_option maxHeartbeats 800000 in
open Classical in
theorem matrix_linear_prop_of_matrix_det_lem_74 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {δ ε : ℝ}
    (prop_fld_1244 : 0 < δ) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {Hn : ℕ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hfin : ∀ v, A.ConvexMeasureReductionNs2 (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (h_step_hyp_34028 : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.ConvexMeasureNs2124 ε fun P => ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : PrimeZmodPrimeStruct P) → ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F,
        dist (A.primeDef_126 P ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hint).matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : ℚ), (p.2 : ℚ))))
          (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) := by
  classical
  have h_nat_deg_eq_hyp_32 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := matrixDetDef_88 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hint hfin Hn hH with hE
  have hEF : (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hint).matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : ℚ), (p.2 : ℚ)) = E.convex_measure_eq_lem_120 (primeDef p) :=
    convex_measure_eq_lem_3272 _ (convex_measure_ne_zero_of_coprime_lem 0 zero_ne_one hp) (convex_measure_prop_of_matrix_det_lem_2 diff_det_eq_of_matrix_lem_6 hap hp hoff y R hint) (by simp only [primeDef]; ring)
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := convex_measure_eq_of_matrix_det_lem_4 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hint
  have h_eq_hyp_752 : ∀ v, E.z v = y v := fun _ => rfl
  have h_step_hyp_38760 : E.submoduleZmodDef_2 = submoduleZmodDef_2 := rfl
  have h_log_le_hyp_294 : E.H = Hn := rfl
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_24526, h_step_hyp_38424⟩ := hA.goodReduction E
  have h_step_hyp_53190 : (0 : ℝ) ≤ k * R := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_10888
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 P / δ ^ 2
  have core_arithmetic_eq_zero_lem_46 : ∀ P, 0 ≤ f P := fun P => by have := h_step_hyp_11650 P; positivity
  have h_step_hyp_41832 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := h_step_hyp_24526 ω.S
    have hXE : 2 * (E.PolynomialRingsNs1248 : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ≤ X := by
      rw [h_eq_hyp_1778, hX]
      simp only [h_eq_hyp_752, h_log_le_hyp_294]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.PolynomialRingsNs1248 / δ ^ 2 * ∑ P ∈ ω.S, IsSumPrimeExistsPred2 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.PolynomialRingsNs1248 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [h_eq_hyp_1778]; ring
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω f core_arithmetic_eq_zero_lem_46 (K := 1) one_pos h_step_hyp_41832) h_step_hyp_34028 ?_
  intro P _ hfP nd hinj hnd s hs polynomial_rings_eq_lem_5442 z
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
  obtain ⟨E', h_exp_le_hyp_114⟩ := E.convex_measure_exists_of_prime_lem_4 P (by rw [h_step_hyp_38760]; exact h_step_hyp_4994)
  have h_step_hyp_34240 : E'.MatrixLinearNs2764 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_nat_deg_eq_hyp_32 (PrimeZmodPrimeStruct P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_step_hyp_39116 v
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, h_step_hyp_38760, matrixMatrixDef_262, mvpolyPolySumDef_34] using this
  have h_step_hyp_5626 : dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P))) < δ / 2 := by
    have h := (h_step_hyp_38424 P E' h_exp_le_hyp_114).2 p h_step_hyp_34240
    have h0 := dist_nonneg (x := A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (y := E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)))
    nlinarith only [h, h0, h_eq_hyp_2212, prop_fld_1244]
  let z' : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.primeDef_126 P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.primeDef_126 P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_lt_hyp_1960 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s = E'.convex_measure_eq_lem_120 ((p.1 : PrimeZmodPrimeStruct P), (p.2 : PrimeZmodPrimeStruct P)) := by
    rw [convex_measure_eq_lem_7620 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, core_arithmetic_eq_lem_770 E' _ hc0, core_arithmetic_eq_lem_13646 E' h_step_hyp_34240]
    · have := hnd v
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_exp_le_hyp_114.1 v, h_step_hyp_38760, matrixMatrixDef_262, mvpolyPolySumDef_34] using this
    · rw [h_exp_le_hyp_114.2.1 v, hz' v, h_eq_hyp_752 v]
  rw [hEF]
  calc dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [h_lt_hyp_1960]; exact h_step_hyp_5626.le
        · exact sum_eq_zero_lem_60 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem matrix_linear_ne_of_inj_abs_lem (ω : ConvexMeasureNs10) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) {H : ℝ} (h_le_hyp_1782 : 1 ≤ H) (h_le_hyp_1824 : (k : ℝ) ≤ H) (h_step_hyp_12624 : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.ConvexMeasureNs2124 (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := matrix_linear_exists_lem_288.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have h_ne_zero_hyp_1750 : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have h_ne_zero_hyp_854 : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have val_fld_4070 : N₁ * N₂ ≠ 0 := mul_ne_zero h_ne_zero_hyp_1750 h_ne_zero_hyp_854
  have h_log_hyp_370 : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h_log_hyp_282 : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => h_log_hyp_370 _ (h1 v)
  have h_log_eq_hyp_6 : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => h_log_hyp_370 _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact h_step_hyp_12624 v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (h_step_hyp_12624 v) (h_step_hyp_12624 v')
      _ = 2 * H := by ring
  have h_log_le_hyp_632 : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast h_ne_zero_hyp_1750)) (abs_ne_zero.2 (by exact_mod_cast h_ne_zero_hyp_854))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ h_step_hyp_32306 : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ h_step_hyp_32306 : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul h_le_hyp_1824 h_le_hyp_1824 core_arithmetic_exists_lem_758 (by linarith)
      nlinarith
    linarith
  have hM := CoreArithmeticNs1702.convex_measure_dvd_of_log_lem ω val_fld_4070
  have h_le_hyp_6862 : 0 < ω.Λ := ω.val_fld_550
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM (div_le_div_of_nonneg_right h_log_le_hyp_632 h_le_hyp_6862.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem convex_measure_le_lem_2664 {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_ne_zero_hyp_604 : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_eq_hyp_2620 : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos h_ne_zero_hyp_1506 n
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (h_eq_hyp_2620 100) hΛ
  have h_le_hyp_5894 : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ h_ne_zero_hyp_604 hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have h_le_hyp_12794 : 0 ≤ Q ^ 2 := sq_nonneg Q
  have core_arithmetic_eq_lem_23628 : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have core_arithmetic_prop_lem_2620 : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with h_le_hyp_4022 | h_le_hyp_4022
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) h_le_hyp_12794) h_le_hyp_4022
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := h_eq_hyp_2620 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ h_le_hyp_6862 (by positivity)]
  have val_fld_6406 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
  have val_fld_5822 : 2 * T ≤ 2 * G := by linarith
  have h_step_hyp_5170 : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have h_le_hyp_11280 : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := h_eq_hyp_2620 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem matrix_linear_le_lem_776 {G T Λ H : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_ne_zero_hyp_280 : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (pow_pos h_ne_zero_hyp_1506 100) hΛ
  rw [div_le_div_iff₀ h_le_hyp_6862 (by positivity)]
  have h_le_hyp_768 : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ h_ne_zero_hyp_280 (hH.trans h_step_hyp_47444) 3
  have h_step_hyp_50644 : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have h_le_hyp_11280 : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos h_ne_zero_hyp_1506 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end ArtinDedekindLSeries.MatrixLinearNs2808
