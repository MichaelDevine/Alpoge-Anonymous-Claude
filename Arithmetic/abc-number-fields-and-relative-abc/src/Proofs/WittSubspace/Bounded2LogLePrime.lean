import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E.CoreArithmeticNs3364 (IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem log_le_of_prime_lem_8 {A : ConvexMeasureReductionNs} {c : ℝ} (hL : CoreArithmeticNs134 A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 p = 0) {T T' : A.M.Sub Unit} (IsPolyCoeffNatDegLePred6 : A.deg_ne_lem T' = A.deg_ne_lem T) :
    A.MatrixLinearNs1182 q p T - Real.log (q : ℕ) * (√(ConvexMeasureNs2062.convexMeasureDef_34 T T') * dist p Chain2.o) ≤ A.MatrixLinearNs1182 q p T' := by
  have h := (hL.twist.IsSumZmodLePred8 q p p hp hp).2.2 T T'
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 diff_on_diff_exists_lem_8
  rw [mul_sub] at hb
  simp only [ConvexMeasureReductionNs.MatrixLinearNs1182, IsPolyCoeffNatDegLePred6]
  linarith

private theorem log_le_of_prime_lem_20 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.coreArithmeticDef_1504 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.core_arithmetic_le_lem_4584 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h_dvd_hyp_98 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_eq_hyp_8048 := (hN.core_arithmetic_le_lem_4584 8).ne'
  have h_eq_hyp_3808 := (hN.core_arithmetic_le_lem_4584 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg diff_on_diff_exists_lem_8 hr0) (by have := hN.core_arithmetic_le_lem_4584 15; positivity)
    _ = K.coreArithmeticDef_1504 7 * K.J := by
        rw [CoreArithmeticNs104.coreArithmeticDef_1504, CoreArithmeticNs104.lam, h_dvd_hyp_98]
        field_simp

private theorem core_arithmetic_le_lem_720 (absDef_436 : CoreArithmeticNs3946) {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ) (hN : K.CoreArithmeticNs1444)
    (hS : WittSubspaceNs8 K dep τ) {T T' : A.M.Sub Unit} {U : coreArithmeticDef_328 K dep}
    (h : a.MatrixLinearNs310 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.MatrixLinearNs310 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (absDef_436 a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_le_hyp_4054 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.core_arithmetic_le_lem_4584 32) (hN.core_arithmetic_le_lem_48 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.core_arithmetic_le_lem_16 zero_le_one (by norm_num)
  have h_le_hyp_10858 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.core_arithmetic_le_lem_4584 30) (hN.core_arithmetic_le_lem_48 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.core_arithmetic_le_lem_4584 32)).le
  linarith

private theorem core_arithmetic_le_lem_3636 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) :
    K.coreArithmeticDef_1504 4 * K.J + K.coreArithmeticDef_1504 7 * K.J + K.coreArithmeticDef_1504 10 * K.J ≤ K.coreArithmeticDef_1504 2 * K.J := by
  have h1 := hN.convex_measure_le_lem_3740 (i := 4) (j := 7) (by norm_num)
  have h2 := hN.convex_measure_le_lem_3740 (i := 7) (j := 10) (by norm_num)
  have h3 := hN.core_arithmetic_le_lem_574 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.convex_measure_lt_lem_126 4
  have h := mul_le_mul_of_nonneg_right (show K.coreArithmeticDef_1504 4 + K.coreArithmeticDef_1504 7 + K.coreArithmeticDef_1504 10 ≤ K.coreArithmeticDef_1504 2 by linarith)
    hN.core_arithmetic_le_lem_4924.le
  rw [add_mul, add_mul] at h
  exact h

theorem core_arithmetic_eq_lem_14240 : IsCoreArithmeticEqPred694 := by
  intro _ absDef_436 absMeasurableDef A n ι _ _ K dep τ a hN hS V z x hz hx h_mem_hyp_3830
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350
  set l := V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have h_step_hyp_62602 : -(K.coreArithmeticDef_1504 4 * K.J) ≤ A.MatrixLinearNs1182 a.q a.Λ T₀ := V.matrix_linear_eq_zero_lem_1696 _ _ _ hb
  have hadm : ∀ w, a.ConvexMeasureNs1540 w → IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_step_hyp_52470 : a.ConvexMeasureNs1540 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := absMeasurableDef a hN hS V
  have matrix_linear_le_lem_796 : ∀ T, A.convexMeasureDef_344 (a.mv 0) T = T := fun T => by
    rw [a.convex_measure_eq_zero_lem_490]
    exact A.arithmeticAction.one Unit T
  have h_step_hyp_38392 : A.ConvexMeasureNs104 T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.prop_fld_1470 0 (hadm 0 h_step_hyp_52470))).1.1
    rwa [matrix_linear_le_lem_796] at this
  have hinv : ∀ g : SchemesCurvesNs400, A.MatrixLinearNs1182 a.q (g • a.Λ) (A.convexMeasureDef_344 g T₀) = A.MatrixLinearNs1182 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_step_hyp_38392
  have IsPolyCoeffNatDegLePred6 : ∀ g : SchemesCurvesNs400, A.deg_ne_lem (A.convexMeasureDef_344 g T₀) = A.deg_ne_lem T₀ := fun g => A.convex_measure_eq_lem_1986 g h_step_hyp_38392
  have hvol : ∀ g : SchemesCurvesNs400, (A.mvpoly_poly_coeff_ne_zero_lem a.q).convex_measure_eq_lem_7024 (g • a.Λ) = 0 :=
    fun g => (A.witt_subspace_eq_lem_2598 a.q g a.Λ).1.trans a.convex_measure_eq_lem_7024
  have hsum := core_arithmetic_le_lem_3636 hN
  have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
  have h_eq_hyp_7116 := hN.convex_measure_lt_lem_126 7
  have h_eq_hyp_4850 := hN.convex_measure_lt_lem_126 10
  have h_eq_hyp_4696 := mul_pos h_eq_hyp_4850 matrix_eq_zero_lem_168
  change -(K.coreArithmeticDef_1504 2 * K.J) ≤ A.MatrixLinearNs1182 a.q (a.mv z • a.Λ) (A.convexMeasureDef_344 (a.mv x.y) T₀)
  rcases h_mem_hyp_3830 with hy | ⟨hy, hst⟩ | ⟨h_step_hyp_21172, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, matrix_linear_le_lem_796]
    have val_fld_5822 := (hv1 (a.mv z) z x.s x.t l hW (a.prop_fld_1470 z (hadm z hz))).2 hst
    have val_fld_2864 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.prop_fld_1470 0 (hadm 0 h_step_hyp_52470))).2 hst
    rw [matrix_linear_le_lem_796] at val_fld_2864
    have hd : ConvexMeasureNs2062.convexMeasureDef_34 (A.convexMeasureDef_344 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      core_arithmetic_le_lem_720 absDef_436 a hN hS val_fld_5822 val_fld_2864
    have hc := log_le_of_prime_lem_8 hL (hvol (a.mv z)) (T := A.convexMeasureDef_344 (a.mv z) T₀) (T' := T₀)
      (IsPolyCoeffNatDegLePred6 (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) Chain2.o = dist a.Λ Chain2.o := by
      calc dist (a.mv z • a.Λ) Chain2.o = dist (a.mv z • a.Λ) (a.mv z • (Chain2.o : A.X a.q)) := by
            rw [(A.witt_subspace_eq_lem_2598 a.q (a.mv z) Chain2.o).2]
        _ = dist a.Λ Chain2.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) Chain2.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.IsSumZmodLePred8
    have hm : Real.log (a.q : ℕ) * (√(ConvexMeasureNs2062.convexMeasureDef_34 (A.convexMeasureDef_344 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) Chain2.o) ≤ K.coreArithmeticDef_1504 7 * K.J := log_le_of_prime_lem_20 hN hd dist_nonneg hlip
    clear hv1 val_fld_5822 val_fld_2864 hlip hdist hinv IsPolyCoeffNatDegLePred6 hvol matrix_linear_le_lem_796 h_step_hyp_38392
    linarith
  · rw [h_step_hyp_21172, a.convex_measure_eq_zero_lem_490, one_smul]
    obtain ⟨h, h_nat_deg_le_hyp_12, hoff⟩ := a.small x.y polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_eq_hyp_1070 := (hv1 h x.y x.s x.t l hW hoff).1
    have h_step_hyp_8726 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.prop_fld_1470 x.y (hadm _ hxa))).1
    have hd : ConvexMeasureNs2062.convexMeasureDef_34 (A.convexMeasureDef_344 h T₀) (A.convexMeasureDef_344 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      core_arithmetic_le_lem_720 absDef_436 a hN hS h_eq_hyp_1070 h_step_hyp_8726
    have hc := log_le_of_prime_lem_8 hL a.convex_measure_eq_lem_7024 (T := A.convexMeasureDef_344 h T₀) (T' := A.convexMeasureDef_344 (a.mv x.y) T₀)
      ((IsPolyCoeffNatDegLePred6 (a.mv x.y)).trans (IsPolyCoeffNatDegLePred6 h).symm)
    have hm := log_le_of_prime_lem_20 hN hd dist_nonneg a.IsSumZmodLePred8
    have matrix_linear_mem_of_ideal_lem_42 := (hL.twist.IsSumZmodLePred8 a.q a.Λ (h • a.Λ) a.convex_measure_eq_lem_7024 (hvol h)).1 (A.convexMeasureDef_344 h T₀)
    rw [hinv, dist_comm] at matrix_linear_mem_of_ideal_lem_42
    have h_cont_hyp_126 := (abs_le.1 matrix_linear_mem_of_ideal_lem_42).1
    clear hv1 h_eq_hyp_1070 h_step_hyp_8726 hoff hinv IsPolyCoeffNatDegLePred6 hvol matrix_linear_le_lem_796 h_step_hyp_38392 matrix_linear_mem_of_ideal_lem_42
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace CoreArithmeticNs648

theorem core_arithmetic_eq_lem_10348 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.CoreArithmeticNs16) * K.val f := by
  simp only [CoreArithmeticNs104.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_le_of_log_lem_10 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_lt_hyp_2238 : (0 : ℝ) < (Q' : ℝ) := (hK.core_arithmetic_le_lem_4584 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.core_arithmetic_le_lem_4924 (hK.core_arithmetic_le_lem_4584 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_lt_hyp_2238).2 h).trans (div_le_div_of_nonneg_left hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_4584 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.core_arithmetic_le_lem_16 hK.core_arithmetic_le_lem_4924.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end CoreArithmeticNs648

theorem core_arithmetic_lt_lem_412 : IsCoreArithmeticEqPred166 := by
  classical
  intro A T K a Q' M coreArithmeticDef_680 y e hK hQ h_eq_hyp_3328 hι hV
  have hN := hK.num
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have diff_on_diff_exists_lem_8 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.val_fld_6678 (Fin coreArithmeticDef_680.length × T.ι) (fun p => y (coreArithmeticDef_680.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul h_eq_hyp_3328 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ coreArithmeticDef_680 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ coreArithmeticDef_680, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + logHeightFinrankDef_2 (y v l)) := by
    intro v core_arithmetic_eq_lem_15176 l
    have hs := (List.mem_iff_get.1 core_arithmetic_eq_lem_15176).choose_spec
    have := hc' ((List.mem_iff_get.1 core_arithmetic_eq_lem_15176).choose, l)
    simp only [hs] at this
    simp only [d, core_arithmetic_eq_lem_15176, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := CoreArithmeticNs648.exp_le_of_log_lem_10 hN hQ polynomial_rings_eq_lem_1442 (e v l) (hV.adm v l).2
    by_cases core_arithmetic_eq_lem_15176 : v ∈ coreArithmeticDef_680
    · exact ((hd v core_arithmetic_eq_lem_15176 l).2.2 I).trans hx
    · simp only [d, core_arithmetic_eq_lem_15176, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.CombinatoricsGraphNs978 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.IsMatrixLinearLePred76 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.core_arithmetic_le_lem_4924.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.CombinatoricsGraphNs978 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diff_on_diff_exists_lem_8
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.CombinatoricsGraphNs978 l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.CombinatoricsGraphNs978 l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg polynomial_rings_eq_lem_1442.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg polynomial_rings_eq_lem_1442.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases core_arithmetic_eq_lem_15176 : v ∈ coreArithmeticDef_680
      · exact (hd v core_arithmetic_eq_lem_15176 l).2.1 hy
      · funext I
        simp only [d, core_arithmetic_eq_lem_15176, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v core_arithmetic_eq_lem_15176
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v core_arithmetic_eq_lem_15176 l).1
    rw [CoreArithmeticNs648.core_arithmetic_eq_lem_10348, ← h1]
    push_cast
    ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace WittSubspaceNs246

variable {ι : Type} {dep : ι → ℕ}

def absDef_224 {R : Type} [One R] (u : ι → R) : MatrixLinearNs1586 dep → R
  | (_, false) => 1
  | (β, true) => u (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)

theorem witt_subspace_prop_lem_874 {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : MatrixLinearNs1586 dep) :
    IsUnit (absDef_224 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrix_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittSubspaceNs46 p))
    (c : σ → WittSubspaceNs46 p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame w) :
    IsFrame (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end WittSubspaceNs246

open WittSubspaceNs246 in
theorem core_arithmetic_eq_lem_20600 : IsCoreArithmeticEqPred2466 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => absDef_224 u α * P.2 (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep) α l),
    matrix_eq_of_prime_lem_24 _ _ (witt_subspace_prop_lem_874 hu) (((hR K).1 (MatrixLinearNs1586 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.matrix_linear_exists_lem dep y fun α l => absDef_224 u α * P.2 (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep) α l)) =
      Matrix.of fun α l => absDef_224 u α * P.2 (coreArithmeticDef_1100 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.matrix_linear_exists_lem, coreArithmeticDef_1100, absDef_224, ← hy]
      ring
    · rfl
  simp only [matrixDef_172, abs_sum_eq_lem_10, CoreArithmeticNs106.IsConvexMeasureExistsPred2, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).IsAbsExistsPred204.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (witt_subspace_prop_lem_874 hu))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

private theorem combinatorics_graph_le_lem_964 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_step_hyp_9322 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have h_le_hyp_11280 : 0 < Q ^ 100 := by positivity
  have h_le_hyp_4984 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ h_le_hyp_11280
  have h_le_hyp_8790 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_le_hyp_14782 : Q ≤ Q ^ 100 := le_self_pow h_step_hyp_9322 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_step_hyp_9322 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_step_hyp_18696 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem combinatorics_graph_le_lem_1370 {J u v x z : ℝ} (hu : 0 < u) (core_arithmetic_eq_lem_15176 : v ≤ u ^ 4) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have h_lt_hyp_562 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ h_lt_hyp_562).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ h_lt_hyp_562, mul_comm J]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 matrix_eq_zero_lem_168
  exact ⟨hx, by linarith, h1⟩

private theorem combinatorics_graph_le_lem_2660 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (h_le_hyp_6780 : 8 * x * u ^ 4 ≤ z) (h_le_hyp_14420 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have h_step_hyp_21172 : 0 ≤ z := le_trans (by positivity) h_le_hyp_6780
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg h_step_hyp_21172 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem combinatorics_graph_eq_lem_2612 : IsCoreArithmeticEqPred1376 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, h_le_hyp_4534, hV, hUt⟩ := hP.prop_fld_278
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨matrix_eq_zero_lem_168, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_le_hyp_1918, h_poly_hyp_18⟩ := combinatorics_graph_le_lem_964 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, h_step_hyp_19148⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have h_le_hyp_6386 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_le_hyp_2052 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_eq_hyp_2426 : (n : ℝ) ≤ U := by exact_mod_cast h_le_hyp_4534.trans h_le_hyp_1918
  have h_le_hyp_10134 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_poly_hyp_18
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have val_fld_5822 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := h_le_hyp_6386.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 := by
    unfold E.CoreArithmeticNs3914.coreArithmeticDef_50
    omega
  have val_fld_6672 : t ^ 4 ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hK).trans hKW
  have h_step_hyp_4640 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_ne_hyp_304 : t ≤ t ^ 2 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have val_fld_6232 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (h_step_hyp_4640.trans h_ne_hyp_304) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := val_fld_6672
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) val_fld_6232
  have h_mem_hyp_1362 : J ≤ V * J := le_mul_of_one_le_left h_lt_hyp_1466 (by linarith)
  have h_le_hyp_1154 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_le_hyp_3800 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_le_hyp_11682 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [coreArithmeticDef_1568, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact combinatorics_graph_le_lem_1370 hu0 hV4 h_lt_hyp_1466 le_rfl (by linarith)
    · exact combinatorics_graph_le_lem_1370 hu0 hV4 h_lt_hyp_1466 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ val_fld_5822 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_2660 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact combinatorics_graph_le_lem_1370 hu0 hV4 h_lt_hyp_1466 h1 h2
  · have hcard : (coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold coreArithmeticDef_1568
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ val_fld_5822 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul h_poly_hyp_18 hp₂
      omega
    have h_card_le_hyp_198 : ((coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have mvpoly_poly_tot_deg_le_lem_206 : 100 * (n : ℝ) * (coreArithmeticDef_1568 p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_card_le_hyp_198 (Nat.cast_nonneg _) (by positivity)
    have core_arithmetic_eq_lem_23628 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_le_hyp_4054 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have polynomial_rings_le_lem_24 : t ≤ t ^ 3 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end
