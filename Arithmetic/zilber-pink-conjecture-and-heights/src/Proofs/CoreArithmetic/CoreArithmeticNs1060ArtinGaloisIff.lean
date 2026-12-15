import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticMem
import Proofs.ComplexAnalytic.PAnalyticDerivEq

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.CoreArithmeticNs1060
open MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.P CoreArithmeticNs1418.CoreArithmeticNs484 Matrix Complex Filter Topology Finset
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
open OptimalSubvarieties (absDef_574 tau_2 submoduleDef_176 tensorLiouvilleDef_74)
open MatrixLinearNs2726 (CoreArithmeticNs2252 CoreArithmeticNs3798 IsMatrixLinearMemPred44)
variable {g r : ℕ}

def artin_galois_iff_lem_86 (o : Option (complexAnalyticDef_106 r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def abs_mem_lem_412 (k : Option (complexAnalyticDef_106 r) × Bool) (T : ArtinGaloisNs1088 (g + r)) : MatrixLinearNs774 g := cond k.2 (submoduleDef_176 T *ᵥ matrix_linear_eq_lem_120 k.1) 0
def core_arithmetic_eq_lem_20546 (k : Option (complexAnalyticDef_106 r) × Bool) (T : ArtinGaloisNs1088 (g + r)) : ℂ := cond k.2 0 (matrix_linear_eq_lem_120 k.1 ⬝ᵥ IsFinrankHasSumSumExistsPred T *ᵥ matrix_linear_eq_lem_120 k.1)

theorem sum_eq_lem_1126 (o : Option (complexAnalyticDef_106 r)) (j : Fin r) : matrix_linear_eq_lem_120 o j = artin_galois_iff_lem_86 o j := by
  cases o
  · rfl
  · simp only [matrix_linear_eq_lem_120, artin_galois_iff_lem_86, Option.elim]; split_ifs <;> rfl

theorem IsCoreArithmeticEqPred2 (o : Option (complexAnalyticDef_106 r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * artin_galois_iff_lem_86 o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [artin_galois_iff_lem_86] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : ArtinGaloisNs1088 (g + r)} (h : MatrixLinearNs2108 T) (k : Option (complexAnalyticDef_106 r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (abs_mem_lem_412 k T i).im) = (tau_2 T).map im *ᵥ α ∧ (∀ i, |(abs_mem_lem_412 k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(core_arithmetic_eq_lem_20546 k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [abs_mem_lem_412, funext_iff], fun i => by simp [abs_mem_lem_412, sq_nonneg], ?_⟩
    have := IsCoreArithmeticEqPred2 o (a := fun i => ∑ j, (IsFinrankHasSumSumExistsPred T i j).re * artin_galois_iff_lem_86 o j) (by positivity) fun i => IsCoreArithmeticEqPred2 o (by positivity) fun j => h1 _ _
    simpa [core_arithmetic_eq_lem_20546, dotProduct, mulVec, sum_eq_lem_1126, mul_comm (artin_galois_iff_lem_86 o _)] using this
  · refine ⟨α *ᵥ artin_galois_iff_lem_86 o, fun j => (IsCoreArithmeticEqPred2 o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [core_arithmetic_eq_lem_20546, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [abs_mem_lem_412, dotProduct, mulVec, sum_eq_lem_1126]
    · simpa [abs_mem_lem_412, dotProduct, mulVec, sum_eq_lem_1126] using IsCoreArithmeticEqPred2 o (a := fun j => (submoduleDef_176 T i j).re) (by positivity) fun j => h1 _ _

theorem matrix_det_prod_ne_zero_lem (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) {T : ArtinGaloisNs1088 (g + r)} (h : MatrixLinearNs2108 T) (k : Option (complexAnalyticDef_106 r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(tau_2 T i j).im| + 1 - (core_arithmetic_eq_lem_20546 k T).im / K ^ 2 ≤ l) :
    IsMatrixAbsExistsPred14 (sym (mvpoly_poly_le_of_submodule_lem (mvpolyPolySuppDef_10 (tau_2 T)) ((K : ℂ)⁻¹ • abs_mem_lem_412 k T) (core_arithmetic_eq_lem_20546 k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := box h k
  have IsMatrixSumEqPred2 : sym (mvpolyPolySuppDef_10 (tau_2 T)) = tau_2 T := matrix_eq_lem_2478 h.2.1.1
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (artin_galois_eq_lem_6632 g _ _ _ (K⁻¹ • α)).2 (IsMatrixSumEqPred2.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [IsMatrixSumEqPred2, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [polynomialRingsDef_766, IsMatrixSumEqPred2]
    linarith

theorem core_arithmetic_eq_lem_12404 (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) {X : Type} {P : (X → ℂ) → Prop} {τ : X → complexAnalyticDef_90 g} {z : X → MatrixLinearNs774 g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : complexAnalyticDef_106 (g + 1)) :
    P fun x => mvpoly_poly_le_of_submodule_lem (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← core_arithmetic_eq_lem_15258 _ h]
  have k := fun x => (artin_galois_eq_lem_6632 g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := core_arithmetic_eq_lem_4174 (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (CoreArithmeticNs2252 I)} {c b : ℕ}

theorem complex_analytic_eq_lem_494 {b' : ℕ} (h : CardStruct90 L c b) (hb : b ≤ b') : CardStruct90 L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem core_arithmetic_prop_of_card_lem_30 (adj : IsMatrixLinearEqZeroPred12) (hb : 16 ≤ b) (h : CardStruct90 L c b) (hL : ∀ f ∈ L, CoreArithmeticNs3798 f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → polynomialRingsDef_1176 I} (hψ : ∀ a, IsPolynomialRingsEqPred1404 (ψ a)) (hq : ∀ a, ∃ q q', CoreArithmeticNs2090 L b q ∧ CoreArithmeticNs2090 L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : CardStruct90 L' (c + 1) b := by
  choose q q' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => core_arithmetic_eq_lem_6902 (sum_mem_lem_2050 _ (core_arithmetic_exists_lem_182 a)) (sum_mem_lem_2050 _ (witt_subspace_eq_lem_336 a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (matrix_linear_ne_zero_lem_334 a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (matrix_linear_ne_zero_lem_334 a x).1

theorem deriv_sum_eq_lem_72 {τ : (I → ℝ) → complexAnalyticDef_90 g} {s : (I → ℝ) → MatrixLinearNs774 g} (h1 : ∀ p, IsPolynomialRingsEqPred1404 fun x => τ x p) (h2 : ∀ k, IsPolynomialRingsEqPred1404 fun x => s x k)
    {f : complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (IsPolynomialRingsEqPred1404 fun x => f (τ x, s x)) ∧ ∀ j,
      (derivDef_70 j fun x => f (τ x, s x)) = fun x => ∑ p, derivDef_70 j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, derivDef_70 j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [derivDef_70, (diff_deriv_eq_lem_14 (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [derivDef_70, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem core_arithmetic_eq_lem_4826 {w : polynomialRingsDef_1176 I} (h : IsPolynomialRingsEqPred1404 w) : (IsPolynomialRingsEqPred1404 fun x => ex (w x / 2)) ∧ ∀ j,
    (derivDef_70 j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * derivDef_70 j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [derivDef_70, (diff_deriv_eq_lem_14 (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, derivDef_70, ex]
  ring

theorem core_arithmetic_le_lem_6802 {M R : ℕ} (tac_step_4 : CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
  have hR : ContainsSpecialLinear R := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ absDef_436 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (core_arithmetic_le_lem_1846 (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans tac_step_4.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (tac_step_4.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.coreArithmeticDef_56 le_rfl
  have g1 : Le 0 R (g + 1) := Le.coreArithmeticDef_56 (tac_step_4.core_arithmetic_le_lem_1050.trans hb)
  have r1 : Le 0 R r := Le.coreArithmeticDef_56 (by omega)
  have matrix_linear_le_lem_2040 : Le 2 R (o + 1) := Le.add ((r1.mul r1).core_arithmetic_le_lem_78 ho) Le.abelian_heights_le_lem_14
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.coreArithmeticDef_56 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 m)) Le.abelian_heights_le_lem_14 : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).core_arithmetic_le_lem_78 hn
  exact ⟨by omega, up (matrix_linear_prop_of_surj_lem_4 hR (Le.mul Le.abelian_heights_le_lem_14 ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (matrix_linear_prop_of_surj_lem_4 hR (((matrix_linear_le_lem_2040.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (matrix_linear_le_lem_2040.mono (k := 6))).mono)⟩

theorem diff_eq_lem_48 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (sum_eq_lem_1098 : IsDetNeZeroPred8) {M : ℕ} (hM : MatrixLinearNs1324 g M) (d : CoreArithmeticNs2062 g M) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) :
    DifferentiableAt ℝ (fun v => mvpolyPolyDef_182 M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), ConvexMeasureDynNs (mvpolyPolySumDef_62 i) := fun i => by cases i; exacts [combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726, combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 _]
  exact (((combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M d.1).matrix_linear_eq_lem_6810 _ (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (t d.2.1) (t d.2.2)) (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 0)) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)).fun_div
    ((combinatorics_graph_lt_lem_464 core_arithmetic_iff_lem_726 hM 0 0).matrix_linear_eq_lem_6810 1 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)) (core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM core_arithmetic_eq_lem_15176 0)).differentiableAt.restrictScalars ℝ

theorem core_arithmetic_eq_lem_21282 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (sum_eq_lem_1098 : IsDetNeZeroPred8) (adj : IsMatrixLinearEqZeroPred12) (cls : IsFinrankPrimeValExistsPred) (h_step_hyp_3546 : NormStruct40) : IsComplexAnalyticEqPred38 := by
  intro core_arithmetic_eq_lem_3076 ch artin_galois_eq_lem_6632 nz coe complex_analytic_subset_lem artin_galois_exists_lem_670 lim g r M b R tac_step_4 hb hr
  classical
  have hM1 : MatrixLinearNs1324 (g + 1) M := ⟨tac_step_4.low, dvd_trans ⟨16, rfl⟩ tac_step_4.dvd⟩
  have hM : MatrixLinearNs1324 g M := ⟨(abs_le_lem_1406 3 (by omega)).trans tac_step_4.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684⟩ := core_arithmetic_eq_lem_3076.2 _ M b tac_step_4
  obtain ⟨I, _, _, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96, h_eq_hyp_5448⟩ := ch g r
  obtain ⟨ν, _, den, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := complex_analytic_subset_lem g M hM
  have cs : ∀ n, Fintype.card (complexAnalyticDef_106 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := core_arithmetic_le_lem_6802 tac_step_4 hb hr mvpolyPolyDef_950 (cs r)
  have MatrixLinearNs1918 : 65536 ≤ R := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hb
  have matrixDef_32 : g + 1 ≤ R := tac_step_4.core_arithmetic_le_lem_1050.trans hb
  have IsMatrixLinearExistsPred124 : M ≤ R := tac_step_4.le.1.trans hb
  have PolynomialRingsNs1248 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R MatrixLinearNs1918
  have matrix_linear_eq_lem_9940 : E 3 b ≤ E 4 R := up (matrix_linear_le_lem_1746 3 hb)
  have matrix_linear_eq_lem_662 : E 4 b ≤ E 4 R := matrix_linear_le_lem_1746 4 hb
  have witt_subspace_eq_lem_2668 : E 4 R ≤ E 8 R := core_arithmetic_le_lem_5820 (by norm_num) R
  have artinGaloisDef_324 : Fintype.card I ≤ 2 * (R * R) := core_arithmetic_le_lem_1694.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at witt_subspace_eq_lem_2668 ⊢
  generalize E 4 R = B at polynomial_rings_not_lem_24 convexMeasureDef_106 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 witt_subspace_eq_lem_2668
  choose Φ cf hΦ using artin_galois_exists_lem_670 g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have IsMatrixSumEqPred2 : ∀ x, sym (mvpolyPolySuppDef_10 (tau_2 (Y x))) = tau_2 (Y x) := fun x => matrix_eq_lem_2478 (h_eventually_hyp_96 x).2.1.1
  have matrix_linear_exists_lem_470 : ∀ x, mvpolyPolySuppDef_10 (tau_2 (Y x)) ∈ ConvexMeasureNs1340 g := fun x => core_arithmetic_eq_lem_3076.1 _ _ ((IsMatrixSumEqPred2 x).symm ▸ (h_eventually_hyp_96 x).2.1)
  have diff_matrix_det_eq_lem : ∀ k x, (mvpolyPolySuppDef_10 (tau_2 (Y x)), (2 * Real.pi * Complex.I) • abs_mem_lem_412 k (Y x)) ∈ absDef_316 g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (h_eventually_hyp_96 x) k; ⟨matrix_linear_exists_lem_470 x, nz g M hM _ (matrix_linear_exists_lem_470 x) _ α a1 ((IsMatrixSumEqPred2 x).symm ▸ a2)⟩
  have abelianHeightsDef_260 : ∀ p, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => mvpolyPolySuppDef_10 (tau_2 (Y x)) p := fun p => IsWittSubspaceLtPred50 _ _
  have complexAnalyticDef_38 : ∀ (z : ℂ) k i, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => (z • abs_mem_lem_412 k (Y x)) i := fun z k i => sum_mem_lem_2050 z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [core_arithmetic_mem_lem_984 _ 0, card_abs_sum_mem_lem_2 univ fun j => core_arithmetic_eq_lem_24750 (IsWittSubspaceLtPred50 _ _) (core_arithmetic_mem_lem_984 0 (matrix_linear_eq_lem_120 o j))])
  have complexAnalyticDef_128 : ∀ k, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => core_arithmetic_eq_lem_20546 k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [card_abs_sum_mem_lem_2 univ fun i => sum_mem_lem_2050 (matrix_linear_eq_lem_120 o i) (card_abs_sum_mem_lem_2 univ fun j => core_arithmetic_eq_lem_24750 (IsWittSubspaceLtPred50 _ _) (core_arithmetic_mem_lem_984 0 (matrix_linear_eq_lem_120 o j))), core_arithmetic_mem_lem_984 _ 0]
  have complexAnalyticDef_66 : ∀ k, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => core_arithmetic_eq_lem_20546 k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using sum_mem_lem_2050 ((K : ℂ) ^ 2)⁻¹ (complexAnalyticDef_128 k)
  have pc := fun k a => deriv_sum_eq_lem_72 (fun p => (core_arithmetic_exists_lem_510 h_step_hyp_3546 (abelianHeightsDef_260 p) y2).1) (fun i => (core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_38 _ k i) y2).1)
    fun x => (prop_fld_68 a).1 _ (diff_matrix_det_eq_lem k x)
  have combinatorics_graph_eq_lem_5482 := fun k => core_arithmetic_eq_lem_4826 (core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_128 k) y2).1
  have hs := fun x k l h => combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_3076.1 _ _ (matrix_det_prod_ne_zero_lem artin_galois_eq_lem_6632 (h_eventually_hyp_96 x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_step_hyp_3546 I (complexAnalyticDef_34 I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (complexAnalyticDef_106 r) × Bool) × CoreArithmeticNs2062 g M) x =>
    ex (core_arithmetic_eq_lem_20546 a.1 (Y x) / 2) * mvpolyPolyDef_182 M a.2 (mvpolyPolySuppDef_10 (tau_2 (Y x)), (2 * Real.pi * Complex.I) • abs_mem_lem_412 a.1 (Y x))
  have s1 : ∀ a : (Option (complexAnalyticDef_106 r) × Bool) × CoreArithmeticNs2062 g M, IsPolynomialRingsEqPred1404 fun x =>
      ex (core_arithmetic_eq_lem_20546 a.1 (Y x) / 2) * mvpolyPolyDef_182 M a.2 (mvpolyPolySuppDef_10 (tau_2 (Y x)), (2 * Real.pi * Complex.I) • abs_mem_lem_412 a.1 (Y x)) :=
    fun a k => ((combinatorics_graph_eq_lem_5482 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have linear_recurrence_eq_lem_486 := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => mvpoly_poly_le_of_submodule_lem (mvpolyPolySuppDef_10 (tau_2 (Y x))) ((K : ℂ)⁻¹ • abs_mem_lem_412 k (Y x)) (core_arithmetic_eq_lem_20546 k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * mvpolyPolyDef_182 M d (v, 0)) _
    (fun a p => Φ a.2 (mvpoly_poly_le_of_submodule_lem (mvpolyPolySuppDef_10 (tau_2 (Y p.1))) ((K : ℂ)⁻¹ • abs_mem_lem_412 a.1 (Y p.1)) (core_arithmetic_eq_lem_20546 a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (complex_analytic_eq_lem_494 t2 matrix_linear_eq_lem_9940) matrix_linear_le_lem_2088 (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul matrixDef_32 matrixDef_32); omega) t1 (fun p => core_arithmetic_mem_lem_1240 (matrix_linear_prop_lem_1706 p) matrix_linear_eq_lem_9940) (fun t => (matrix_linear_lt_lem_352 t).2)
    (fun q k p => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_12404 artin_galois_eq_lem_6632 abelianHeightsDef_260 (complexAnalyticDef_38 _ k) (core_arithmetic_eq_lem_6902 (complexAnalyticDef_66 k) (core_arithmetic_mem_lem_984 _ _)) p) (by omega))
    (fun q a => ⟨sum_mem_lem_2050 _ (card_abs_sum_mem_lem_2 _ fun d => sum_mem_lem_2050 _ (core_arithmetic_mem_lem_1240 (matrix_linear_eq_lem_1684 d) matrix_linear_eq_lem_662)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (diff_eq_lem_48 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM1 d (matrix_linear_lt_lem_352 t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (hΦ a.2 _ _ _).1 (matrix_linear_exists_lem_470 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (core_arithmetic_exists_lem_510 h_step_hyp_3546 (core_arithmetic_eq_lem_12404 artin_galois_eq_lem_6632 abelianHeightsDef_260 (complexAnalyticDef_38 _ a.1) (complexAnalyticDef_66 a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, core_arithmetic_eq_lem_20322.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(tau_2 (Y x) i j).im| + 1 - (core_arithmetic_eq_lem_20546 k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (IsWittSubspaceLtPred50 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_128 k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨matrix_linear_eq_lem_12402 _ (matrix_det_prod_ne_zero_lem artin_galois_eq_lem_6632 (h_eventually_hyp_96 _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := (h_step_hyp_3546 I (complexAnalyticDef_34 I) B 0 0 0).2.2.2.2 (Option (complexAnalyticDef_106 r) × ((CoreArithmeticNs2062 g M ⊕ CoreArithmeticNs2062 g M) ⊕ ν) ⊕ Option (complexAnalyticDef_106 r))
    (Sum.elim (fun a x => Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den a p)⁻¹) a.2
      (mvpolyPolySuppDef_10 (tau_2 (Y x)), (2 * Real.pi * Complex.I) • abs_mem_lem_412 (a.1, true) (Y x))) fun o x => ex (core_arithmetic_eq_lem_20546 (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, CoreArithmeticNs2090 L₁ 1 fun x => log_sum_prod_exists_lem M a (mvpolyPolySuppDef_10 (tau_2 (Y x)), (2 * Real.pi * Complex.I) • abs_mem_lem_412 (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [abs_mem_lem_412, core_arithmetic_eq_lem_20546, cond, smul_zero, show matrix_linear_eq_lem_120 (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, log_sum_prod_exists_lem,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [core_arithmetic_eq_lem_20546, cond, x0, one_mul, log_sum_prod_exists_lem, Sum.elim_inr] using a3 ((o, true), a)
  have linear_recurrence_eq_lem_500 := core_arithmetic_prop_of_card_lem_30 adj (by omega) linear_recurrence_eq_lem_486 (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using convexMeasureDef_106)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (combinatorics_graph_eq_lem_5482 _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, core_arithmetic_mem_lem_1240 (m1 o a) (by omega), core_arithmetic_mem_lem_984 _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_9840 a
        exact ⟨_, _, core_arithmetic_mem_lem_984 _ 1, core_arithmetic_mem_lem_1240 ((h_step_hyp_3546 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (diff_matrix_det_eq_lem _ x)]; exact ⟨core_arithmetic_ne_zero_lem_70 _ (diff_matrix_det_eq_lem _ x), mul_inv_cancel₀ (core_arithmetic_ne_zero_lem_70 _ (diff_matrix_det_eq_lem _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := matrix_linear_mem_lem_244 g M 0 0 hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2
        refine ⟨_, _, core_arithmetic_mem_lem_1240 (card_abs_sum_mem_lem_2 univ fun d => sum_mem_lem_2050 (z d) (a3 ((o, false), d, none, none))) (by omega), core_arithmetic_mem_lem_984 _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : MatrixLinearNs774 g => mvpolyPolySumDef_62 none u * mvpolyPolySumDef_62 none u * complexAnalyticDef_58 0 u) = 1 := funext fun u => by simp [mvpolyPolySumDef_62, complexAnalyticDef_58]
        simp only [abs_mem_lem_412, cond, smul_zero, mvpolyPolyDef_182, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (matrix_linear_exists_lem_470 x)), Sum.elim_inr]
        rw [mul_comm, P.MatrixLinearNs2180, div_self (core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM (matrix_linear_exists_lem_470 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨MatrixLinearNs650, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (core_arithmetic_eq_lem_2402 (combinatoricsGraphDef_634 (core_arithmetic_eq_lem_2402 y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show CoreArithmeticNs2090 L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den a p)⁻¹) a.2)
          (mvpolyPolySuppDef_10 (tau_2 (Y x)), (2 * Real.pi * Complex.I) • abs_mem_lem_412 (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (prop_fld_68 a.2).2 ξ
        rw [funext fun x => p2 _ (diff_matrix_det_eq_lem (a.1, true) x)]
        exact (h_step_hyp_3546 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => matrix_linear_eq_lem_12938 (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_6902 (card_abs_sum_mem_lem_2 _ fun p => core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 c2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (abelianHeightsDef_260 p) y2).2 j)) (d _))
        (card_abs_sum_mem_lem_2 _ fun i => core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 c2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_38 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(combinatorics_graph_eq_lem_5482 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (combinatorics_graph_eq_lem_5482 (o, false)).2 j]
      exact core_arithmetic_mem_lem_1240 (sum_mem_lem_2050 _ (core_arithmetic_eq_lem_24750 (matrix_linear_eq_lem_12938 (.inr o)) (core_arithmetic_eq_lem_20576 c2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_128 _) y2).2 j)))) (by omega))) witt_subspace_eq_lem_2668) (complex_analytic_eq_lem_494 linear_recurrence_eq_lem_500 witt_subspace_eq_lem_2668)
  refine ⟨I, inferInstance, inferInstance, L₂, MatrixLinearNs650, Y, fun x => (P.MatrixLinearNs2180 M (mvpolyPolySuppDef_10 (tau_2 (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (IsWittSubspaceLtPred50 i j) y2).1 0).continuous, h_val_hyp_172,
    fun x => ⟨⟨(h_eventually_hyp_96 x).1, show tau_2 (Y x) ∈ absDef_314 g from IsMatrixSumEqPred2 x ▸ combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (matrix_linear_exists_lem_470 x)⟩, inv_ne_zero (core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM (matrix_linear_exists_lem_470 x) 0)⟩,
    h_eq_hyp_5448 R (hM.1.trans IsMatrixLinearExistsPred124), fun i j => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 c2 (IsWittSubspaceLtPred50 i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 (matrix_linear_eq_lem_12938 (.inr k.1)) (matrix_linear_eq_lem_12938 (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (h_eventually_hyp_96 x).1, Sum.elim_inl, Sum.elim_inr, log_sum_prod_exists_lem, mvpolyPolyDef_182, mvpolyPolySumDef_62, Option.elim, one_mul, abs_mem_lem_412, core_arithmetic_eq_lem_20546, cond]
  ring

end ArtinGaloisNs298.C.CoreArithmeticNs1060
