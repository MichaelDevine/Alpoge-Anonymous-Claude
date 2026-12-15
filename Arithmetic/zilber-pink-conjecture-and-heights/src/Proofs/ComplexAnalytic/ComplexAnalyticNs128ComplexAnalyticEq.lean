import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticMem

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem complex_analytic_eq_lem_790 {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : CoreArithmeticNs226 R S f g) : CoreArithmeticNs226 R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem complex_analytic_eq_lem_232 (h : CoreArithmeticNs226 R S f g) (e : ∀ x ∈ S, g' x = g x) : CoreArithmeticNs226 R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem val_mem_lem_46 (c : ℂ) : CoreArithmeticNs226 R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem complex_analytic_eq_lem_760 (i : Fin m) (c : ℂ) (h : CoreArithmeticNs226 R S f g) : CoreArithmeticNs226 (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem analytic_eq_of_deriv_lem (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, CoreArithmeticNs226 R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : PolynomialRingsNs1072 R S f := by
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨matrix_linear_eq_lem_6810, fun i j => complex_analytic_eq_lem_232 ((h i).2 j) fun x hx => by rw [fderiv_apply (matrix_linear_eq_lem_6810 x hx).differentiableAt]; rfl⟩
end

theorem matrix_linear_eq_lem_4970 (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem deriv_eq_lem_646 (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (matrix_linear_eq_lem_4970 i z)).cexp'
theorem deriv_eq_lem_514 (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem deriv_eq_lem_706 (z : V a) : AnalyticAt ℂ complexAnalyticDef_42 z := AnalyticAt.pi fun i => deriv_eq_lem_646 _ i z
theorem deriv_abs_eq_lem_8 (z : V a) (j : Fin a) : fderiv ℂ complexAnalyticDef_42 z (Pi.single j 1) = (2 * π * I * complexAnalyticDef_42 z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (deriv_eq_lem_706 z).differentiableAt i) _).symm.trans ((deriv_eq_lem_514 _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [complexAnalyticDef_42]
  · simp [h]
theorem exp_norm_eq_lem_50 (z : V a) (j : Fin a) : (complexAnalyticDef_42 z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, complexAnalyticDef_42]
theorem exp_norm_mem_lem (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem artin_galois_mem_lem_332 {z : V a} (h : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a) : complexAnalyticDef_42 z ∈ MatrixLinearNs1610 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [complexAnalyticDef_42, exp_norm_mem_lem]
  have core_arithmetic_eq_lem_23628 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem complex_analytic_mem_lem_124 {z : V a} (h : z ∈ MatrixLinearNs2108 a) : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a := fun j => by linarith [(h j).2]

def coreArithmeticDef_2528 (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z)) (Fin.append (fun j => (complexAnalyticDef_42 z j)⁻¹) z)

section
variable {f : V a → V m}
theorem complex_analytic_prop_lem_62 {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (complexAnalyticDef_42 z) i) (h2 : ∀ j, P (complexAnalyticDef_42 · j)) (h3 : ∀ j, P fun z => (complexAnalyticDef_42 z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (coreArithmeticDef_2528 f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [coreArithmeticDef_2528, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem complex_analytic_eq_lem_692 (z : V a) (i : Fin m) : coreArithmeticDef_2528 f z ((i.castAdd a).castAdd _) = f (complexAnalyticDef_42 z) i := by simp only [coreArithmeticDef_2528, Fin.append_left]
theorem complex_analytic_eq_lem_1030 (z : V a) (j : Fin a) : coreArithmeticDef_2528 f z ((j.natAdd m).castAdd _) = complexAnalyticDef_42 z j := by simp only [coreArithmeticDef_2528, Fin.append_left, Fin.append_right]
theorem complex_analytic_eq_lem_784 (z : V a) (j : Fin a) : coreArithmeticDef_2528 f z ((j.castAdd a).natAdd _) = (complexAnalyticDef_42 z j)⁻¹ := by simp only [coreArithmeticDef_2528, Fin.append_left, Fin.append_right]
theorem analytic_deriv_eq_lem_4 (z : V a) (j : Fin a) : coreArithmeticDef_2528 f z ((j.natAdd a).natAdd _) = z j := by simp only [coreArithmeticDef_2528, Fin.append_right]

theorem analytic_deriv_eq_lem_6 (h : PolynomialRingsNs1072 R (MatrixLinearNs1610 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (coreArithmeticDef_2528 f · i) (IsPolynomialRingsExistsPred124 (3 / 4) a) ∧
    ∀ j, CoreArithmeticNs226 (R + 1) (IsPolynomialRingsExistsPred124 (3 / 4) a) (coreArithmeticDef_2528 f) fun x => fderiv ℂ (coreArithmeticDef_2528 f · i) x (Pi.single j 1) := by
  refine (complex_analytic_prop_lem_62 (P := fun g => AnalyticOnNhd ℂ g (IsPolynomialRingsExistsPred124 (3 / 4) a) ∧
    ∀ j, CoreArithmeticNs226 (R + 1) (IsPolynomialRingsExistsPred124 (3 / 4) a) (coreArithmeticDef_2528 f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => deriv_eq_lem_646 _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => matrix_linear_eq_lem_4970 i z, fun j => ?_⟩)
  · exact (matrix_linear_eq_lem_4970 i _).comp ((h.1 _ (artin_galois_mem_lem_332 hz)).comp (deriv_eq_lem_706 z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine complex_analytic_eq_lem_232 (complex_analytic_eq_lem_760 ((j.natAdd m).castAdd _) (2 * π * I) (complex_analytic_eq_lem_790 (f := fun z => f (complexAnalyticDef_42 z)) _ complex_analytic_eq_lem_692 le_rfl
      ⟨P, h1, fun z hz => h2 _ (artin_galois_mem_lem_332 hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (artin_galois_mem_lem_332 hz)).differentiableAt
    have e := (deriv_eq_lem_706 z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, complex_analytic_eq_lem_1030]
    simp [deriv_abs_eq_lem_8]
  · exact complex_analytic_eq_lem_232 (complex_analytic_eq_lem_760 ((i.natAdd m).castAdd _) _ (val_mem_lem_46 1)) fun z _ => by rw [complex_analytic_eq_lem_1030]; exact deriv_eq_lem_514 _ i z _
  · simp only [exp_norm_eq_lem_50]
    exact ⟨fun z _ => deriv_eq_lem_646 _ i z, fun j => complex_analytic_eq_lem_232 (complex_analytic_eq_lem_760 ((i.castAdd a).natAdd _) _ (val_mem_lem_46 1)) fun z _ => by
      rw [complex_analytic_eq_lem_784, exp_norm_eq_lem_50]; exact deriv_eq_lem_514 _ i z _⟩
  · exact complex_analytic_eq_lem_232 (val_mem_lem_46 ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem analytic_deriv_eq_lem_2 (h : PolynomialRingsNs1072 R (MatrixLinearNs1610 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (complexAnalyticDef_42 z) i) (IsPolynomialRingsExistsPred124 (3 / 4) a) ∧
    ∀ j, CoreArithmeticNs226 (R + 1) (IsPolynomialRingsExistsPred124 (3 / 4) a) (coreArithmeticDef_2528 f) fun x => fderiv ℂ (fun z => f (complexAnalyticDef_42 z) i) x (Pi.single j 1) := by
  simpa only [complex_analytic_eq_lem_692] using analytic_deriv_eq_lem_6 h ((i.castAdd a).castAdd _)

theorem complex_analytic_eq_lem_118 (j : Fin a) : CoreArithmeticNs226 (R + 1) S (coreArithmeticDef_2528 f) (· j) ∧ CoreArithmeticNs226 (R + 1) S (coreArithmeticDef_2528 f) (complexAnalyticDef_42 · j) ∧ CoreArithmeticNs226 (R + 1) S (coreArithmeticDef_2528 f) fun z => (complexAnalyticDef_42 z j)⁻¹ :=
  ⟨complex_analytic_eq_lem_232 (complex_analytic_eq_lem_760 ((j.natAdd a).natAdd _) 1 (val_mem_lem_46 1)) fun z _ => by rw [analytic_deriv_eq_lem_4, one_mul, mul_one],
    complex_analytic_eq_lem_232 (complex_analytic_eq_lem_760 ((j.natAdd m).castAdd _) 1 (val_mem_lem_46 1)) fun z _ => by rw [complex_analytic_eq_lem_1030, one_mul, mul_one],
    complex_analytic_eq_lem_232 (complex_analytic_eq_lem_760 ((j.castAdd a).natAdd _) 1 (val_mem_lem_46 1)) fun z _ => by rw [complex_analytic_eq_lem_784, one_mul, mul_one]⟩

theorem analytic_eq_lem_4 {G : V a → matrixDef_346 n q} (h : WittSubspaceNs1120 R (fun z => Fin.append (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z)) G) : WittSubspaceNs1120 (R + 1) (coreArithmeticDef_2528 f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => complex_analytic_eq_lem_790 (Fin.castAdd _) (fun z i => by simp only [coreArithmeticDef_2528, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem analytic_eq_lem_22 {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : CoreArithmeticNs226 R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (matrix_linear_eq_lem_4970 i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem complex_analytic_le_lem_4 (η : ℝ) : IsOpen (IsPolynomialRingsExistsPred124 η a) := by
  rw [IsPolynomialRingsExistsPred124, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem complex_analytic_le_lem_38 {G : V a → matrixDef_346 n q} {G' : V a → matrixDef_346 q n} {T : Fin a → CombinatoricsGraphNs978 n} (h : TensorLiouvilleNs16 R G G' T) (hR : R ≤ R') : TensorLiouvilleNs16 R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.matrix_linear_eq_lem_6810,
    fun j => ⟨(h.threeSiteGhzOrWittVar j).1, (h.threeSiteGhzOrWittVar j).2.1, fun i k => ((h.threeSiteGhzOrWittVar j).2.2 i k).trans r⟩, h.convex_measure_exists_lem_240, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.matrixLinearDef_1292 z hz hr i k).1.trans this, (h.matrixLinearDef_1292 z hz hr i k).2.trans this⟩

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_66 {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ MatrixLinearNs2108 a, eval (complexAnalyticDef_42 z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [exp_norm_mem_lem, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem tot_deg_le_of_mvpoly_poly_lem_156 {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : PolynomialRingsNs1074 ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem det_norm_ne_zero_lem_8 {c : CombinatoricsGraphNs978 n} (h : ∀ i k, ‖(c - 1 : CombinatoricsGraphNs978 n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [core_arithmetic_eq_lem_15176] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : CombinatoricsGraphNs978 n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : CombinatoricsGraphNs978 n) i l), show ‖(c - 1 : CombinatoricsGraphNs978 n) i l‖ = ‖c i l - (1 : CombinatoricsGraphNs978 n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem abs_le_of_sum_lem {G : matrixDef_346 n q} {B : matrixDef_346 q n} {κ : CombinatoricsGraphNs978 n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem polynomial_rings_le_lem_1128 {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128

namespace PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128
open Complex Matrix Finset
open CoreArithmeticNs1418 (CoreArithmeticNs2090 CardStruct90 IsPolynomialRingsEqPred1404 derivDef_70 polynomialRingsDef_1176)
open CoreArithmeticNs1418.CoreArithmeticNs484 hiding complexAnalyticDef_42 matrix_linear_eq_zero_of_mvpoly_poly_lem_66
open MatrixLinearNs2726 (CoreArithmeticNs2252 W IsMatrixLinearMemPred44 Chain2)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (CoreArithmeticNs2252 J)} {z : (J → ℝ) → V a}

structure ComplexAnalyticNs18 (L : List (CoreArithmeticNs2252 J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  core_arithmetic_eq_lem_22208 : IsMatrixLinearMemPred44 d L
  matrix_linear_eq_lem_6810 : ContDiff ℝ ω z
  polynomial_rings_eq_lem_3886 : Set.range z = MatrixLinearNs2108 a
  w : ∀ j, CoreArithmeticNs2090 L d (z · j) ∧ (CoreArithmeticNs2090 L d fun t => complexAnalyticDef_42 (z t) j) ∧ (CoreArithmeticNs2090 L d fun t => (complexAnalyticDef_42 (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem ComplexAnalyticNs18.artin_galois_eq_lem_2998 (h : ComplexAnalyticNs18 L z b) (t : J → ℝ) : z t ∈ MatrixLinearNs2108 a := h.polynomial_rings_eq_lem_3886 ▸ Set.mem_range_self t
theorem ComplexAnalyticNs18.up (h : ComplexAnalyticNs18 L z b) {L' : List (CoreArithmeticNs2252 J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : IsMatrixLinearMemPred44 d L') : ComplexAnalyticNs18 L' z d :=
  ⟨hn, h.matrix_linear_eq_lem_6810, h.polynomial_rings_eq_lem_3886, fun j => ⟨core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 hL (h.w j).1) hd, core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 hL (h.w j).2.1) hd, core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 hL (h.w j).2.2.1) hd,
    MatrixLinearNs2726.A.up hd (MatrixLinearNs2726.A.core_arithmetic_prop_lem_12 hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem deriv_sum_eq_of_diff_lem_6 (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(diff_deriv_eq_lem_14 hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem matrix_linear_eq_lem_9940 {w : V a} (h : w ∈ MatrixLinearNs2108 a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem deriv_exp_norm_le_lem (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ MatrixLinearNs2108 a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := deriv_norm_le_of_diff_lem_2 (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := matrix_linear_eq_lem_9940 hz k
  have PolynomialRingsNs1206 := Real.exp_pos (-π * (z t k).im)
  rw [deriv_eq_of_diff_has_deriv_lem d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos PolynomialRingsNs1206,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have abelianHeightsDef_526 := mul_nonneg PolynomialRingsNs1206.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 PolynomialRingsNs1206.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg abelianHeightsDef_526 (sub_nonneg.2 Real.two_le_pi)]

theorem polynomial_rings_eq_lem_1966 (h_step_hyp_3546 : CoreArithmeticNs1418.NormStruct40) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, CoreArithmeticNs2090 L b fun t => F (z t) i) (hg : CoreArithmeticNs226 R S F g) : CoreArithmeticNs2090 L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (h_step_hyp_3546 _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem core_arithmetic_prop_lem_2390 (adj : CoreArithmeticNs1418.IsMatrixLinearEqZeroPred12) (h_step_hyp_3546 : CoreArithmeticNs1418.NormStruct40) (h : ComplexAnalyticNs18 L z b) (hK : CardStruct90 L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : PolynomialRingsNs1072 R (MatrixLinearNs1610 1000 a) f) (hA : ∀ i, CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, CoreArithmeticNs2090 L' b fun t => coreArithmeticDef_2528 f (z t) i) ∧ IsMatrixLinearMemPred44 (3 * (b * b)) L' ∧ CardStruct90 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (h_step_hyp_3546 _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (complexAnalyticDef_42 (z t)) i
  have tb := fun t => complex_analytic_mem_lem_124 (h.artin_galois_eq_lem_2998 t)
  have matrix_linear_eq_lem_6810 : ∀ i, ContDiff ℝ ω fun t => f (complexAnalyticDef_42 (z t)) i := fun i => matrix_linear_eq_lem_10030 (fun t => (analytic_deriv_eq_lem_2 hN i).1 _ (tb t)) h.matrix_linear_eq_lem_6810
  have mvpoly_poly_eq_lem_1986 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → polynomialRingsDef_1176 J, (∀ k, CoreArithmeticNs2090 L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (complexAnalyticDef_42 (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (complexAnalyticDef_42 (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, matrix_linear_le_lem_238⟩, matrix_linear_le_lem_1950⟩ := mvpoly_poly_tot_deg_exists_lem p0 ((tot_deg_le_of_mvpoly_poly_lem_156 p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine sum_exists_lem_6 (P := fun g => CoreArithmeticNs2090 L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨sum_mem_lem_2050 c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (complexAnalyticDef_42 (z t)) (r k))
      (fun k => ⟨core_arithmetic_mem_lem_1240 ((h_step_hyp_3546 _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        matrix_linear_eq_lem_10030 (f := fun w => MvPolynomial.eval (complexAnalyticDef_42 w) (r k)) (fun t => analytic_eq_lem_22 isOpen_univ (fun w _ => deriv_eq_lem_706 w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.matrix_linear_eq_lem_6810⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => matrix_linear_le_lem_238 (matrix_linear_eq_zero_of_mvpoly_poly_lem_66 ?_)⟩
    · rw [matrix_linear_le_lem_1950]
      exact p2 _ (artin_galois_mem_lem_332 (tb t))
    · rw [← h.polynomial_rings_eq_lem_3886]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using Q
  have SchemesCurvesNs286 : ∀ i, CoreArithmeticNs2090 L' b fun t => coreArithmeticDef_2528 f (z t) i := complex_analytic_prop_lem_62 (P := fun g => CoreArithmeticNs2090 L' b fun t => g (z t)) (fun i => core_arithmetic_mem_lem_1240 (a3 i) (by omega))
    (fun j => core_arithmetic_eq_lem_20576 a2 (h.w j).2.1) (fun j => core_arithmetic_eq_lem_20576 a2 (h.w j).2.2.1) fun j => core_arithmetic_eq_lem_20576 a2 (h.w j).1
  refine ⟨L', a2, SchemesCurvesNs286, polynomial_rings_le_lem_1128 (core_arithmetic_eq_lem_2402 h.core_arithmetic_eq_lem_22208 (by omega)) fun i => ⟨fun _ => (matrix_linear_eq_lem_6810 i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.core_arithmetic_eq_lem_22208 u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (matrix_linear_eq_lem_6810 i).of_le le_top) (fun i k => (witt_subspace_eq_lem_336 i k).1) core_arithmetic_exists_lem_182 (fun i => abs_ne_zero_lem_106 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (witt_subspace_eq_lem_336 i _).2).mul ((matrix_linear_eq_lem_6810 i).pow k)) (matrix_linear_ne_zero_lem_334 i)) a1⟩
  rw [show derivDef_70 j (fun t => f (complexAnalyticDef_42 (z t)) i) = _ from funext fun t => deriv_sum_eq_of_diff_lem_6 h.matrix_linear_eq_lem_6810 ((analytic_deriv_eq_lem_2 hN i).1 _ (tb t)).differentiableAt _]
  exact card_abs_sum_mem_lem_2 _ fun k => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 a2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (h.w k).1 h.core_arithmetic_eq_lem_22208).2 j))
    (polynomial_rings_eq_lem_1966 h_step_hyp_3546 tb hR SchemesCurvesNs286 ((analytic_deriv_eq_lem_2 hN i).2 k))) (by omega)

theorem core_arithmetic_prop_lem_2588 (adj : CoreArithmeticNs1418.IsMatrixLinearEqZeroPred12) (lin : CoreArithmeticNs1418.SumStruct4) (h_step_hyp_3546 : CoreArithmeticNs1418.NormStruct40) {L₀ : List (CoreArithmeticNs2252 J)} (h : ComplexAnalyticNs18 L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → matrixDef_346 n q} {β : V a → matrixDef_346 q n} {κ : CombinatoricsGraphNs978 n} {R : ℕ}
    (hR : R ≤ b) (CoreArithmeticNs1898 : AnalyticOnNhd ℂ F (IsPolynomialRingsExistsPred124 (3 / 4) a)) (PolynomialRingsNs2238 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (IsPolynomialRingsExistsPred124 (3 / 4) a)) (hS : WittSubspaceNs1120 R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : CombinatoricsGraphNs978 q) i k)
    (hβ : ∀ i k, CoreArithmeticNs226 b (IsPolynomialRingsExistsPred124 (3 / 4) a) F (β · i k)) (IsMvpolyPolyCardExistsPred10 : ∀ z ∈ MatrixLinearNs2108 a, ∀ i k, ‖(G z * β z - 1 : CombinatoricsGraphNs978 n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : CombinatoricsGraphNs978 n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (sqrtNormIntegralDef : ∀ i, CoreArithmeticNs2090 L b fun t => F (z t) i) (core_arithmetic_le_lem_1308 : IsMatrixLinearMemPred44 (3 * (b * b)) L) (core_arithmetic_le_lem_2090 : CardStruct90 L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, CoreArithmeticNs2090 L' B fun t => G (z t) i k) ∧ IsMatrixLinearMemPred44 B L' ∧ CardStruct90 L' (c + 6) B := by
  have tb := fun t => complex_analytic_mem_lem_124 (h.artin_galois_eq_lem_2998 t)
  have mvpoly_poly_eq_lem_1986 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have polynomial_rings_eq_lem_4406 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have polynomial_rings_eq_lem_3516 : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => det_norm_ne_zero_lem_8 fun i k => (IsMvpolyPolyCardExistsPred10 _ (h.artin_galois_eq_lem_2998 t) i k).1
  have matrixLinearDef_962 := fun t => abs_le_of_sum_lem hκ (n1 t).1
  have h_step_hyp_45924 : ∀ i k, CoreArithmeticNs2090 L (b * b) fun t => β (z t) i k := fun i k => polynomial_rings_eq_lem_1966 h_step_hyp_3546 tb le_rfl sqrtNormIntegralDef (hβ i k)
  have abelianHeightsDef_260 := core_arithmetic_eq_of_matrix_lem_288 (P := fun t => (β (z t))ᵀ) (fun i k => h_step_hyp_45924 k i) fun i k => polynomial_rings_eq_lem_1966 h_step_hyp_3546 tb hR sqrtNormIntegralDef (hΓ i k)
  have complexAnalyticDef_38 := core_arithmetic_eq_of_matrix_lem_288 abelianHeightsDef_260 h_step_hyp_45924
  obtain ⟨L₂, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := core_arithmetic_exists_lem_1192 adj h_step_hyp_3546 (by omega) (by omega) (core_arithmetic_mem_lem_1240 (det_card_eq_lem complexAnalyticDef_38) polynomial_rings_eq_lem_3516) (fun t => (matrixLinearDef_962 t).1)
    (core_arithmetic_eq_lem_2402 core_arithmetic_le_lem_1308 (by omega)) core_arithmetic_le_lem_2090
  obtain ⟨X, h_step_hyp_53746, MatrixLinearNs2698⟩ : ∃ X : (J → ℝ) → matrixDef_346 n q, (∀ i k, CoreArithmeticNs2090 L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (fun i k => core_arithmetic_eq_lem_24750 s2 (core_arithmetic_eq_lem_20576 s1 (core_arithmetic_mem_lem_1240 (card_abs_eq_lem_22 complexAnalyticDef_38 i k) polynomial_rings_eq_lem_3516))) (fun i k => core_arithmetic_eq_lem_20576 s1 (abelianHeightsDef_260 i k)) i k)
      (by omega), fun t => (matrixLinearDef_962 t).2⟩
  have matrix_deriv_coeff_eq_lem : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : CombinatoricsGraphNs978 n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (PolynomialRingsNs2238 i l _ (tb t)).mul (analytic_eq_lem_22 (complex_analytic_le_lem_4 _) CoreArithmeticNs1898 (hβ l k) _ (tb t))
  have matrix_linear_eq_lem_6810 : ∀ i k, IsPolynomialRingsEqPred1404 fun t => (G (z t) * β (z t) : CombinatoricsGraphNs978 n) i k := fun i k _ => (matrix_linear_eq_lem_10030 (fun t => matrix_deriv_coeff_eq_lem t i k) h.matrix_linear_eq_lem_6810).of_le le_top
  choose Ω matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → CombinatoricsGraphNs978 n, O = fun j t => X t *
    ((∑ k, derivDef_70 j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => derivDef_70 j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have IsValIffPred14 : ∀ j i k, CoreArithmeticNs2090 L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 h_step_hyp_53746 (D' := b * b + 3 * (b * b)) (fun i k => core_arithmetic_eq_lem_20576 s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine core_arithmetic_eq_lem_6902 (core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (D := b + b + b * b) (fun i k => ?_) h_step_hyp_45924 i k) (by omega)) ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (h_step_hyp_45924 i k) core_arithmetic_le_lem_1308).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact card_abs_sum_mem_lem_2 _ fun l => core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 l1 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (h.w l).1 h.core_arithmetic_eq_lem_22208).2 j)) (polynomial_rings_eq_lem_1966 h_step_hyp_3546 tb hR sqrtNormIntegralDef (matrix_linear_le_lem_2040 l i k))
  have CoreArithmeticNs1678 : ∀ j t i k, derivDef_70 j (fun t => (G (z t) * β (z t) : CombinatoricsGraphNs978 n) i k) t = (G (z t) * β (z t) * O j t : CombinatoricsGraphNs978 n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, derivDef_70 j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (deriv_sum_eq_of_diff_lem_6 h.matrix_linear_eq_lem_6810 (PolynomialRingsNs2238 i k _ (tb t)).differentiableAt _).trans ?_
      simp only [polynomial_rings_le_lem_1078 _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, derivDef_70]
    rw [hO, ← Matrix.mul_assoc, MatrixLinearNs2698, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact deriv_eq_of_diff_matrix_lem_2 (fun i k => (diff_deriv_eq_lem_14 (PolynomialRingsNs2238 i k _ (tb t)).differentiableAt (h.matrix_linear_eq_lem_6810.differentiable (by simp) t) 0).1)
      (fun i k => ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (h_step_hyp_45924 i k) core_arithmetic_le_lem_1308).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (h_step_hyp_3546 _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : CombinatoricsGraphNs978 n) p.1 p.2
  have polynomial_rings_not_lem_24 : IsMatrixLinearMemPred44 B L₂ := core_arithmetic_eq_lem_2402 witt_subspace_eq_lem_2272 (by omega)
  have CoreArithmeticNs626 : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have matrix_linear_eq_lem_4104 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) polynomial_rings_not_lem_24
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, polynomial_rings_le_lem_1128 polynomial_rings_not_lem_24 fun p => ⟨matrix_linear_eq_lem_6810 _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) witt_subspace_eq_lem_3180 polynomial_rings_not_lem_24
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) matrix_linear_eq_lem_6810 (fun j i k => core_arithmetic_mem_lem_1240 (IsValIffPred14 j i k) (by omega)) CoreArithmeticNs1678
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (MatrixLinearNs2698 t) i k).symm]
    exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (fun i k => a3 (i, k)) (fun i k => core_arithmetic_eq_lem_20576 a2 (h_step_hyp_53746 i k)) i k) (by omega)
  · rw [show derivDef_70 j (fun t => (G (z t) * β (z t) : CombinatoricsGraphNs978 n) p.1 p.2) = _ from funext fun t => CoreArithmeticNs1678 j t _ _]
    exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (fun i k => a3 (i, k)) (fun i k => core_arithmetic_eq_lem_20576 a2 (IsValIffPred14 j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.artin_galois_eq_lem_2998 t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((matrix_linear_eq_lem_9940 (h.artin_galois_eq_lem_2998 t) l).trans (by linarith))⟩
  · rw [deriv_sum_eq_of_diff_lem_6 h.matrix_linear_eq_lem_6810 (matrix_deriv_coeff_eq_lem t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((IsMvpolyPolyCardExistsPred10 _ (h.artin_galois_eq_lem_2998 t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (deriv_exp_norm_le_lem h.matrix_linear_eq_lem_6810 (h.artin_galois_eq_lem_2998 t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem matrix_linear_prop_of_matrix_lem (adj : CoreArithmeticNs1418.IsMatrixLinearEqZeroPred12) (lin : CoreArithmeticNs1418.SumStruct4) (h_step_hyp_3546 : CoreArithmeticNs1418.NormStruct40) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) {R s : ℕ} {ζ : V s} (h : ComplexAnalyticNs18 L z R) (hK : CardStruct90 L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → matrixDef_346 n q} {G' : V a → matrixDef_346 q n} {T : Fin a → CombinatoricsGraphNs978 n} {κ : CombinatoricsGraphNs978 n} (hR : ContainsSpecialLinear R) (hm : m ≤ R)
    (hN : PolynomialRingsNs1072 R (MatrixLinearNs1610 1000 a) f) (hA : ∀ i, CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 1000 a) (f · i)) (hM : TensorLiouvilleNs16 R G G' T)
    (hS : WittSubspaceNs1120 R (fun z => Fin.append (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) (fun z => f (complexAnalyticDef_42 z)) fun z => ((G z)ᵀ * κ * G z : CombinatoricsGraphNs978 q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ IsMatrixLinearMemPred44 B L' ∧ CardStruct90 L' (c + 6) B ∧ (∀ i, CoreArithmeticNs2090 L' B fun t => f (complexAnalyticDef_42 (z t)) i) ∧
      ∀ i k, CoreArithmeticNs2090 L' B fun t => G (z t) i k := by
  have mvpoly_poly_eq_lem_1152 := analytic_eq_of_deriv_lem (analytic_deriv_eq_lem_6 hN)
  obtain ⟨β, h_le_hyp_11092, h_le_hyp_1686⟩ := core_arithmetic_lt_lem_330 (R + 1) a n q _ (coreArithmeticDef_2528 f) G G' T (hR.trans R.le_succ) (complex_analytic_le_lem_38 hM R.le_succ) mvpoly_poly_eq_lem_1152 (analytic_eq_lem_4 hS) complex_analytic_eq_lem_118
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold ContainsSpecialLinear at hR; omega
  have matrix_linear_le_lem_238 : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((polynomial_rings_le_lem_1128 ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 0 0 b 0).2.2 hb)).trans r2)
  have mvpoly_poly_eq_lem_1986 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have polynomial_rings_eq_lem_4406 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : ComplexAnalyticNs18 L z b := h.up (fun _ => id) (by omega) (core_arithmetic_eq_lem_2402 h.core_arithmetic_eq_lem_22208 (by omega))
  have matrixLinearDef_510 := hM.dim
  obtain ⟨L₁, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := core_arithmetic_prop_lem_2390 adj h_step_hyp_3546 h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := core_arithmetic_prop_lem_2588 adj lin h_step_hyp_3546 h' hb matrix_linear_le_lem_238 (by omega) (by omega) r1 mvpoly_poly_eq_lem_1152.1 (fun i k => (hM.matrix_linear_eq_lem_6810 i k).1) (analytic_eq_lem_4 hS) hκ
    (fun i k => complex_analytic_eq_lem_790 _ complex_analytic_eq_lem_692 R.le_succ (hΓ i k)) h_le_hyp_11092 h_le_hyp_1686 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090
  exact ⟨L', fun u hu => linear_recurrence_eq_lem_486 u (l1 u hu), linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, fun i => by
    simpa only [complex_analytic_eq_lem_692] using core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 linear_recurrence_eq_lem_486 (sqrtNormIntegralDef ((i.castAdd a).castAdd _))) (show b ≤ B by omega), linear_recurrence_eq_lem_500⟩

section
variable (e : Fin a ⊕ Fin a → J)
def polynomialRingsDef_766 (j : Fin a) : CoreArithmeticNs2252 J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def matrixLinearDef_10 (t : J → ℝ) : V a := fun j => mvpolyPolyDef_720 (t (e (.inl j))) + polynomialRingsDef_766 e j t * I
def coeff_eq_lem_6 : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def MatrixLinearNs328 (J : Type) [Fintype J] : List (CoreArithmeticNs2252 J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def CoreArithmeticNs180 (J : Type) [Fintype J] : List (CoreArithmeticNs2252 J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ MatrixLinearNs328 J
def LinearRecurrenceNs110 (J : Type) [Fintype J] : List (CoreArithmeticNs2252 J) := (univ.toList.map fun l t => Real.exp (t l)) ++ CoreArithmeticNs180 J
def MatrixLinearNs2616 : List (CoreArithmeticNs2252 J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (coeff_eq_lem_6 p.1 * polynomialRingsDef_766 e p.2 t)) ++ LinearRecurrenceNs110 J

omit [Fintype J] [DecidableEq J] in
theorem coeff_eq_zero_lem_232 (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (MatrixLinearNs2726.A.matrix_linear_mem_of_submodule_matrix_lem_6 l)
omit [DecidableEq J] in
theorem exp_card_mem_lem (j : Fin a) : polynomialRingsDef_766 e j ∈ W (LinearRecurrenceNs110 J) ^ 1 :=
  sub_mem (abelianHeightsDef_260 (matrix_linear_mem_lem_2074 (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (MatrixLinearNs2726.A.matrix_linear_mem_lem_932 (1 / 4))
omit [DecidableEq J] in
theorem card_mem_lem_30 : (MatrixLinearNs2616 e).length = 3 * a + 3 * Fintype.card J := by simp [MatrixLinearNs2616, LinearRecurrenceNs110, CoreArithmeticNs180, MatrixLinearNs328]; ring

theorem complex_analytic_mem_lem_26 : Chain2 13 (MatrixLinearNs2616 e) ∧ ∀ f ∈ MatrixLinearNs2616 e, ContDiff ℝ ω f := by
  have c1 := matrix_linear_mem_of_has_deriv_lem (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (MatrixLinearNs2726.A.matrix_linear_mem_lem_932 1) (MatrixLinearNs2726.A.matrix_linear_mem_lem_20 (coeff_eq_zero_lem_232 l) (coeff_eq_zero_lem_232 l)))
    (fun l t => has_deriv_deriv_eq_lem_12 (by nlinarith [mul_self_nonneg (t l)])) (fun _ => matrix_linear_mem_lem_1922) univ.toList
  have c2 := matrix_linear_mem_of_has_deriv_lem (L := MatrixLinearNs328 J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 coeff_eq_zero_lem_232
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => MatrixLinearNs2726.A.up one_le_two (abelianHeightsDef_260 (List.mem_cons_of_mem _ (matrix_linear_mem_lem_2074 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have matrix_linear_eq_lem_12938 := matrix_linear_mem_of_has_deriv_lem (L := CoreArithmeticNs180 J) (h := Real.exp) c2 coeff_eq_zero_lem_232 (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => MatrixLinearNs2726.A.up one_le_two (abelianHeightsDef_260 List.mem_cons_self)) univ.toList
  exact matrix_linear_mem_of_has_deriv_lem (L := LinearRecurrenceNs110 J) (u := fun (p : Fin 3 × Fin a) t => coeff_eq_lem_6 p.1 * polynomialRingsDef_766 e p.2 t) (h := Real.exp) matrix_linear_eq_lem_12938
    (fun p => Submodule.smul_mem _ (coeff_eq_lem_6 p.1) (exp_card_mem_lem e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => MatrixLinearNs2726.A.up one_le_two (abelianHeightsDef_260 List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem complex_analytic_eq_of_exp_lem {u y : CoreArithmeticNs2252 J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    CoreArithmeticNs2090 L 7 fun t => exp (2 * π * I * (mvpolyPolyDef_720 (u t) + y t * I)) := by
  simp only [exp_eq_lem_20]
  have s : CoreArithmeticNs2090 L 1 fun t => 1 + I * (u t : ℝ) := core_arithmetic_eq_lem_6902 (core_arithmetic_mem_lem_984 1 1) (sum_mem_lem_2050 _ (core_arithmetic_le_lem_1896 hu))
  have r := core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_24750 s s) (core_arithmetic_le_lem_1896 (abelianHeightsDef_260 hw))
  exact core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_24750 r r) (core_arithmetic_le_lem_1896 (abelianHeightsDef_260 he))

omit [Fintype J] [DecidableEq J] in
theorem inj_eq_lem_434 (t : J → ℝ) (j : Fin a) : (matrixLinearDef_10 e t j).re = mvpolyPolyDef_720 (t (e (.inl j))) ∧ (matrixLinearDef_10 e t j).im = polynomialRingsDef_766 e j t := by simp [matrixLinearDef_10]

theorem complex_analytic_eq_of_inj_lem_8 (he : Function.Injective e) : ComplexAnalyticNs18 (MatrixLinearNs2616 e) (matrixLinearDef_10 e) 13 := by
  have val_fld_1812 := fun p => show _ ∈ MatrixLinearNs2616 e from matrix_linear_mem_lem_2074 (fun (p : Fin 3 × Fin a) t => Real.exp (coeff_eq_lem_6 p.1 * polynomialRingsDef_766 e p.2 t)) p
  have m1 := fun l => show _ ∈ MatrixLinearNs2616 e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (matrix_linear_mem_lem_2074 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have coreArithmeticDef_610 : ∀ j, CoreArithmeticNs2090 (MatrixLinearNs2616 e) 1 (matrixLinearDef_10 e · j) := fun j => core_arithmetic_eq_lem_6902 (core_arithmetic_le_lem_1896 (Submodule.smul_mem _ (2 / π) (abelianHeightsDef_260 (List.mem_append_right _
    (List.mem_append_right _ (matrix_linear_mem_lem_2074 (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (core_arithmetic_eq_lem_24750 (core_arithmetic_le_lem_1896 (MatrixLinearNs2726.A.core_arithmetic_prop_lem_12 (List.subset_append_right _ (LinearRecurrenceNs110 J)) (exp_card_mem_lem e j))) (core_arithmetic_mem_lem_984 0 _))
  refine ⟨((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 _ _ _ 0).2.2.2.2.2.2.1 (complex_analytic_mem_lem_26 e).1).1, contDiff_pi.2 fun j => core_arithmetic_le_lem_1208 (complex_analytic_mem_lem_26 e).2 (coreArithmeticDef_610 j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨core_arithmetic_mem_lem_1240 (coreArithmeticDef_610 j) (by norm_num), core_arithmetic_mem_lem_1240 (complex_analytic_eq_of_exp_lem (coeff_eq_zero_lem_232 _) (m1 _) (val_fld_1812 (0, j))) (by norm_num),
      core_arithmetic_mem_lem_1240 ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(inj_eq_lem_434 e t j).1, (inj_eq_lem_434 e t j).2, polynomialRingsDef_766]
    exact ⟨abs_lt_lem_358 _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((inj_eq_lem_434 e t j).1.trans ?_) ((inj_eq_lem_434 e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact matrix_linear_eq_of_abs_lem_20 (h j).1
    · rw [polynomialRingsDef_766, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := complex_analytic_eq_of_exp_lem (L := MatrixLinearNs2616 e) (u := fun t => -t (e (.inl j))) (y := fun t => -polynomialRingsDef_766 e j t) (neg_mem (coeff_eq_zero_lem_232 _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact val_fld_1812 (1, j))
    convert this using 2 with t
    rw [exp_norm_eq_lem_50, matrixLinearDef_10, mvpolyPolyDef_720, mvpolyPolyDef_720, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(inj_eq_lem_434 e _ j).2]
    exact MatrixLinearNs2726.A.up (by norm_num) (abelianHeightsDef_260 (val_fld_1812 (2, j)))
end

theorem exp_inj_abs_le_lem : Function.Injective (matrixLinearDef_10 (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact matrix_linear_eq_lem_7502 ((inj_eq_lem_434 id t j).1.symm.trans (h ▸ (inj_eq_lem_434 id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((inj_eq_lem_434 id t j).2.symm.trans (h ▸ (inj_eq_lem_434 id t' j).2)))

theorem complex_analytic_eq_lem_494 {c' : ℕ} (h : CardStruct90 L c B) (hc : c ≤ c') : CardStruct90 L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 c c' S S).2.1 hc le_rfl)

end PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128
