import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticMem

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418
namespace CoreArithmeticNs484
open MatrixLinearNs2372 Finset Matrix MatrixLinearNs2726.A
open MatrixLinearNs2726 (CoreArithmeticNs2252 W IsMatrixLinearMemPred44)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10)
open scoped ContDiff Real
variable {g : ℕ}

theorem polynomial_rings_eq_lem_5308 {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → ArtinGaloisNs1088 g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : AbelianHeightsNs14 g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem polynomial_rings_eq_lem_5628 {X : Type} {P : (X → ℂ) → Prop} {w : X → complexAnalyticDef_90 g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := core_arithmetic_eq_lem_4174 i j
  simp only [hp]
  exact hw p

theorem deriv_sum_eq_lem_22 {b : ℕ} (hg : g + 14 ≤ b) : IsMatrixLinearMemPred44 b (ConvexMeasureNs386 g) :=
  core_arithmetic_eq_lem_2402 ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 _ _ _ 0).2.2.2.2.2.2.1 (matrix_linear_mem_lem_912 g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → complexAnalyticDef_90 g → ℂ} {ψ : complexAnalyticDef_90 g → complexAnalyticDef_90 g} {δ : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g}
  {G : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ} {s : complexAnalyticDef_90 g → ℂ} {T : (CoreArithmeticNs2664 g → ℝ) → complexAnalyticDef_90 g} {L : List (CoreArithmeticNs2252 (CoreArithmeticNs2664 g))}

theorem deriv_sum_eq_of_diff_lem_4 (MatrixLinearNs862 : ContDiff ℝ ω T) (MatrixLinearNs2504 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sumDef_8 t k) t ξ • δ k (T t))
    {f : complexAnalyticDef_90 g → ℂ} {t : CoreArithmeticNs2664 g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : CoreArithmeticNs2664 g) :
    derivDef_70 j (fun t => f (T t)) t = ∑ k, derivDef_70 j (fun t => sumDef_8 t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [derivDef_70, (diff_deriv_eq_lem_14 hf (MatrixLinearNs862.differentiable (by simp) t) _).2, MatrixLinearNs2504, map_sum]
  simp only [map_smul, smul_eq_mul, derivDef_70]

omit [Fintype ν] in
theorem polynomial_rings_eq_lem_1966 (h_step_hyp_3546 : NormStruct40) (ArtinGaloisNs3102 : ∀ t, T t ∈ ConvexMeasureNs1340 g) (hφ : ∀ a, CoreArithmeticNs2090 L 1 fun t => φ a (T t)) {f : complexAnalyticDef_90 g → ℂ} (hf : CoreArithmeticNs226 φ b f) :
    CoreArithmeticNs2090 L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (ArtinGaloisNs3102 _)]
  exact core_arithmetic_mem_lem_1240 ((h_step_hyp_3546 _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem core_arithmetic_prop_lem_2390 (IsNormNormLePred : PolynomialRingsStruct140) (adj : IsMatrixLinearEqZeroPred12) (h_step_hyp_3546 : NormStruct40) (h : AbelianHeightsStruct182 M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (MatrixLinearNs862 : ContDiff ℝ ω T) (ArtinGaloisNs3102 : ∀ t, T t ∈ ConvexMeasureNs1340 g ∧ T t + ψ (T t) = sumDef_8 t)
    (MatrixLinearNs2504 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sumDef_8 t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ ConvexMeasureNs386 g, u ∈ L) ∧ (∀ a, CoreArithmeticNs2090 L 1 fun t => φ a (T t)) ∧ IsMatrixLinearMemPred44 (3 * b) L ∧ CardStruct90 L 5 B := by
  obtain ⟨L, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (h_step_hyp_3546 _ (ConvexMeasureNs386 g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have matrix_linear_eq_lem_6810 : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => matrix_linear_eq_lem_10030 (fun t => h.matrix_linear_eq_lem_6810 a _ (ArtinGaloisNs3102 t).1) MatrixLinearNs862
  have mvpoly_poly_eq_lem_1986 : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → polynomialRingsDef_1176 (CoreArithmeticNs2664 g), (∀ k, CoreArithmeticNs2090 (ConvexMeasureNs386 g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, matrix_linear_le_lem_238⟩, matrix_linear_le_lem_1950⟩ := mvpoly_poly_tot_deg_exists_lem p0 p1 (show b ≤ B by omega)
    refine sum_exists_lem_6 (fun c _ => sum_mem_lem_2050 c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * sumDef_8 t p)) (R k))
      (fun k => core_arithmetic_mem_lem_1240 ((h_step_hyp_3546 _ (ConvexMeasureNs386 g) 7 b 0 0).2.2.2.1 _ _ (R k) core_arithmetic_eq_lem_7582 (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => matrix_linear_le_lem_238 (matrix_linear_eq_zero_of_mvpoly_poly_lem_66 e)⟩
    rw [matrix_linear_le_lem_1950, ← (ArtinGaloisNs3102 t).2]
    exact p2 _ (ArtinGaloisNs3102 t).1
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using q
  refine ⟨L, a2, a3, polynomial_rings_le_lem_1128 (deriv_sum_eq_lem_22 (by omega)) fun a => ⟨fun _ => (matrix_linear_eq_lem_6810 a).of_le le_top, fun j => ?_⟩,
    adj _ (ConvexMeasureNs386 g) L 4 B ν _ q (by omega) (IsNormNormLePred _ _ B (by omega) ((matrix_linear_le_lem_108 g).trans (by nlinarith))
      (((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 _ _ _ 0).2.2.2.2.2.2.1 (matrix_linear_mem_lem_912 g).1).2.1 _ (by omega))) (fun u hu => (deriv_sum_eq_lem_22 hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (matrix_linear_eq_lem_6810 a).of_le le_top) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 (fun a => abs_ne_zero_lem_106 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (core_arithmetic_le_lem_1208 (matrix_linear_mem_lem_912 g).2 (witt_subspace_eq_lem_336 a _))).mul ((matrix_linear_eq_lem_6810 a).pow k)) (matrix_linear_ne_zero_lem_334 a)) a1⟩
  rw [show derivDef_70 j (fun t => φ a (T t)) = _ from funext fun t => deriv_sum_eq_of_diff_lem_4 MatrixLinearNs862 MatrixLinearNs2504 (h.matrix_linear_eq_lem_6810 a _ (ArtinGaloisNs3102 t).1).differentiableAt j]
  exact card_abs_sum_mem_lem_2 _ fun k => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 a2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (core_arithmetic_eq_lem_20082 k) (deriv_sum_eq_lem_22 hg)).2 j))
    (polynomial_rings_eq_lem_1966 h_step_hyp_3546 (fun t => (ArtinGaloisNs3102 t).1) a3 (h.tac_step_34 a k))) (by omega)

def lin_indep_exists_lem (g : ℕ) : CoreArithmeticNs1322 g ⊕ (Fin g × Fin g) ⊕ Fin g → CoreArithmeticNs2252 (CoreArithmeticNs2664 g) :=
  Sum.elim matrixDef_400 (Sum.elim (fun p => nu_2 p.1 p.2) fun k => complexAnalyticDef_42 (k + 1))

theorem abs_le_lem_2058 (l : CoreArithmeticNs1322 g ⊕ (Fin g × Fin g) ⊕ Fin g) : lin_indep_exists_lem g l ∈ W (ConvexMeasureNs386 g) ^ (g + 1) ∧ ∀ t, |lin_indep_exists_lem g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨MatrixLinearNs2726.A.up (by omega) (matrix_linear_le_lem_2234 (submodule_mem_lem_370 (.inl p))), fun t => (abs_lt_lem_358 _).le.trans c⟩
  · exact ⟨MatrixLinearNs2726.A.up (by omega) (matrix_linear_le_lem_2234 (convex_measure_eq_zero_lem_1016 p.1 p.2)), fun t => ((threeSiteGhzOrWittVar t).le _ _).trans c⟩
  · exact ⟨MatrixLinearNs2726.A.up (by omega) (matrix_linear_le_lem_2234 (artin_galois_mem_lem_332 (k + 1))), fun t => (abs_of_pos (abs_le_lem_782 _ t)).trans_le
      ((abs_le_lem_2116 (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem core_arithmetic_prop_lem_2588 (lin : SumStruct4) (h_step_hyp_3546 : NormStruct40) (h : AbelianHeightsStruct182 M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : polynomial_rings_eq_lem_2 g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (MatrixLinearNs862 : ContDiff ℝ ω T) (ArtinGaloisNs3102 : ∀ t, T t ∈ ConvexMeasureNs1340 g ∧ T t + ψ (T t) = sumDef_8 t)
    (MatrixLinearNs2504 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sumDef_8 t k) t ξ • δ k (T t))
    (MatrixLinearNs1736 : ∀ t ξ, normSumDef_16 (T t) (fderiv ℝ T t ξ) ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (lin_indep_exists_lem g l) t ξ|)
    (l1 : ∀ u ∈ ConvexMeasureNs386 g, u ∈ L) (sqrtNormIntegralDef : ∀ a, CoreArithmeticNs2090 L 1 fun t => φ a (T t)) (core_arithmetic_le_lem_1308 : IsMatrixLinearMemPred44 (3 * b) L) (core_arithmetic_le_lem_2090 : CardStruct90 L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', CoreArithmeticNs2090 L' 4 fun t => G (T t) a a') ∧ IsMatrixLinearMemPred44 (4 * b) L' ∧ CardStruct90 L' 9 B := by
  have mvpoly_poly_eq_lem_1986 : 16 * b ≤ B := by nlinarith
  have core_arithmetic_le_lem_3520 : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (CoreArithmeticNs2664 g → ℝ) → AbelianHeightsNs14 g ℂ, P = fun t => fromBlocks 1 (sym (sumDef_8 t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (CoreArithmeticNs2664 g → ℝ) → AbelianHeightsNs14 g ℂ, N = fun t => fromBlocks 1 (-sym (sumDef_8 t)) 0 1 := ⟨_, rfl⟩
  have IsMvpolyPolyCardExistsPred10 : ∀ i j, WittSubspaceNs282 (fun _ => b) fun v => C v i j := hC ▸ h.IsMvpolyPolyCardExistsPred10
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, matrix_eq_lem_1182, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (ArtinGaloisNs3102 t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (ArtinGaloisNs3102 t).2, hC]
  have PolynomialRingsNs922 : ∀ i j, CoreArithmeticNs2090 (ConvexMeasureNs386 g) 3 fun t => P t i j := hP ▸ polynomial_rings_eq_lem_5308 (core_arithmetic_mem_lem_984 3) (polynomial_rings_eq_lem_5628 core_arithmetic_eq_lem_20082)
  have CombinatoricsGraphNs300 : ∀ i j, CoreArithmeticNs2090 (ConvexMeasureNs386 g) 3 fun t => N t i j := hN ▸ polynomial_rings_eq_lem_5308 (core_arithmetic_mem_lem_984 3) fun i j => core_arithmetic_eq_lem_12706 (polynomial_rings_eq_lem_5628 core_arithmetic_eq_lem_20082 i j)
  have ArtinGaloisNs636 : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (IsMvpolyPolyCardExistsPred10 i k _ (ArtinGaloisNs3102 t).1).1.differentiableAt.fun_mul
      (polynomial_rings_eq_lem_5308 (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (polynomial_rings_eq_lem_5628 (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (ArtinGaloisNs3102 t).1).1.differentiableAt) k j)
  have matrix_linear_eq_lem_6810 : ∀ i j, IsPolynomialRingsEqPred1404 fun t => C (T t) i j := fun i j _ => (matrix_linear_eq_lem_10030 (fun t => (IsMvpolyPolyCardExistsPred10 i j _ (ArtinGaloisNs3102 t).1).1) MatrixLinearNs862).of_le le_top
  choose Ω matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using h.lin
  obtain ⟨O, hO⟩ : ∃ O : CoreArithmeticNs2664 g → (CoreArithmeticNs2664 g → ℝ) → AbelianHeightsNs14 g ℂ, O = fun j t => P t *
    ((∑ k, derivDef_70 j (fun t => sumDef_8 t k) t • Ω k (T t)) * N t + of fun a a' => derivDef_70 j (fun t => N t a a') t) := ⟨_, rfl⟩
  have IsValIffPred14 : ∀ j a a', CoreArithmeticNs2090 L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (fun a a' => core_arithmetic_eq_lem_20576 l1 (PolynomialRingsNs922 a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine core_arithmetic_eq_lem_6902 (core_arithmetic_eq_of_matrix_lem_288 (fun a a' => ?_) (fun a a' => core_arithmetic_eq_lem_20576 l1 (CombinatoricsGraphNs300 a a')) a a')
      (core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 l1 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (CombinatoricsGraphNs300 a a') (deriv_sum_eq_lem_22 hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact card_abs_sum_mem_lem_2 _ fun k => core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 l1 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (core_arithmetic_eq_lem_20082 k) (deriv_sum_eq_lem_22 hg)).2 j))
      (polynomial_rings_eq_lem_1966 h_step_hyp_3546 (fun t => (ArtinGaloisNs3102 t).1) sqrtNormIntegralDef (matrix_linear_le_lem_2040 k a a'))
  have CoreArithmeticNs1678 : ∀ j t a a', derivDef_70 j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, derivDef_70 j (fun t => sumDef_8 t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (deriv_sum_eq_of_diff_lem_4 MatrixLinearNs862 MatrixLinearNs2504 (ArtinGaloisNs636 t a a') j).trans ?_
      simp only [polynomial_rings_le_lem_1078 _ _ (ArtinGaloisNs3102 t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact deriv_eq_of_diff_matrix_lem_2 (fun a a' => (diff_deriv_eq_lem_14 (ArtinGaloisNs636 t a a') (MatrixLinearNs862.differentiable (by simp) t) 0).1)
      (fun a a' => (core_arithmetic_le_lem_1208 (matrix_linear_mem_lem_912 g).2 (CombinatoricsGraphNs300 a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => matrix_norm_le_lem (b := b) (Matrix.ext fun i j => abs_exists_lem_256 (T t + ψ (T t)) j i) (h.sp _ (ArtinGaloisNs3102 t).1).1
    fun i j => (h.IsMvpolyPolyCardExistsPred10 i j _ (ArtinGaloisNs3102 t).1).2.1
  obtain ⟨L', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (h_step_hyp_3546 _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have matrix_linear_le_lem_368 := card_le_lem_406 g
  have matrix_linear_eq_lem_4104 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h_eq_hyp_6982 : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, polynomial_rings_le_lem_1128 (core_arithmetic_eq_lem_2402 core_arithmetic_le_lem_1308 (by omega)) fun p => ⟨matrix_linear_eq_lem_6810 _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (lin_indep_exists_lem g) (by omega) (by omega) core_arithmetic_le_lem_2090 (core_arithmetic_eq_lem_2402 core_arithmetic_le_lem_1308 (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) matrix_linear_eq_lem_6810
      (fun j a a' => core_arithmetic_mem_lem_1240 (IsValIffPred14 j a a') (by omega)) CoreArithmeticNs1678
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(IsMvpolyPolyCardExistsPred10 a a' _ (ArtinGaloisNs3102 t).1).2.1.trans core_arithmetic_le_lem_3520, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨MatrixLinearNs2726.A.up (by omega) (core_arithmetic_prop_lem_12 l1 (abs_le_lem_2058 l).1), fun t => ((abs_le_lem_2058 l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact core_arithmetic_eq_of_matrix_lem_288 (fun a a' => a3 (a, a')) (fun a a' => core_arithmetic_eq_lem_20576 a2 (core_arithmetic_eq_lem_20576 l1 (PolynomialRingsNs922 a a'))) a a'
  · rw [show derivDef_70 j (fun t => C (T t) p.1 p.2) = _ from funext fun t => CoreArithmeticNs1678 j t _ _]
    exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (fun a a' => a3 (a, a')) (fun a a' => core_arithmetic_eq_lem_20576 a2 (IsValIffPred14 j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(core_arithmetic_le_lem_370 g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(diff_deriv_eq_lem_14 (IsMvpolyPolyCardExistsPred10 a a' _ (ArtinGaloisNs3102 t).1).1.differentiableAt (MatrixLinearNs862.differentiable (by simp) t) ξ).2]
    refine ((IsMvpolyPolyCardExistsPred10 a a' _ (ArtinGaloisNs3102 t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (MatrixLinearNs1736 t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans h_eq_hyp_6982) (sum_nonneg fun _ _ => abs_nonneg _)

theorem polynomial_rings_le_lem_496 (h : absDef_436 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ polynomial_rings_eq_lem_2 g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : polynomial_rings_eq_lem_2 g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : ContainsSpecialLinear b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < polynomial_rings_eq_lem_2 g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.coreArithmeticDef_56 le_rfl
  exact ⟨by nlinarith, h2, matrix_linear_prop_of_surj_lem_4 h3 (Le.mul Le.abelian_heights_le_lem_14 (a.mul a)).mono, matrix_linear_prop_of_surj_lem_4 h3 (a.pow Le.abelian_heights_le_lem_14).mono⟩

end CoreArithmeticNs484
open CoreArithmeticNs484

theorem polynomial_rings_eq_lem_5484 (IsNormNormLePred : PolynomialRingsStruct140) (adj : IsMatrixLinearEqZeroPred12) (lin : SumStruct4) (cls : IsFinrankPrimeValExistsPred) (h_step_hyp_3546 : NormStruct40) : IsDiffOnDiffCardEqZeroPred := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := polynomial_rings_le_lem_496 hb
  generalize E 1 b = B at convexMeasureDef_106 polynomial_rings_le_lem_1608 ⊢
  have mvpoly_poly_eq_lem_1986 : 16 * b ≤ B := by nlinarith
  obtain ⟨T, MatrixLinearNs862, ArtinGaloisNs3102, matrixLinearDef_1426, MatrixLinearNs2504, MatrixLinearNs1736⟩ := core_arithmetic_eq_lem_236 h.small h.dual
  obtain ⟨L₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := core_arithmetic_prop_lem_2390 IsNormNormLePred adj h_step_hyp_3546 h n1 convexMeasureDef_106 MatrixLinearNs862 ArtinGaloisNs3102 MatrixLinearNs2504
  obtain ⟨L₂, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := core_arithmetic_prop_lem_2588 lin h_step_hyp_3546 h n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 MatrixLinearNs862 ArtinGaloisNs3102 MatrixLinearNs2504 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (lin_indep_exists_lem g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    MatrixLinearNs1736 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 polynomial_rings_le_lem_1128
  have g2 : ∀ i j, CoreArithmeticNs2090 L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (ArtinGaloisNs3102 t).1).2
  obtain ⟨L₃, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := core_arithmetic_exists_lem_1192 adj h_step_hyp_3546 (by omega) (show 4 * b ≤ B by omega)
    (core_arithmetic_mem_lem_1240 (det_card_eq_lem g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (core_arithmetic_eq_lem_2402 d3 (by omega)) fun κ _ _ n e S H P u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 h_lt_hyp_1872 =>
    (core_arithmetic_le_lem_3474 κ n e S H P u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 h_lt_hyp_1872).trans ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have matrix_linear_le_lem_368 := card_le_lem_406 g
  refine ⟨CoreArithmeticNs2664 g, inferInstance, inferInstance, L₃, K, fun t => MatrixLinearNs2372.MatrixLinearNs1428.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (polynomial_rings_eq_lem_5628 (P := Continuous) fun p =>
      (continuous_apply p).comp MatrixLinearNs862.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, matrix_eq_lem_2348 ?_ fun m hm => ?_⟩, ?_⟩, matrixLinearDef_1426,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (core_arithmetic_eq_lem_15258 _ p.2).symm.trans ((congrFun₂ e _ _).trans (core_arithmetic_eq_lem_15258 _ p.2))
    have e2 : sumDef_8 t = sumDef_8 t' := by rw [← (ArtinGaloisNs3102 t).2, ← (ArtinGaloisNs3102 t').2, e1]
    exact matrix_linear_eq_lem_11226 (fun p => by rw [← core_arithmetic_eq_lem_3148, ← core_arithmetic_eq_lem_3148, e2]) fun i j l =>
      (core_arithmetic_le_lem_826 t ⟨(i, j), l⟩).symm.trans (e2 ▸ core_arithmetic_le_lem_826 t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => abs_exists_lem_256 _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (abs_exists_lem_256 _ j i)
  · have MatrixLinearNs996 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by linarith [(core_arithmetic_le_lem_370 g).2.2.2]
    exact (mul_pos_iff_of_pos_left MatrixLinearNs996).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left MatrixLinearNs996).1    (one_pos.trans ((ArtinGaloisNs3102 t).1.1 i))).le (sq_nonneg _)).trans_lt ((ArtinGaloisNs3102 t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, MatrixLinearNs2372.MatrixLinearNs1428.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 d2 (core_arithmetic_eq_lem_20576 d1 (core_arithmetic_eq_of_matrix_lem_288 (fun i j => c2 (.inl i) (.inr j)) (card_abs_eq_lem_22 g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 c
    simp only [if_neg (k _ (ArtinGaloisNs3102 _).1).1, ← (k _ (ArtinGaloisNs3102 _).1).2]
    exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 d1 (core_arithmetic_eq_lem_20576 c1 (a2 a))) (by omega)

end CoreArithmeticNs1418
