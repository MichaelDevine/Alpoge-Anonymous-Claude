import Proofs.PolynomialRings.PolynomialRingsNs1960CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs668MvpolyPoly1312

noncomputable section

open Metric

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2896

open Arithmetic2.Hyperbolic.PolynomialRingsNs668 Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1960

variable {N n R P : ℕ}

private theorem matrix_linear_eq_lem_2988 (v : Space2 n) : matrixNormSumDef v = (star v ⬝ᵥ v).re := by
  simp only [matrixNormSumDef, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem matrix_linear_ne_zero_lem_214 (v : Space2 N) : star v ⬝ᵥ v = (matrixNormSumDef v : ℂ) := by
  simp only [matrixNormSumDef, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

theorem matrix_linear_eq_of_matrix_lem_520 (M : Matrix (Fin n) (Fin n) ℂ) (w : Space2 n) :
    matrixNormSumDef (M.mulVec w) = convexMeasureDef_116 (M.conjTranspose * M) w := by
  rw [matrix_linear_eq_lem_2988, convexMeasureDef_116, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem matrix_linear_eq_of_matrix_lem_496 (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : Space2 n) : convexMeasureDef_116 (s.conjTranspose * h * s) w = convexMeasureDef_116 h (s.mulVec w) := by
  simp only [convexMeasureDef_116]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem matrix_linear_eq_lem_9236 (y V : Space2 N) (l : Fin N) :
    mvpolyPolyDef_1312 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (matrixNormSumDef y : ℂ)) := by
  simp only [mvpolyPolyDef_1312, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem matrix_linear_ne_zero_lem_654 {y : Space2 N} (hy : y ≠ 0) (l : Fin N) : mvpolyPolyDef_1312 y l ⬝ᵥ y = 0 := by
  have hm : (matrixNormSumDef y : ℂ) ≠ 0 := by exact_mod_cast (tensor_liouville_lt_lem_26 hy).ne'
  rw [matrix_linear_eq_lem_9236, matrix_linear_ne_zero_lem_214, div_self hm, mul_one, sub_self]

private theorem norm_sum_eq_lem_30 {y : Space2 N} (hy : y ≠ 0) (V : Space2 N) :
    matrixNormDef y V = (∑ l, ‖mvpolyPolyDef_1312 y l ⬝ᵥ V‖ ^ 2) / matrixNormSumDef y := by
  have hm := tensor_liouville_lt_lem_26 hy
  have matrix_eq_lem_588 : (matrixNormSumDef y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖mvpolyPolyDef_1312 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (matrixNormSumDef V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (matrixNormSumDef y : ℂ) := by
    rw [← matrix_linear_ne_zero_lem_214 V]
    push_cast
    simp_rw [matrix_linear_eq_lem_9236, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (matrixNormSumDef y : ℂ) := matrix_linear_ne_zero_lem_214 y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (matrixNormSumDef y : ℂ))) *
        (V l - y l * (p / (matrixNormSumDef y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (matrixNormSumDef y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (matrixNormSumDef y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (matrixNormSumDef y : ℂ)) * (p / (matrixNormSumDef y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have artin_galois_eq_lem_4258 : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [artin_galois_eq_lem_4258]
    field_simp
    ring
  have artin_galois_eq_lem_4406 : (∑ l, ‖mvpolyPolyDef_1312 y l ⬝ᵥ V‖ ^ 2 : ℝ) = matrixNormSumDef V - ‖star y ⬝ᵥ V‖ ^ 2 / matrixNormSumDef y := by
    exact_mod_cast key
  rw [artin_galois_eq_lem_4406, matrixNormDef]
  field_simp

theorem sum_eq_of_mvpoly_poly_lem_66 {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (u : Fin K → ℂ)
    (b : Fin K → Space2 R) : schemes_curves_prop_lem_8 σ y (∑ a, u a • b a) = ∑ a, u a • schemes_curves_prop_lem_8 σ y (b a) := by
  funext l
  simp only [schemes_curves_prop_lem_8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem mvpoly_poly_eq_lem_620 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (i : Fin R) :
    schemes_curves_prop_lem_8 σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [schemes_curves_prop_lem_8, Pi.single_apply]

theorem lin_indep_prop_lem_96 {k m : ℕ} {v : Fin k → Space2 m} {L : Fin k → Space2 m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem matrix_linear_prop_lem_1232 {C : Pair N n} {T : ℝ} {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.LinearRecurrenceNs4 (X z) (c z) :=
  ⟨(hX.1 z hz).1, lin_indep_prop_lem_96 (hX.1 z hz).2⟩

theorem mvpoly_poly_sum_eq_lem_44 (hPL : IsSumIffPred8) {C : Pair N n} {T : ℝ} {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.mvpolyPolyCoeffDef (X z) (c z) 0 + ∑ k, combinatorics_graph_eq_of_finrank_lem C.value L X z i k • schemes_curves_prop_lem_8 C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, combinatorics_graph_eq_of_finrank_lem C.value L X z i k • schemes_curves_prop_lem_8 C.field (X z) (c z k) := by
  have h_sum_hyp_218 := (hX.1 z hz).2
  obtain ⟨a₀, a, core_arithmetic_eq_lem_15176, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (matrix_linear_prop_lem_1232 hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = combinatorics_graph_eq_of_finrank_lem C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) core_arithmetic_eq_lem_15176
    have h2 : ∀ j, L z k.succ ⬝ᵥ schemes_curves_prop_lem_8 C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.mvpolyPolyCoeffDef, Fin.succ_inj] using h_sum_hyp_218 k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, h_sum_hyp_218 k.succ 0, mvpoly_poly_eq_lem_620] at h1
    simpa [combinatorics_graph_eq_of_finrank_lem, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← mvpoly_poly_eq_lem_620, core_arithmetic_eq_lem_15176]
    simp only [ha]
  · rw [← mvpoly_poly_eq_lem_620, hf]
    simp only [ha]

theorem mvpoly_poly_eq_lem_1898 (hPL : IsSumIffPred8) {C : Pair N n} {T : ℝ} {X : ℂ → Space2 N}
    {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : Space2 N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (combinatorics_graph_eq_of_finrank_lem C.value L X z).mulVec fun k => ζ ⬝ᵥ schemes_curves_prop_lem_8 C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := mvpoly_poly_sum_eq_lem_44 hPL hX hz i
  show _ = ∑ k, combinatorics_graph_eq_of_finrank_lem C.value L X z i k * (ζ ⬝ᵥ schemes_curves_prop_lem_8 C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem mvpoly_poly_eq_lem_1382 (hPL : IsSumIffPred8) {C : Pair N n} {T : ℝ} {X : ℂ → Space2 N}
    {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : Space2 C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (combinatorics_graph_eq_of_finrank_lem C.value L X z).mulVec fun k => ξ ⬝ᵥ schemes_curves_prop_lem_8 C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, core_arithmetic_eq_lem_15176, -⟩ := mvpoly_poly_sum_eq_lem_44 hPL hX hz i
  show _ = ∑ k, combinatorics_graph_eq_of_finrank_lem C.value L X z i k * (ξ ⬝ᵥ schemes_curves_prop_lem_8 C.value (X z) (c z k))
  have h0 : C.mvpolyPolyCoeffDef (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [core_arithmetic_eq_lem_15176, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem matrix_eq_lem_2620 {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space2 C.R) (z : ℂ)
    (y ζ : Space2 N) : (fun j => ζ ⬝ᵥ schemes_curves_prop_lem_8 C.field y (finrankSubmoduleSubmoduleDef U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ schemes_curves_prop_lem_8 C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ schemes_curves_prop_lem_8 C.field y (c z a))
  simp only [finrankSubmoduleSubmoduleDef, sum_eq_of_mvpoly_poly_lem_66, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem matrix_sum_eq_lem_144 {C : Pair N n} {X : ℂ → Space2 N} {z : ℂ} (h_step_hyp_61424 : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space2 C.R) :
    ∑ j, matrixNormDef (X z) (schemes_curves_prop_lem_8 C.field (X z) (finrankSubmoduleSubmoduleDef U c z j)) =
      (∑ l, matrixNormSumDef ((Matrix.of (U z)).mulVec fun a => mvpolyPolyDef_1312 (X z) l ⬝ᵥ schemes_curves_prop_lem_8 C.field (X z) (c z a))) /
        matrixNormSumDef (X z) := by
  simp_rw [norm_sum_eq_lem_30 h_step_hyp_61424, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← matrix_eq_lem_2620]
  rfl

private theorem matrix_eq_of_mvpoly_poly_lem_10 (hPL : IsSumIffPred8) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 C.value h L X z)) (fun a => mvpolyPolyDef_1312 (X z) l ⬝ᵥ schemes_curves_prop_lem_8 C.field (X z) (c z a)) =
      convexMeasureDef_116 (PolynomialRingsNs1856.mvpolyPolyMatrixDef_26 h (X z)) fun i => mvpolyPolyDef_1312 (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [mvpoly_poly_eq_lem_1898 hPL hX hz (matrix_linear_ne_zero_lem_654 (hX.1 z hz).1.1 l)]
  exact matrix_linear_eq_of_matrix_lem_496 _ _ _

theorem matrix_linear_prop_of_mvpoly_poly_lem_54 (hPL : IsSumIffPred8) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, matrixNormSumDef (X z) ^ β * convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 C.value h L X z)) w ≤
      matrixNormSumDef ((Matrix.of (U z)).mulVec w)) :
    matrixNormSumDef (X z) ^ β * mvpolyPolyIdealDef C.field h (X z) ≤ ∑ j, matrixNormDef (X z) (schemes_curves_prop_lem_8 C.field (X z) (finrankSubmoduleSubmoduleDef U c z j)) := by
  have h_step_hyp_61424 := (hX.1 z hz).1.1
  rw [matrix_sum_eq_lem_144 h_step_hyp_61424, mvpolyPolyIdealDef, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (tensor_liouville_lt_lem_26 h_step_hyp_61424).le
  rw [← matrix_eq_of_mvpoly_poly_lem_10 hPL h hX hz l]
  exact hle _

theorem matrix_linear_prop_of_mvpoly_poly_lem_138 (hPL : IsSumIffPred8) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h_mem_hyp_4184 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyPolyDef_576 C.value h L X z)) :
    ∑ j, matrixNormDef (X z) (schemes_curves_prop_lem_8 C.field (X z) (finrankSubmoduleSubmoduleDef U c z j)) = mvpolyPolyIdealDef C.field h (X z) := by
  rw [matrix_sum_eq_lem_144 (hX.1 z hz).1.1, mvpolyPolyIdealDef]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matrix_linear_eq_of_matrix_lem_520, h_mem_hyp_4184, matrix_eq_of_mvpoly_poly_lem_10 hPL h hX hz l]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs2896
