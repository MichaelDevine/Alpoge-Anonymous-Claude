import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs668MvpolyPoly1312
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182

noncomputable section

open Metric

namespace Arithmetic2.Hyperbolic.MatrixLinearNs2606

open PolynomialRingsNs1856 PolynomialRingsNs668

variable {N n R : ℕ}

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

private theorem matrix_linear_eq_of_matrix_lem_520 (M : Matrix (Fin n) (Fin n) ℂ) (w : Space2 n) :
    matrixNormSumDef (M.mulVec w) = convexMeasureDef_116 (M.conjTranspose * M) w := by
  rw [matrix_linear_eq_lem_2988, convexMeasureDef_116, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem matrix_linear_eq_of_matrix_lem_496 (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : Space2 n) : convexMeasureDef_116 (s.conjTranspose * c * s) w = convexMeasureDef_116 c (s.mulVec w) := by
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

private theorem sum_eq_lem_1464 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : Cone N n} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (hX : C.AbelianHeightsConstantsNs X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : Space2 N} (hV : C.ConvexMeasureConeNs6 (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N) a := by
  obtain ⟨hF, h_sum_hyp_218⟩ := hX z hz
  have h_mem_hyp_2074 := ((h_step_hyp_47220 N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_mem_hyp_2074
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, h_sum_hyp_218, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem mvpoly_poly_eq_lem_1424 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N} (hX : C.AbelianHeightsConstantsNs X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : Space2 N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (combinatorics_graph_eq_of_finrank_lem σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, combinatorics_graph_eq_of_finrank_lem σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [sum_eq_lem_1464 h_step_hyp_47220 hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, combinatorics_graph_eq_of_finrank_lem, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem matrix_eq_lem_790 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space2 N) (z : ℂ) (ξ : Space2 N) :
    (fun j => ξ ⬝ᵥ finPlaceAbsDef U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [finPlaceAbsDef, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem matrix_sum_eq_lem_44 {X : ℂ → Space2 N} {z : ℂ} (h_step_hyp_61424 : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → Space2 N) :
    ∑ j, matrixNormDef (X z) (finPlaceAbsDef U B z j) =
      (∑ l, matrixNormSumDef ((Matrix.of (U z)).mulVec fun a => mvpolyPolyDef_1312 (X z) l ⬝ᵥ B z a)) / matrixNormSumDef (X z) := by
  simp_rw [norm_sum_eq_lem_30 h_step_hyp_61424, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← matrix_eq_lem_790]
  rfl

private theorem matrix_eq_of_mvpoly_poly_lem_10 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N} (hX : C.AbelianHeightsConstantsNs X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 σ c L X z)) (fun a => mvpolyPolyDef_1312 (X z) l ⬝ᵥ B z a) =
      convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X z)) fun i => mvpolyPolyDef_1312 (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [mvpoly_poly_eq_lem_1424 h_step_hyp_47220 hσ hX hz (matrix_linear_ne_zero_lem_654 (hX z hz).1.1.1 l)]
  exact matrix_linear_eq_of_matrix_lem_496 _ _ _

theorem matrix_linear_prop_of_mvpoly_poly_lem_54 {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y fun l => MvPolynomial.eval y (σ i l))
    (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N}
    (hX : C.AbelianHeightsConstantsNs X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, matrixNormSumDef (X z) ^ β * convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 σ c L X z)) w ≤
      matrixNormSumDef ((Matrix.of (U z)).mulVec w)) :
    matrixNormSumDef (X z) ^ β * mvpolyPolyIdealDef σ c (X z) ≤ ∑ j, matrixNormDef (X z) (finPlaceAbsDef U B z j) := by
  have h_step_hyp_61424 := (hX z hz).1.1.1
  rw [matrix_sum_eq_lem_44 h_step_hyp_61424, mvpolyPolyIdealDef, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (tensor_liouville_lt_lem_26 h_step_hyp_61424).le
  rw [← matrix_eq_of_mvpoly_poly_lem_10 h_step_hyp_47220 c hσ hX hz l]
  exact hle _

theorem matrix_linear_prop_of_mvpoly_poly_lem_138 {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ i, C.ConvexMeasureConeNs6 y fun l => MvPolynomial.eval y (σ i l))
    (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N}
    (hX : C.AbelianHeightsConstantsNs X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h_mem_hyp_4184 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyPolyDef_576 σ c L X z)) :
    ∑ j, matrixNormDef (X z) (finPlaceAbsDef U B z j) = mvpolyPolyIdealDef σ c (X z) := by
  rw [matrix_sum_eq_lem_44 (hX z hz).1.1.1, mvpolyPolyIdealDef]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matrix_linear_eq_of_matrix_lem_520, h_mem_hyp_4184, matrix_eq_of_mvpoly_poly_lem_10 h_step_hyp_47220 c hσ hX hz l]

private theorem cont_prop_of_mvpoly_poly_lem (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space2 N} (hy : y ≠ 0) :
    ContinuousAt (mvpolyPolyIdealDef σ c) y := by
  have hm : matrixNormSumDef y ≠ 0 := (tensor_liouville_lt_lem_26 hy).ne'
  have h_step_hyp_41780 : Continuous fun y : Space2 N => matrixNormSumDef y := by unfold matrixNormSumDef; fun_prop
  have h_eq_hyp_6184 : ∀ i j, ContinuousAt (fun y : Space2 N => mvpolyPolyMatrixDef_26 c y i j) y := by
    intro i j
    have h := ((PolynomialRingsNs1820.polynomial_rings_eq_of_mvpoly_poly_lem_250 c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i k, Continuous fun y : Space2 N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have artin_galois_le_lem_3434 : ∀ l k, ContinuousAt (fun y : Space2 N => mvpolyPolyDef_1312 y l k) y := by
    intro l k
    unfold mvpolyPolyDef_1312
    have : ContinuousAt (fun y : Space2 N => ((matrixNormSumDef y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp h_step_hyp_41780).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold mvpolyPolyIdealDef convexMeasureDef_116
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ h_step_hyp_41780.continuousAt hm
  fun_prop (disch := assumption)

theorem matrix_linear_exists_of_mvpoly_poly_lem_12 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.matrix_linear_nonempty_lem_12, matrixNormSumDef y = 1 → mvpolyPolyIdealDef σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((h_step_hyp_47220 N n C).1.bddAbove_image (f := mvpolyPolyIdealDef σ c)
    fun y hy => (cont_prop_of_mvpoly_poly_lem σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end Arithmetic2.Hyperbolic.MatrixLinearNs2606
