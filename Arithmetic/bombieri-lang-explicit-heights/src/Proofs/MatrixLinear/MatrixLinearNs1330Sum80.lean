import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1330

open PolynomialRingsNs1856 Matrix

variable {N n : ℕ}

private theorem sum_prop_lem_80 {C : Cone N n} {y : Space2 N} {k : ℕ} {W : Fin k → Space2 N} (u : Fin k → ℂ)
    (hW : ∀ a, C.ConvexMeasureConeNs6 y (W a)) : C.ConvexMeasureConeNs6 y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem matrix_eq_lem_1540 (ξ : Space2 N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space2 N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ finPlaceAbsDef U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [finPlaceAbsDef, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem lin_indep_matrix_det_ne_zero_lem_4 {k : ℕ} (v : Space2 k) : (star v ⬝ᵥ v).re = matrixNormSumDef v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, matrixNormSumDef]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem lin_indep_sum_eq_of_matrix_lem {y : Space2 N} {B : Fin n → Space2 N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → Space2 N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → Space2 N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have core_arithmetic_eq_lem_15176 : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU core_arithmetic_eq_lem_15176
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem analytic_matrix_ne_zero_of_mvpoly_poly_lem (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) {T : ℝ} {X : ℂ → Space2 N}
    {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.IsMatrixLinearEqPred736 T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyPolyDef_576 σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (Fin.cons (X z) (finPlaceAbsDef U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.sum_eq_lem_32 δ φ (X z) (finPlaceAbsDef U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ matrixMatrixDef_4 (Fin.cons (X z) (finPlaceAbsDef U B z) : Fin (n + 1) → Space2 N) := by
  intro h1 _ diff_det_eq_of_matrix_lem_6 h_mem_hyp_4184
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (Fin.cons (X z) (finPlaceAbsDef U B z)) := by
    intro z hz
    obtain ⟨⟨h_mem_hyp_2430, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨h_mem_hyp_2430, fun a => ?_, lin_indep_sum_eq_of_matrix_lem hind (diff_det_eq_of_matrix_lem_6 z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, finPlaceAbsDef]
      exact sum_prop_lem_80 _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨h_mem_hyp_2430, htan, hind⟩, h_sum_hyp_218⟩ := hX.1 z deriv_card_coeff_prop_lem
  obtain ⟨h_step_hyp_13100, -, -, h_eq_hyp_6184⟩ := hc.2 (X z) h_mem_hyp_2430 (h1 z hz)
  apply h_eq_hyp_6184 _ (hframe z deriv_card_coeff_prop_lem)
  intro ξ hξ
  have h_mem_hyp_2074 := ((h_step_hyp_47220 N n C.toCone).2.2 (X z) h_mem_hyp_2430).2.2.1 _ ⟨h_mem_hyp_2430, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (combinatorics_graph_eq_of_finrank_lem σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_mem_hyp_2074 _ (h_step_hyp_13100 i))
    have h_ideal_mem_hyp_64 : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, h_sum_hyp_218, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, combinatorics_graph_eq_of_finrank_lem, Matrix.of_apply, h_ideal_mem_hyp_64]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      combinatorics_graph_eq_of_finrank_lem σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have h_mvpoly_poly_eq_hyp_44 : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      mvpolyPolyMatrixDef_26 c (X z) := by
    ext i j
    simp [mvpolyPolyMatrixDef_26, h1 z hz]
  have hH : Matrix.of (mvpolyPolyDef_576 σ c L X z) =
      (combinatorics_graph_eq_of_finrank_lem σ L X z).conjTranspose * mvpolyPolyMatrixDef_26 c (X z) * combinatorics_graph_eq_of_finrank_lem σ L X z := by
    ext a b
    rfl
  have key : matrixNormSumDef (fun j => ξ ⬝ᵥ finPlaceAbsDef U B z j) = matrixNormSumDef (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact matrix_eq_lem_1540 ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, h_mvpoly_poly_eq_hyp_44, key, convexMeasureDef_116, ← lin_indep_matrix_det_ne_zero_lem_4, e1, e2, h_mem_hyp_4184 z hz, hH]


end Arithmetic2.Hyperbolic.MatrixLinearNs1330
