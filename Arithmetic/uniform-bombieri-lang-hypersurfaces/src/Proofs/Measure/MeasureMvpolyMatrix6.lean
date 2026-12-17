import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs17

open MeasureMvpolyNs26 Matrix

variable {N n : ℕ}

private theorem sum_lem_167 {C : Cone N n} {y : AuxStruct22 N} {k : ℕ} {W : Fin k → AuxStruct22 N} (u : Fin k → ℂ)
    (hW : ∀ a, C.AuxNs410 y (W a)) : C.AuxNs410 y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem matrix_eq_of_complex_lem_8 (ξ : AuxStruct22 N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → AuxStruct22 N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ aux_sym_5633 U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [aux_sym_5633, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem aux_eq_lem_12185 {k : ℕ} (v : AuxStruct22 k) : (star v ⬝ᵥ v).re = aux_sym_1914 v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, aux_sym_1914]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem lin_indep_complex_of_matrix_lem_2 {y : AuxStruct22 N} {B : Fin n → AuxStruct22 N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → AuxStruct22 N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → AuxStruct22 N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have aux_sym_6589 : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU aux_sym_6589
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem matrix_det_ne_zero_of_mvpoly_lem_2 (h_step_41740 : complexDef_582) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.mvpolyMatrixComplexDef_14 δ φ e σ c) {T : ℝ} {X : ℂ → AuxStruct22 N}
    {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.auxDef_5547 T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyComplexDef_12 σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (Fin.cons (X z) (aux_sym_5633 U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.aux_sym_198 δ φ (X z) (aux_sym_5633 U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ aux_decl_156 (Fin.cons (X z) (aux_sym_5633 U B z) : Fin (n + 1) → AuxStruct22 N) := by
  intro h1 _ aux_sym_6395 h_step_54005
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (Fin.cons (X z) (aux_sym_5633 U B z)) := by
    intro z hz
    obtain ⟨⟨h_step_31441, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨h_step_31441, fun a => ?_, lin_indep_complex_of_matrix_lem_2 hind (aux_sym_6395 z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, aux_sym_5633]
      exact sum_lem_167 _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨h_step_31441, htan, hind⟩, h_step_35907⟩ := hX.1 z aux_sym_1439
  obtain ⟨h_step_11546, -, -, h_step_35614⟩ := hc.2 (X z) h_step_31441 (h1 z hz)
  apply h_step_35614 _ (hframe z aux_sym_1439)
  intro ξ hξ
  have h_step_26873 := ((h_step_41740 N n C.toCone).2.2 (X z) h_step_31441).2.2.1 _ ⟨h_step_31441, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (aux_sym_313 σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_step_26873 _ (h_step_11546 i))
    have h_step_54951 : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, h_step_35907, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, aux_sym_313, Matrix.of_apply, h_step_54951]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      aux_sym_313 σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have h_step_50713 : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      mvpolyMatrixComplexDef_7 c (X z) := by
    ext i j
    simp [mvpolyMatrixComplexDef_7, h1 z hz]
  have hH : Matrix.of (mvpolyComplexDef_12 σ c L X z) =
      (aux_sym_313 σ L X z).conjTranspose * mvpolyMatrixComplexDef_7 c (X z) * aux_sym_313 σ L X z := by
    ext a b
    rfl
  have key : aux_sym_1914 (fun j => ξ ⬝ᵥ aux_sym_5633 U B z j) = aux_sym_1914 (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact matrix_eq_of_complex_lem_8 ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, h_step_50713, key, aux_sym_1413, ← aux_eq_lem_12185, e1, e2, h_step_54005 z hz, hH]


end aux_sym_5167.AuxNs5459.MeasureMvpolyNs17
