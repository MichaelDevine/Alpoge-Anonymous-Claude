import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2117.MeasureMatrixNs59

variable {N M k : ℕ}

def matrixComplexDef_36 (F : Fin k → AuxStruct22 N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i a => F a i) * ((Matrix.of fun i a => F a i)ᴴ * Matrix.of (fun i a => F a i))⁻¹ *
    (Matrix.of fun i a => F a i)ᴴ

private def aux_sym_3327 (F : Fin k → AuxStruct22 N) : Matrix (Fin N) (Fin k) ℂ := Matrix.of fun i a => F a i

private lemma aux_eq_lem_13623 (F : Fin k → AuxStruct22 N) :
    matrixComplexDef_36 F = aux_sym_3327 F * ((aux_sym_3327 F)ᴴ * aux_sym_3327 F)⁻¹ * (aux_sym_3327 F)ᴴ := rfl

private lemma sum_eq_of_complex_lem_54 (F : Fin k → AuxStruct22 N) (c : Fin k → ℂ) : aux_sym_3327 F *ᵥ c = ∑ a, c a • F a := by
  ext i
  simp [aux_sym_3327, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma submodule_complex_mem_lem_2 (F : Fin k → AuxStruct22 N) (c : Fin k → ℂ) :
    aux_sym_3327 F *ᵥ c ∈ Submodule.span ℂ (Set.range F) := by
  rw [sum_eq_of_complex_lem_54]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma det_ne_zero_lem_48 {F : Fin k → AuxStruct22 N} (hF : LinearIndependent ℂ F) :
    ((aux_sym_3327 F)ᴴ * aux_sym_3327 F).det ≠ 0 := by
  intro h
  obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : star (aux_sym_3327 F *ᵥ v) ⬝ᵥ (aux_sym_3327 F *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, aux_sym_10642, dotProduct_zero]
  have h2 : aux_sym_3327 F *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h1
  rw [sum_eq_of_complex_lem_54] at h2
  exact aux_sym_6589 (funext (Fintype.linearIndependent_iff.mp hF v h2))

theorem submodule_complex_mem_lem_9 (F : Fin k → AuxStruct22 N) (V : AuxStruct22 N) :
    matrixComplexDef_36 F *ᵥ V ∈ Submodule.span ℂ (Set.range F) := by
  rw [aux_eq_lem_13623, ← mulVec_mulVec, ← mulVec_mulVec]
  exact submodule_complex_mem_lem_2 _ _

theorem eq_of_submodule_lin_indep_lem {F : Fin k → AuxStruct22 N} (hF : LinearIndependent ℂ F) {W : AuxStruct22 N}
    (hW : W ∈ Submodule.span ℂ (Set.range F)) : matrixComplexDef_36 F *ᵥ W = W := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hW
  rw [← sum_eq_of_complex_lem_54, mulVec_mulVec, aux_eq_lem_13623,
    show aux_sym_3327 F * ((aux_sym_3327 F)ᴴ * aux_sym_3327 F)⁻¹ * (aux_sym_3327 F)ᴴ * aux_sym_3327 F =
      aux_sym_3327 F * (((aux_sym_3327 F)ᴴ * aux_sym_3327 F)⁻¹ * ((aux_sym_3327 F)ᴴ * aux_sym_3327 F)) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero_lem_48 hF)), Matrix.mul_one]

private lemma eq_of_submodule_lin_indep_lem_8 {F F' : Fin k → AuxStruct22 N} (hF' : LinearIndependent ℂ F')
    (h : ∀ a, F a ∈ Submodule.span ℂ (Set.range F')) : matrixComplexDef_36 F' * aux_sym_3327 F = aux_sym_3327 F := by
  ext i a
  have := congrFun (eq_of_submodule_lin_indep_lem hF' (h a)) i
  simpa [aux_sym_3327, mul_apply, mulVec, dotProduct] using this

private lemma aux_eq_lem_10911 (F : Fin k → AuxStruct22 N) : (matrixComplexDef_36 F)ᴴ = matrixComplexDef_36 F := by
  simp [aux_eq_lem_13623, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]

private lemma eq_of_submodule_lin_indep_lem_5 {F F' : Fin k → AuxStruct22 N} (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range F')) :
    matrixComplexDef_36 F' * matrixComplexDef_36 F = matrixComplexDef_36 F := by
  rw [aux_eq_lem_13623 F, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    eq_of_submodule_lin_indep_lem_8 hF' fun a => h (Submodule.subset_span ⟨a, rfl⟩)]

theorem eq_of_submodule_lin_indep_lem_10 {F F' : Fin k → AuxStruct22 N} (hF : LinearIndependent ℂ F) (hF' : LinearIndependent ℂ F')
    (h : Submodule.span ℂ (Set.range F) = Submodule.span ℂ (Set.range F')) : matrixComplexDef_36 F = matrixComplexDef_36 F' := by
  calc matrixComplexDef_36 F = (matrixComplexDef_36 F' * matrixComplexDef_36 F)ᴴ := by
        rw [eq_of_submodule_lin_indep_lem_5 hF' h.le, aux_eq_lem_10911]
    _ = matrixComplexDef_36 F * matrixComplexDef_36 F' := by
        rw [conjTranspose_mul, aux_eq_lem_10911, aux_eq_lem_10911]
    _ = matrixComplexDef_36 F' := eq_of_submodule_lin_indep_lem_5 hF h.ge

theorem continuous_of_lin_indep_complex_lem {X : Type} [TopologicalSpace X] {F : X → Fin k → AuxStruct22 N} {x : X}
    (hc : ContinuousAt F x) (hF : LinearIndependent ℂ (F x)) : ContinuousAt (fun x => matrixComplexDef_36 (F x)) x := by
  have hcols : Continuous fun F : Fin k → AuxStruct22 N => aux_sym_3327 F :=
    continuous_matrix fun i a => (continuous_apply i).comp (continuous_apply a)
  have hG : Continuous fun F : Fin k → AuxStruct22 N => (aux_sym_3327 F)ᴴ * aux_sym_3327 F :=
    hcols.matrix_conjTranspose.matrix_mul hcols
  have hinv : ContinuousAt (fun F : Fin k → AuxStruct22 N => ((aux_sym_3327 F)ᴴ * aux_sym_3327 F)⁻¹) (F x) := by
    refine (continuousAt_matrix_inv _ ?_).comp hG.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_ne_zero_lem_48 hF)
  have hΦ : Continuous fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_conjTranspose
  have h_step_16059 : ContinuousAt (fun F : Fin k → AuxStruct22 N => (aux_sym_3327 F, ((aux_sym_3327 F)ᴴ * aux_sym_3327 F)⁻¹)) (F x) :=
    hcols.continuousAt.prodMk hinv
  have hP : ContinuousAt (fun F : Fin k → AuxStruct22 N => matrixComplexDef_36 F) (F x) :=
    ContinuousAt.comp (g := fun p : Matrix (Fin N) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ => p.1 * p.2 * p.1ᴴ)
      (f := fun F : Fin k → AuxStruct22 N => (aux_sym_3327 F, ((aux_sym_3327 F)ᴴ * aux_sym_3327 F)⁻¹)) hΦ.continuousAt h_step_16059
  exact ContinuousAt.comp (g := fun F : Fin k → AuxStruct22 N => matrixComplexDef_36 F) hP hc

def matrixComplexDef_190 (y : AuxStruct22 M) : Matrix (Fin M) (Fin M) ℂ :=
  ((aux_sym_1914 y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) - ((aux_sym_1914 y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)

private lemma complex_eq_lem_290 (w : AuxStruct22 M) : star w ⬝ᵥ w = (aux_sym_1914 w : ℂ) := by
  simp [dotProduct, aux_sym_1914, Complex.conj_mul']

theorem complex_eq_lem_395 (y w : AuxStruct22 M) : star w ⬝ᵥ matrixComplexDef_190 y *ᵥ w = (aux_decl_566 y w : ℂ) := by
  have h1 : star w ⬝ᵥ y = star (star y ⬝ᵥ w) := star_dotProduct w y
  simp only [matrixComplexDef_190, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, complex_eq_lem_290, h1]
  rw [Complex.star_def, Complex.mul_conj', aux_decl_566]
  by_cases hy : aux_sym_1914 y = 0
  · simp [hy]
  · push_cast
    field_simp

theorem aux_lem_17631 (hG : sum_aux_7) {y : AuxStruct22 M} (hy : y ≠ 0) : (matrixComplexDef_190 y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [IsHermitian, matrixComplexDef_190, conjTranspose_sub, conjTranspose_smul]
  · rw [complex_eq_lem_395]
    exact_mod_cast (((hG M 0).2 y hy).2 x).2.1

private lemma aux_ne_zero_lem_310 {y : AuxStruct22 M} (hy : y ≠ 0) : aux_sym_1914 y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem continuous_lem_114 {y : AuxStruct22 M} (hy : y ≠ 0) : ContinuousAt matrixComplexDef_190 y := by
  have hc : Continuous fun y : AuxStruct22 M => (aux_sym_1914 y : ℂ) := by
    unfold aux_sym_1914
    fun_prop
  have aux_sym_8036 : (aux_sym_1914 y : ℂ) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_310 hy
  change ContinuousAt (fun y : AuxStruct22 M => ((aux_sym_1914 y : ℂ))⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) -
    ((aux_sym_1914 y : ℂ) ^ 2)⁻¹ • vecMulVec y (star y)) y
  exact ((hc.continuousAt.inv₀ aux_sym_8036).smul continuousAt_const).sub
    (((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 aux_sym_8036)).smul
      (continuous_id.matrix_vecMulVec continuous_star).continuousAt)

theorem eq_of_matrix_complex_lem_65 {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : ∀ V, star V ⬝ᵥ A *ᵥ V = star V ⬝ᵥ B *ᵥ V) : A = B := by
  rw [← sub_eq_zero]
  set D := A - B
  have hq : ∀ V, star V ⬝ᵥ D *ᵥ V = 0 := fun V => by simp [D, sub_mulVec, dotProduct_sub, h V]
  have hb : ∀ u v : AuxStruct22 M, star u ⬝ᵥ D *ᵥ v = 0 := by
    intro u v
    have e1 := hq (u + v)
    have e2 := hq (u + I • v)
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hq u, hq v, smul_eq_mul, Complex.star_def, Complex.conj_I, mul_zero, add_zero,
      zero_add] at e1 e2
    linear_combination (e1 - I * e2) / 2 +
      (star u ⬝ᵥ D *ᵥ v - star v ⬝ᵥ D *ᵥ u) / 2 * Complex.I_sq
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem eq_of_matrix_complex_lem_181 (A : Matrix (Fin M) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (V : AuxStruct22 N) : star V ⬝ᵥ (Aᴴ * Q * A) *ᵥ V = star (A *ᵥ V) ⬝ᵥ Q *ᵥ (A *ᵥ V) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2117.MeasureMatrixNs59
