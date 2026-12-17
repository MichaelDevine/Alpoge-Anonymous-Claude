module
public import Proofs.Measure.MeasurePolyMatrix16
public import Proofs.Matrix.MatrixSubmoduleLinearMap49

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs6303
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_sym_8781 (s : OnePoint K) : (aux_sym_439 s).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero

theorem nnreal_eq_lem_84 (c : AuxNs66 M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem nnreal_eq_lem_22 (c : AuxNs66 M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem aux_eq_lem_442 {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.aux_sym_366 a = ((n : ℝ≥0) • x).aux_sym_366 (n * a) := by
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [aux_sym_6440.aux_sym_10291 h0, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {c c' : AuxNs66 M}
include hg

theorem aux_eq_lem_8764 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.auxDef_6872 g c' = 𝔟.auxDef_6872 g c :=
  AuxNs4727.aux_eq_lem_9110 hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

omit hg in
theorem aux_eq_lem_10616 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : AuxNs66 M) :
    (𝔟.aux_sym_1354 γ).auxDef_6872 (aux_sym_439 s) c = 𝔟.auxDef_6872 (aux_sym_439 (γ • s)) c := by
  have h_step_29846 := (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      aux_sym_439 s 0 = a • (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' => hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [aux_sym_439, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [aux_sym_439, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' => hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [aux_sym_439, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [aux_sym_439, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← AuxNs4727.aux_eq_lem_10616 (aux_sym_8781 (γ • s)) 𝔟 c γ]
  exact AuxNs4727.aux_eq_lem_9110 (by rw [Matrix.det_mul]; exact mul_ne_zero (aux_sym_8781 _) h_step_29846) _ c (aux_sym_8781 s) ha c 0
    (by simp) (by simp)

end aux_sym_10033.AuxNs6303
end aux_sym_4249
