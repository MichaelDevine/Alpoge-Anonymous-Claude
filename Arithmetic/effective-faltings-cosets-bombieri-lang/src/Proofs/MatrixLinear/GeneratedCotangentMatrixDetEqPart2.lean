module
public import Mathlib

@[expose] public section

noncomputable section

namespace Corollaries.GeneratedCotangent

private theorem matrix_det_eq_lem_136 {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin (n + 1)) (v : Fin (n + 1) → K) :
    (M.updateRow j v).det =
      (Equiv.Perm.sign j.cycleRange : ℤ) *
        (Matrix.of (Fin.cons v fun k => M (j.succAbove k) :
          Fin (n + 1) → Fin (n + 1) → K)).det := by
  rw [← Matrix.det_permute]
  congr 1
  ext i l
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp

private theorem det_sum_eq_of_matrix_lem_58 {K : Type} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : M.det ≠ 0) (v : Fin m → K) :
    v = ∑ j, ((M.updateRow j v).det / M.det) • M j := by
  funext i
  have hi := congrFun (Matrix.mulVec_cramer M.transpose v) i
  simp only [Matrix.det_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.cramer_transpose_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc v i = (∑ j, M j i * (M.updateRow j v).det) / M.det := by rw [hi]; field_simp
    _ = ∑ j, (M.updateRow j v).det / M.det * M j i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_linear_prop_of_submodule_matrix_lem_4 {K : Type} [Field K] [CharZero K] {n g : ℕ}
    (D : Module.Basis (Fin (n + 1)) K (Derivation ℚ K K)) (A : Subalgebra ℚ K)
    (w : Fin g → Fin (n + 1) → K) (s f : K)
    (hw : ∀ a, w a ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => D i u})
    (h_step_hyp_16344 : ∀ J : Fin n → Fin g,
      (Matrix.of (Fin.cons (fun i => D i s / s) fun i => w (J i) :
        Fin (n + 1) → Fin (n + 1) → K)).det / f ∈ A)
    (O : ValuationSubring K) (h_step_hyp_18290 : ∀ a ∈ A, a ∈ O) (δ : Derivation ℚ K K)
    (hδ : ∀ a ∈ A, δ a ∈ O) (I : Fin (n + 1) → Fin g)
    (hI : (Matrix.of fun i => w (I i)).det / f ≠ 0)
    (h_step_hyp_840 : ((Matrix.of fun i => w (I i)).det / f)⁻¹ ∈ O) : δ s / s ∈ O := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i => w (I i)
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := fun h => hI (by rw [h, zero_div])
  have hf : f ≠ 0 := fun h => hI (by rw [h, div_zero])
  set σ : Fin (n + 1) → K := fun i => D i s / s
  have hc : ∀ j, (M.updateRow j σ).det / M.det ∈ O := by
    intro j
    have matrix_eq_zero_lem_168 := h_step_hyp_18290 _ (h_step_hyp_16344 fun k => I (j.succAbove k))
    rw [matrix_det_eq_lem_136]
    have key : ((Equiv.Perm.sign j.cycleRange : ℤ) : K) *
        (Matrix.of (Fin.cons σ fun k => M (j.succAbove k) :
          Fin (n + 1) → Fin (n + 1) → K)).det / M.det =
        ((Equiv.Perm.sign j.cycleRange : ℤ) : K) *
          ((Matrix.of (Fin.cons σ fun k => w (I (j.succAbove k)) :
            Fin (n + 1) → Fin (n + 1) → K)).det / f) *
          (M.det / f)⁻¹ := by
      field_simp
      rfl
    rw [key]
    exact mul_mem (mul_mem (intCast_mem O _) matrix_eq_zero_lem_168) h_step_hyp_840
  set r := D.repr δ
  have h_le_hyp_8266 : ∀ u, δ u = ∑ i, r i * D i u := by
    intro u
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom (D.sum_repr δ)) u
    rw [map_sum, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at h
    rw [← h]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul, r]
  let φ : (Fin (n + 1) → K) →ₗ[K] K := ∑ i, r i • LinearMap.proj i
  have hφ : ∀ z, φ z = ∑ i, r i * z i := by intro z; simp [φ]
  have hφw : ∀ z ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => D i u}, φ z ∈ O := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [hφ, ← h_le_hyp_8266]
      exact hδ u hu
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [show a • x = (a : K) • x from rfl, map_smul, smul_eq_mul]
      exact mul_mem (h_step_hyp_18290 _ a.2) hx
  have hs : δ s / s = φ σ := by
    rw [hφ, h_le_hyp_8266, Finset.sum_div]
    simp [σ, mul_div_assoc]
  rw [hs, det_sum_eq_of_matrix_lem_58 M diff_det_eq_of_matrix_lem_6 σ, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_mem (hc j) (hφw _ (hw (I j)))

end Corollaries.GeneratedCotangent
