module

public import Proofs.Measure.MeasurePolyMatrix8
public import Proofs.Matrix.MatrixSubmoduleLinearMap19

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
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [aux_sym_6440.aux_sym_10291 hn', aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {c c' : AuxNs66 M}
include hg

theorem aux_eq_lem_8764 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.auxDef_6872 g c' = 𝔟.auxDef_6872 g c :=
  𝔟.aux_eq_lem_9110 hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem aux_eq_lem_10616 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : AuxNs66 M) :
    (𝔟.aux_sym_1354 γ).auxDef_6872 (aux_sym_439 s) c = 𝔟.auxDef_6872 (aux_sym_439 (γ • s)) c := by
  have det : (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (aux_sym_8781 _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := aux_sym_2531 γ s
  have zero := (aux_iff_lem_201 (γ • s) (γ • s)).2 rfl
  have aux_sym_7754 : (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (aux_sym_283 s).1 +
      (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (aux_sym_283 s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination aux_sym_439 (γ • s) 0 0 * h₁ + aux_sym_439 (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • aux_sym_439 s 0 := by
    generalize aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at aux_sym_7754
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [aux_sym_283, aux_sym_439] using aux_sym_7754, by simp [aux_sym_439]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [aux_sym_439], ?_⟩)⟩
      simpa [aux_sym_283, aux_sym_439] using eq_neg_of_add_eq_zero_right aux_sym_7754
  rw [← 𝔟.aux_eq_lem_10616 (aux_sym_8781 _) c γ]
  exact ((𝔟.aux_sym_1354 γ).aux_eq_lem_9110 (aux_sym_8781 s) c det ha c 0 (by simp) (by simp)).symm

end aux_sym_10033.AuxNs6303
end aux_sym_4249
