import Proofs.Matrix.MatrixDetLinearMapNeZero3
import Proofs.Polynomial.PolyMatrixDet103
import Proofs.MvPolynomial.MvpolyMatrixSubmodule57
import Proofs.Matrix.MatrixDetLinearMap18

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Filter Metric aux_sym_6671.L aux_sym_6671.H
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem eventually_filter_le_lem_4 (aux_sym_807 : auxDef_2420) (aux_sym_2767 : auxDef_1901) (aux_sym_5355 : aux_sym_298.auxDef_229) (cn : aux_sym_10665.auxDef_10560) (lo : Z.auxDef_9967) (aux_sym_6083 : complexNormExpDef_22) (aux_sym_8719 : auxDef_3471) (c : AuxStruct68 D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.aux_sym_22 P c₀ y → D.aux_sym_5787 V y → D.AuxNs313 V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ complexNormFinsetDef_15 D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ aux_sym_4937 θ V y (D.aux_sym_5355 V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := aux_decl_567 c
  obtain ⟨c₁, c₂, aux_sym_1945⟩ := aux_sym_3265 (D := D) aux_sym_8719
  obtain ⟨w, -, hw⟩ := b.full
  have aux_sym_4243 : ∀ i, D.AuxStruct153 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 _ (aux_sym_10665.P.aux_sym_4150 (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, aux_sym_5928⟩ := aux_sym_807 D P c₀ c0
  obtain ⟨A, hA⟩ := aux_sym_2767 D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.aux_sym_22 P c₀ y → D.aux_sym_5787 V y → D.AuxNs313 V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ complexNormFinsetDef_15 D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ aux_sym_4937 θ V y (D.aux_sym_5355 V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := aux_sym_5928 y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := aux_sym_216 (fun i => (aux_sym_5811 _).1 (b.aux_sym_5811 i).1) lo Z.aux_sym_4567.aux_sym_7148 (aux_sym_298.MatrixDetNs28.aux_sym_3870 aux_lem_25823 aux_lem_31058 aux_sym_5355) cn b aux_sym_4243 m1 a
  obtain ⟨C₂, C0, aux_sym_1247⟩ := aux_sym_6083 D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := eval_le_of_poly_lem_4 (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d aux_sym_5471 aux_sym_6369 dp
  replace he := (he X aux_sym_5471).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_1945 V y (K * B ^ 2) o (aux_lem_3944 o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have aux_sym_7098 : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (aux_sym_1247 y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have aux_sym_9858 := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl aux_sym_7098 : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have aux_sym_4813 : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have aux_sym_2697 := norm_nonneg y
  have aux_sym_6329 : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_step_12797 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_step_5113 := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) aux_sym_9222 aux_sym_8421 fun g aux_sym_5026 hg => ?_⟩
  rw [← aux_sym_1112] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => aux_sym_9078.F.aux_sym_138 θ i (g *ᵥ c.pt v)) aux_sym_5026 (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end aux_sym_6671.aux_sym_2639.aux_sym_4937
