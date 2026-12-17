import Proofs.Matrix.MatrixComplexFilter16
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix Filter Topology aux_sym_6671.aux_sym_10665.P
open aux_sym_6671.aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_120 aux_decl_156)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} {u u' g : aux_sym_3583 D.n ℝ → ℂ} {k : ℕ} {y : aux_sym_3583 D.n ℝ} {γ δ : aux_sym_5527 D.n}

theorem complex_lem_354 (c : AuxStruct68 D) (h : D.aux_sym_8435 u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v aux_sym_6589 =>
  aux_sym_10665.Y.complex_analytic_of_eventually_lem_3 h ((c.op.1.eventually_mem aux_sym_6589).mono fun w m => (c.bij.1 w m).1)
    ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 c.B.mulVecLin v).congr ((c.op.1.eventually_mem aux_sym_6589).mono fun w m => (aux_sym_298.aux_sym_3719.aux_lem_31147 c m).symm))
theorem aux_sym_10829 (c : AuxStruct68 D) (h : D.aux_sym_8435 u) (h' : D.aux_sym_8435 u') (hg : D.aux_sym_8435 g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (complex_lem_354 c h).eqOn_of_preconnected_of_eventuallyEq (complex_lem_354 c h') c.op.2.1.isPreconnected m
    ((((complex_lem_354 c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : auxDef_10560)
include cn
theorem aux_lem_33222 (c : AuxStruct68 D) (a : auxDef_4889 D.L D.y₀ γ) (h : D.aux_sym_8435 u) : D.aux_sym_8435 (aux_sym_120 D γ k u) :=
  aux_lem_2751 (f := fun y => u (aux_sym_47 γ y)) ((aux_sym_8271 c).2 ((((aux_sym_8271 c).1 h).comp (c.aux_sym_5811 γ a).differentiableOn fun v m =>
    (c.bij.2 _ (aux_sym_9938 a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (aux_sym_9938 a (c.bij.1 v m).1)).2.1.symm))
      (mem_of_complex_lem_2 cn _).1 (fun _ hy => (aux_sym_8275 cn a hy).1) k
theorem aux_sym_686 (a : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) : aux_sym_120 D δ k u (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * aux_sym_120 D (δ * γ) k u y := by
  rw [aux_sym_120, aux_sym_120, aux_sym_10662, aux_sym_1428, (aux_sym_8275 cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (aux_sym_8275 cn a hy).1)]
theorem aux_decl_94 (a : auxDef_4889 D.L D.y₀ γ) (b : auxDef_4889 D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * u y) (hy : y ∈ D.X) :
    aux_sym_120 D (γ * δ) k u y = aux_sym_120 D δ k u y := by
  rw [aux_sym_120, aux_sym_120, aux_sym_10662, aux_sym_1428, (aux_sym_8275 cn b hy).2.1, mul_pow, l _ (aux_sym_9938 b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (aux_sym_8275 cn a (aux_sym_9938 b hy)).1)]
theorem aux_iff_lem_1338 (a : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) : aux_sym_120 D γ k u y = u y ↔ u (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * u y := by
  rw [aux_sym_120, div_eq_iff (pow_ne_zero _ (aux_sym_8275 cn a hy).1), mul_comm]
theorem norm_le_lem_72 : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, auxDef_4889 D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ aux_sym_4150).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, aux_sym_9368, -, aux_sym_9616, -⟩ := h y hy
  have aux_sym_8380 : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := aux_sym_9616.trans (mul_le_of_le_one_right aux_sym_8380 aux_sym_9368)
  rw [← (aux_sym_8275 cn a hy).2.2] at aux_sym_9616
  have aux_sym_647 := aux_sym_9616.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (aux_sym_9938 a hy)).2.1) aux_sym_8380)
  refine (one_le_sq_iff₀ (by positivity)).1 (aux_sym_647.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end aux_sym_6671.aux_sym_10278.aux_sym_7733
