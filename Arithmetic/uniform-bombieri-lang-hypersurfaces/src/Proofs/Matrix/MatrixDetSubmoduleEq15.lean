module
public import Proofs.Polynomial.PolyMatrixDetEq18
public import Proofs.Matrix.MatrixPrimeComplexLt

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem eq_of_complex_lem_401 {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, h_step_13602⟩ := hD0
  have aux_sym_398 : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne h_step_13602).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (aux_sym_398.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem of_complex_lem_492 {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem exists_of_matrix_linear_map_lem_2 (hL : matrixZmodPrimeDef_12) (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef) (hS : zmodComplexDef_18) (aux_sym_5952 : auxDef_3268) (hR : zmodDef_293) (h_step_40867 : complexDef_569) (hO : complexDef_539) (hp : 1000 ≤ p) {a : ℕ → ℤ} (ha : AuxNs6266 1 1 aux_sym_10519 (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0) :
    ∃ G, AuxNs3277 G (matrixLinearMapZmodDef lam) := by
  obtain ⟨D, G, hD, hD0, h_step_21301, h_step_48966, h_step_24382, h_step_39906, h_step_13020, h_step_16059, y₀, hy₀⟩ :=
    poly_matrix_iff_of_linear_map_lem hL hW hE hG hS aux_sym_5952 h_step_40867 ha ha0 lam aux_sym_6910
  obtain ⟨G', hG', hGG'⟩ :=
    matrix_zmod_ne_zero_of_poly_lem hL hW hE hG hS aux_sym_5952 hR h_step_40867 hO hp hD hD0 h_step_21301 h_step_48966 h_step_24382 h_step_39906 h_step_13020 h_step_16059
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (eq_of_complex_lem_401 (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (of_complex_lem_492 (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((h_step_24382 τ).1 hτ), hGG' X τ hτ, h_step_13020 X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine of_complex_lem_947 (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨h_step_28888, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ h_step_28888]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [matrixLinearMapZmodDef, aux_sym_6910 _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (eq_of_complex_lem_401 hD hD0 (of_complex_lem_492 (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((h_step_48966 τ).1 hτ), h_step_39906 X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end AuxNs3019
