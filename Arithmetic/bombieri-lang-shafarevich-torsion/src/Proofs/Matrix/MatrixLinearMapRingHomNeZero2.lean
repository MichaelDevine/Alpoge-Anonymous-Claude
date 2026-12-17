import Proofs.NumberField.NumberFieldFinrankLinearMap
import Proofs.Scheme.ConvexSchemeMvpolyEqZero
import Proofs.Scheme.SchemeNumberFieldMatrixEq5
import Proofs.Scheme.SchemeMatrixDetIff
import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs3508
open CategoryTheory AlgebraicGeometry Filter Matrix AuxNs2092.K AuxNs4304 AuxNs4304.AuxNs401 AuxNs4304.AuxNs108

theorem aux_decl_324 {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : aux_sym_4990 W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → aux_sym_6119 (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, matrixComplexDef_130 W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ matrixComplexDef_130 W b = s • Y (π b)) ∧ ∀ a, ∃ b, aux_sym_296 4 W a = matrixComplexDef_130 W b := by
  obtain ⟨Λ, -, aux_sym_4982⟩ := aux_sym_2950.T.ring_hom_complex_iff_lem_7 sg
  obtain ⟨π, hπ⟩ := sg.aux_lem_29120
  have aux_sym_2167 : ∀ v, matrixComplexDef_130 W v = aux_sym_317 4 W v := fun v => _root_.funext (aux_eq_lem_13289 sg _)
  have aux_sym_7789 : ∀ v, matrixComplexDef_130 W v ≠ 0 := fun v => aux_ne_zero_lem_1156 sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, aux_sym_7047 4 W, aux_sym_4982.diff, fun v => ⟨aux_sym_7789 v, _, left_ne_zero_of_smul (((aux_sym_2167 v).trans (sg.aux_eq_lem_3278 4 v)).symm.trans_ne (aux_sym_7789 v)), ((aux_sym_2167 v).trans (sg.aux_eq_lem_3278 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (aux_sym_296 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem aux_lem_168 {K : aux_decl_563} {A : aux_sym_5167.aux_sym_6953.AuxNs6036 K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ aux_sym_4240.aux_sym_7528.AuxStruct232 (aux_sym_7835 A) e} (t : aux_sym_4240.aux_sym_7528.aux_sym_1065 (aux_sym_7835 A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).aux_decl_92 ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.aux_lem_29120
  have := aux_sym_8218
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (aux_sym_3085.P.AuxNs1038.aux_sym_625 dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).aux_decl_92) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg AuxNs372.aux_sym_3628.aux_decl_92 r)
      (fun w U s => AuxNs372.ev (u w).aux_decl_92 U s) (fun w U s h => ?_) (fun U s => x.aux_sym_5811 U s), fun a h => ?_⟩
  · exact (show AuxNs372.ev (u w).aux_decl_92 U s = aux_sym_3085.P.AuxNs6671.ev _ h s from dif_pos h).symm ▸ aux_sym_3085.P.AuxNs6671.aux_lem_19921 _ h s
  · rw [hj, ← hπ]
    exact h
end aux_sym_3085.P.AuxNs3508

open aux_sym_3085.P.AuxNs3508 AuxNs2092.K AuxNs4304 AuxNs4304.AuxNs108 aux_sym_5167.aux_sym_6953.AuxNs108 in
theorem aux_sym_3085.P.aux_sym_5928 (snd : aux_sym_3085.auxDef_12220) (pl : aux_sym_5167.aux_sym_6953.AuxNs4104.aux_decl_999) : aux_sym_3085.auxDef_10081 := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := aux_decl_324 s.aux_sym_5355.sg
  obtain ⟨L, q, aux_sym_829, hq, hL⟩ := aux_lem_168 s.emb.tr
  have := aux_sym_8218
  obtain ⟨z, ⟨z0, aux_sym_2279⟩, aux_sym_3395⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (aux_sym_829.comp (h2.comp π.symm.surjective))
    (aux_sym_294 aux_sym_3085.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (aux_decl_721 h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, aux_sym_6612, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (aux_sym_363 K)).2.2.1 (s.j (χ (π.symm z))) (hL _ aux_sym_3395)
  have e' : aux_decl_202 (matrixComplexDef_130 s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ aux_sym_6612)
  exact ⟨{
    p := matrixComplexDef_130 s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    aux_sym_6535 := fun b => (hY b).1
    down_up := h1
    aux_sym_9975 := fun σ h => (h3 σ h).1
    fld_2228 := fun σ h => (h3 σ h).2.1
    fld_118 := fun σ h => (h3 σ h).2.2.1
    fld_2371 := fun σ h => (h3 σ h).2.2.2
    aux_sym_9801 := add
    dependent := dep
    equations := eqn
    aux_sym_7162 := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero aux_sym_6612 z0), e'.symm ▸ aux_sym_2279, hξ⟩ }⟩
