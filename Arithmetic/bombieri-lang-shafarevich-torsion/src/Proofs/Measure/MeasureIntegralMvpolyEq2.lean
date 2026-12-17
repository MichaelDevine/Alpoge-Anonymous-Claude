import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.MvPolynomial.MvpolyMatrixDet128

noncomputable section

open Matrix Topology aux_sym_4033 Filter MeasureTheory MvPolynomial

namespace aux_sym_7646.aux_sym_8701.aux_sym_4603

variable {n N r : ℕ}

theorem aux_sym_6106 (D : auxDef_5440) (Z : AuxNs6851 n) (x : Z.M) : (∀ Ω : Z.M → ℂ, detComplexDef_3 Ω (chartAt (E n) x) (chartAt (E n) x x) = Ω x) ∧
    ∀ γ : Z.M → aux_sym_5046 n, auxDef_9352 γ (chartAt (E n) x) (chartAt (E n) x x) = γ x := by
  have j : aux_sym_211 (.id ℝ (E n)) = 1 := by
    ext i j
    simp [aux_sym_211, Pi.single_apply, one_apply]
  simp [detComplexDef_3, auxDef_9352, pull, ((D n Z).2.1 x).1, j]

theorem aux_decl_22 (L : AuxStruct51) {Z : AuxNs6851 n} {γ : Fin r → Z.M → aux_sym_5046 n} {c : AuxStruct121 n Z.M} {y : E n} (h : ∀ i, ∃ θ, complexEventuallyNhdsDef_26 (auxDef_9352 (γ i) c) θ y) :
    ContinuousAt (auxDef_9352 (fun x => ∑ i, γ i x) c) y := by
  obtain ⟨m, ⟨G⟩⟩ := L.aux_sym_10825 n
  have : auxDef_9352 (fun x => ∑ i, γ i x) c = fun y => ∑ i, auxDef_9352 (γ i) c y := by
    ext1 y
    simp [auxDef_9352, pull, Finset.mul_sum, Finset.sum_mul]
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨θ, h⟩ := h i
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 _ θ y h).self_of_nhds.1 j k).continuousAt

theorem aux_sym_1508 {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) (f : aux_sym_7951 N) :
    ∃ A, HasFDerivAt (𝕜 := ℂ) (fun z => eval (q z) f) A y ∧ ∀ w, A w = ∑ i, eval (q y) (pderiv i f) * fderiv ℂ q y w i := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa using hasFDerivAt_const a y, by simp⟩
  | add f g a b =>
    obtain ⟨A, a, a'⟩ := a
    obtain ⟨B, b, b'⟩ := b
    exact ⟨A + B, by simpa using a.fun_add b, fun w => by simp [a', b', add_mul, Finset.sum_add_distrib]⟩
  | mul_X f i a =>
    obtain ⟨A, a, a'⟩ := a
    refine ⟨_, by simpa only [map_mul, eval_X] using a.fun_mul (hasFDerivAt_pi'.1 h.hasFDerivAt i), fun w => ?_⟩
    simp [a', add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite (eval (q y)), mul_assoc]

theorem aux_decl_380 {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) {I : Ideal (aux_sym_7951 N)} {l : Fin N}
    (e : ∀ᶠ z in 𝓝 y, aux_sym_7508 I (RingHom.id ℂ) (q z) ∧ q z l = 1) (a : Fin n) : aux_decl_36 q y a ∈ aux_sym_7646.aux_decl_207 I (RingHom.id ℂ) (q y) ∧ aux_decl_36 q y a l = 0 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨A, b, c⟩ := aux_sym_1508 h f
    have : A = 0 := b.unique ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.1.2 f hf))
    exact (c _).symm.trans (by rw [this]; rfl)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 h.hasFDerivAt l).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.2))) _

theorem submodule_aux {a b e : ℕ} {I : Ideal (aux_sym_7951 N)} {γ} (h : AuxNs3658 n a b e I γ) {x : E N} (hx : aux_sym_7508 I (RingHom.id ℂ) x) :
    ∃ T : Submodule ℂ (E N), Module.finrank ℂ T = n + 1 ∧ ∀ w, w ∈ T ↔ w ∈ aux_sym_7646.aux_decl_207 I (RingHom.id ℂ) x := by
  obtain ⟨w, c, p, q, -⟩ := h.2 ℂ (RingHom.id ℂ) x hx.1 hx.2
  exact ⟨_, (finrank_span_eq_card p).trans (Fintype.card_fin _), fun w => q ▸ Iff.rfl⟩

theorem int (L : detComplexNormDef) {Z : AuxNs6851 n} {μ : Measure Z.M} (v : Z.measurableMeasureIntegralDef_2 μ) {f g : Z.M → ℝ} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (aux_sym_1305 : ∀ x, 0 ≤ f x)
    (c : Continuous fun x => g x / (Z.g x).det.re) (h : ∀ x, f x ≤ b * s ^ 2 * g x) :
    ∫ x, f x / (Z.g x).det.re ∂μ ≤ (a + b * |∫ x, g x / (Z.g x).det.re ∂μ|) * s ^ 2 := by
  have := v.1
  have p := fun x => (((L n).2.1 _ (Z.pos x)).1).le
  calc _ ≤ ∫ x, b * s ^ 2 * (g x / (Z.g x).det.re) ∂μ := integral_mono_of_nonneg (.of_forall fun x => div_nonneg (aux_sym_1305 x) (p x))
        ((c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        (.of_forall fun x => (div_le_div_of_nonneg_right (h x) (p x)).trans_eq (mul_div_assoc _ _ _))
    _ ≤ b * s ^ 2 * |∫ x, g x / (Z.g x).det.re ∂μ| := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg ha (sq_nonneg s)]

end aux_sym_7646.aux_sym_8701.aux_sym_4603
