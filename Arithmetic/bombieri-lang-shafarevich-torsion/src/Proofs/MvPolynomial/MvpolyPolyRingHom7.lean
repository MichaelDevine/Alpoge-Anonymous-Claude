import Proofs.Convex.ConvexMvpolyPoly5

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475.R

theorem aux_lem_28841 : aux_sym_3759 := by
  intro E d D a
  let j : MvPolynomial d ℂ →+* D → ℂ := Pi.ringHom fun w : D => MvPolynomial.eval (a w)
  letI := j.toAlgebra
  have key : ∀ φ : E → ℂ, AuxNs1017 D a φ ↔ IsAlgebraic (MvPolynomial d ℂ) (fun w : D => φ w) := by
    intro φ
    refine exists_congr fun P => and_congr_right fun _ => ?_
    have e : ∀ w : D, Polynomial.aeval (fun w : D => φ w) P w = aux_sym_7206 P (a w) (φ w) := fun w => by
      rw [aux_sym_7206, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ P j (Pi.evalRingHom (fun _ : D => ℂ) w) _
    exact ⟨fun h => funext fun w => (e w).trans (h w w.2), fun h w hw => (e ⟨w, hw⟩).symm.trans (congrFun h _)⟩
  have h2 : ∀ R : MvPolynomial d ℂ, AuxNs1017 D a fun w => MvPolynomial.eval (a w) R := fun R =>
    (key _).2 (isAlgebraic_algebraMap R)
  have aux_sym_1264 : ∀ φ ψ, AuxNs1017 D a φ → AuxNs1017 D a ψ → AuxNs1017 D a fun w => φ w + ψ w := fun φ ψ h h' =>
    (key _).2 (((key φ).1 h).add ((key ψ).1 h'))
  have hmul : ∀ φ ψ, AuxNs1017 D a φ → AuxNs1017 D a ψ → AuxNs1017 D a fun w => φ w * ψ w := fun φ ψ h h' =>
    (key _).2 (((key φ).1 h).mul ((key ψ).1 h'))
  have h1 : ∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, AuxNs1017 D a fun w => φ w k) →
      AuxNs1017 D a fun w => MvPolynomial.eval (φ w) R := by
    intro κ φ R h
    induction R using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using h2 (MvPolynomial.C c)
    | add p q hp hq => simpa only [map_add] using aux_sym_1264 _ _ hp hq
    | mul_X p k hp => simpa only [map_mul, MvPolynomial.eval_X] using hmul _ _ hp (h k)
  refine ⟨h1, h2, fun φ ψ h h' => ⟨aux_sym_1264 φ ψ h h', hmul φ ψ h h'⟩, fun φ h h0 => ?_, fun φ q hq h => ?_,
    fun κ ξ φ R h h' => ?_⟩
  · letI : Invertible (fun w : D => φ w) := ⟨fun w => (φ w)⁻¹, funext fun w => inv_mul_cancel₀ (h0 w w.2),
      funext fun w => mul_inv_cancel₀ (h0 w w.2)⟩
    exact (key _).2 ((key φ).1 h).invOf
  · exact (key φ).2 (IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hq) ((key _).1 h))
  · induction R using Polynomial.induction_on with
    | C c => simpa only [aux_sym_7206, Polynomial.map_C, Polynomial.eval_C] using h1 κ ξ c h
    | add p q hp hq => simpa only [aux_sym_7206, Polynomial.map_add, Polynomial.eval_add] using aux_sym_1264 _ _ hp hq
    | monomial n c hp =>
      simpa only [aux_sym_7206, pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X,
        Polynomial.eval_X] using hmul _ _ hp h'

end aux_sym_9078.aux_sym_5475.R
