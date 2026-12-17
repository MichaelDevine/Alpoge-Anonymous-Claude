import Mathlib
import Proofs.MvPolynomial.MvpolyPolyFinrank5

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.V
open MvPolynomial aux_sym_10601.A

theorem aux_sym_216 : auxDef_11668 := by
  intro ι κ _ w Q hQ
  let φ : aux_sym_360 ι →+* MvPolynomial κ (aux_sym_360 ι ⧸ Q) :=
    eval₂Hom (C.comp (algebraMap ℂ (aux_sym_360 ι ⧸ Q))) (fun i => C (Ideal.Quotient.mk Q (X i)) * X (w i))
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, fun P => ?_⟩
  have key : ∀ c : κ → ℂ, eval (fun k => algebraMap ℂ (aux_sym_360 ι ⧸ Q) (c k)) (φ P) =
      Ideal.Quotient.mk Q (bind₁ (fun i => C (c (w i)) * X i) P) := by
    intro c
    have e : (eval (fun k => algebraMap ℂ (aux_sym_360 ι ⧸ Q) (c k))).comp φ =
        (Ideal.Quotient.mk Q).comp (bind₁ (fun i => C (c (w i)) * X i) : aux_sym_360 ι →ₐ[ℂ] aux_sym_360 ι).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [φ]
        rfl
      · intro i
        have hm : Ideal.Quotient.mk Q (C (c (w i))) = algebraMap ℂ (aux_sym_360 ι ⧸ Q) (c (w i)) := rfl
        simp [φ, hm, mul_comm]
    exact RingHom.congr_fun e P
  rw [RingHom.mem_ker]
  constructor
  · intro h c _
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, h, map_zero]
  · intro h
    have hinj : Function.Injective (algebraMap ℂ (aux_sym_360 ι ⧸ Q)) := (algebraMap ℂ (aux_sym_360 ι ⧸ Q)).injective
    refine MvPolynomial.funext_set (fun _ => algebraMap ℂ (aux_sym_360 ι ⧸ Q) '' ({0}ᶜ : Set ℂ))
      (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl.image hinj.injOn) fun x hx => ?_
    choose c hc using fun k => hx k (Set.mem_univ k)
    have hxc : x = fun k => algebraMap ℂ (aux_sym_360 ι ⧸ Q) (c k) := funext fun k => (hc k).2.symm
    subst hxc
    rw [key, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h c fun k => (hc k).1

end aux_sym_10601.V
