import Proofs.Matrix.MatrixAlgHomComplexEq
import Proofs.Measure.MeasureIntegrableIntegralLe11

namespace aux_sym_5167.aux_sym_6953.Dual

open AuxNs4304 Matrix

namespace AuxNs5336

variable {g : ℕ}

private def auxDef_14002 (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : AuxNs2092.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem aux_sym_9714 (τ : Matrix (Fin g) (Fin g) ℂ) : aux_sym_5201 τ = AuxNs2092.K.aux_sym_5201 τ ∘ auxDef_14002 g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (AuxNs2092.K.aux_sym_822 fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [AuxNs2092.K.aux_sym_822]
  simp [Function.comp_def, AuxNs2092.K.aux_sym_5201, auxDef_14002, hc, aux_sym_5201, fromCols_mulVec]

private theorem aux_injective_lem_255 : Function.Injective (auxDef_14002 g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem aux_lem_20528 : DenseRange (auxDef_14002 g) := by
  have e : auxDef_14002 g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end AuxNs5336

open AuxNs5336 in
theorem aux_lem_14484 : auxDef_13161 := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : AuxNs2092.K.aux_sym_4990 τ := hτ.1
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  have hper : aux_sym_5201 τ = P ∘ auxDef_14002 g := by rw [aux_sym_9714, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (iff_of_matrix_complex_lem_3 _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨complex_deriv_lem_25 s c, aux_lem_32920 g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap aux_sym_7787 ℂ) = algebraMap aux_sym_7787 ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.aux_decl_184 (y := fun i => σ (aux_sym_3667 M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap aux_sym_7787 ℂ) (aux_sym_3667 M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp aux_lem_20528 P.continuous
  · rw [hper]
    exact P.injective.comp aux_injective_lem_255

end aux_sym_5167.aux_sym_6953.Dual
