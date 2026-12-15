import Proofs.CoreArithmetic.CoreArithmeticNs3110ConvexMeasureEq
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix

namespace Arithmetic2.AbelianHeights.Dual

open CoreArithmeticNs2522 Matrix

namespace CoreArithmeticNs3110

variable {g : ℕ}

private def matrixDef_908 (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : CoreArithmeticNs1168.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem polynomial_rings_eq_of_matrix_lem_168 (τ : Matrix (Fin g) (Fin g) ℂ) : convex_measure_exists_lem_240 τ = CoreArithmeticNs1168.K.convex_measure_exists_lem_240 τ ∘ matrixDef_908 g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (CoreArithmeticNs1168.K.artinGaloisDef_132 fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [CoreArithmeticNs1168.K.artinGaloisDef_132]
  simp [Function.comp_def, CoreArithmeticNs1168.K.convex_measure_exists_lem_240, matrixDef_908, hc, convex_measure_exists_lem_240, fromCols_mulVec]

private theorem inj_abs_eq_lem_22 : Function.Injective (matrixDef_908 g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem polynomial_rings_eq_lem_4524 : DenseRange (matrixDef_908 g) := by
  have e : matrixDef_908 g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end CoreArithmeticNs3110

open CoreArithmeticNs3110 in
theorem polynomial_rings_eq_lem_3210 : IsCoreArithmeticEqPred2826 := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : CoreArithmeticNs1168.K.MatrixLinearNs1282 τ := hτ.1
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  have hper : convex_measure_exists_lem_240 τ = P ∘ matrixDef_908 g := by rw [polynomial_rings_eq_of_matrix_lem_168, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (core_arithmetic_iff_of_matrix_lem_6 _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨diff_eq_lem_16 s c, convex_measure_eq_lem_7588 g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap ArtinGaloisStruct462 ℂ) = algebraMap ArtinGaloisStruct462 ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.submodule_mem_lem_6 (y := fun i => σ (matrixDef_362 M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap ArtinGaloisStruct462 ℂ) (matrixDef_362 M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp polynomial_rings_eq_lem_4524 P.continuous
  · rw [hper]
    exact P.injective.comp inj_abs_eq_lem_22

end Arithmetic2.AbelianHeights.Dual
