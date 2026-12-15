import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

section h_step_hyp_59968
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def mvpolyPolyMatrixDef_146 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = abelianHeightsDef_36 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, abelianHeightsDef_36]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [abelianHeightsDef_36]

theorem deriv_eq_of_mvpoly_poly_lem_6 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem deriv_eq_of_mvpoly_poly_lem_76 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]

theorem inj_prop_lem_216 (h : IsMvpolyPolyPropPred234 𝓛 c a) :
    Function.Injective (mvpolyPolyMatrixDef_146 𝓛 c a).mulVecLin := by
  unfold IsMvpolyPolyPropPred234 IsMvpolyPolyPropPred238 at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [deriv_eq_of_mvpoly_poly_lem_76, mul_comm]

end h_step_hyp_59968

theorem cardDef_86 : PolynomialRingsStruct82 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (inj_prop_lem_216 𝓛 c a h)
  choose v core_arithmetic_eq_lem_15176 using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (core_arithmetic_eq_lem_15176 i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have coeff_ne_zero_of_val_lem : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (core_arithmetic_eq_lem_15176 b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_146, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, coeff_ne_zero_of_val_lem]

end Arithmetic2.RelativeForm
