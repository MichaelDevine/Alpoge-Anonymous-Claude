import Proofs.NumberField.NumberFieldMvpolyPowerSeries2

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

section h_step_53080
variable {k : Type} [Field k] {d : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def mvpolyMatrixFinsetDef_5 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else aux_sym_636 c a (pderiv (.inr l) (𝓛.R i))

theorem aux_sym_2151 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = aux_sym_636 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, aux_sym_636]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [aux_sym_636]

theorem mvpoly_lem_10 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem mvpoly_aeval_eq_lem_48 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = aux_sym_636 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [mvpoly_lem_10, aux_sym_2151]

theorem aux_injective_lem_334 (h : auxDef_13735 𝓛 c a) :
    Function.Injective (mvpolyMatrixFinsetDef_5 𝓛 c a).mulVecLin := by
  unfold auxDef_13735 mvpolyFinsetAevalDef_14 at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mvpoly_aeval_eq_lem_48, mul_comm]

end h_step_53080

theorem aux_decl_851 : auxDef_1953 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (aux_injective_lem_334 𝓛 c a h)
  choose v aux_sym_6589 using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (aux_sym_6589 i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have aux_sym_8036 : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (aux_sym_6589 b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mvpolyMatrixFinsetDef_5, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, aux_sym_8036]

end aux_sym_5167.AuxNs108
