module
public import Proofs.MvPolynomial.MvpolyPolyMatrixLe11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2481
open MvPolynomial

variable {K : Type*} [Field K]

def auxDef_10658 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def mvpolyAlgHomAevalDef_26 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem eq_of_mvpoly_lem_245 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    auxDef_10658 α α' b b' (mvpolyAlgHomAevalDef_26 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (auxDef_10658 α α' b b').comp (mvpolyAlgHomAevalDef_26 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [auxDef_10658, mvpolyAlgHomAevalDef_26]
      linear_combination X 0 * hinv
    · simp [auxDef_10658, mvpolyAlgHomAevalDef_26]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem eq_of_mvpoly_lem_161 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    mvpolyAlgHomAevalDef_26 α α' b b' (auxDef_10658 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (mvpolyAlgHomAevalDef_26 α α' b b').comp (auxDef_10658 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [auxDef_10658, mvpolyAlgHomAevalDef_26]
      linear_combination (X 0 + C b) * hinv
    · simp [auxDef_10658, mvpolyAlgHomAevalDef_26]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem eq_of_mvpoly_lem_277 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    auxDef_10658 α α' b b' (shift b b' G) = auxDef_10658 α α' 0 0 G := by
  have key : (auxDef_10658 α α' b b').comp (shift b b') = auxDef_10658 α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [auxDef_10658, shift]
  exact congrArg (fun φ => φ G) key

theorem eq_of_mvpoly_lem_274 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    auxDef_10658 α α' b b' (rename (Equiv.swap 0 1) G) = auxDef_10658 α' α b' b G := by
  simp only [auxDef_10658, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem eq_of_mvpoly_ring_hom_lem_15 {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (auxDef_10658 α α' b b' G) = auxDef_10658 (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [auxDef_10658]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [auxDef_10658]

end AuxNs2481
end aux_sym_5167.AuxNs288.AuxNs4518
