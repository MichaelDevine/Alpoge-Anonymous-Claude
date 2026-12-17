module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

open aux_sym_4157 MvPolynomial

variable {p : ℕ}

private lemma zmod_eq_zero_lem_3 (Λ : PeriodPair) : aux_sym_728 Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [aux_sym_728]

private lemma weierstrass_aeval_of_mvpoly_lem (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (weierstrassComplexDef_3 Λ) (rename (zmodDef_179 h a) P) =
      aeval ![Λ.weierstrassP (aux_sym_8280 Λ h a), Λ.derivWeierstrassP (aux_sym_8280 Λ h a),
        Λ.g₂ / 2] P := by
  have aux_sym_6589 : weierstrassComplexDef_3 Λ ∘ zmodDef_179 h a = ![Λ.weierstrassP (aux_sym_8280 Λ h a),
      Λ.derivWeierstrassP (aux_sym_8280 Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, aux_sym_6589]

private lemma mvpoly_complex_mem_of_matrix_lem [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (weierstrassComplexDef_3 Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (auxDef_4741 p) ℤ) =
      ∑ i, (b i : ℂ) * weierstrassZmodComplexDef_3 Λ (S i m) := by
  simp [weierstrassZmodComplexDef_3, weierstrassComplexDef_3, aux_sym_8280, zmod_eq_zero_lem_3]

theorem aux_lem_3375 : auxDef_4175 := by
  intro h_step_47231 h_step_40647 p _ Λ Q N S b a k hp hQ
  rw [h_step_40647 p Λ _ _ k hp, mvpolyMatrixZmodDef_3, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, mvpoly_complex_mem_of_matrix_lem, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, weierstrass_aeval_of_mvpoly_lem, weierstrass_aeval_of_mvpoly_lem,
      ← hQ _ _ (h_step_47231 p Λ (m 0) hp).1, ← hQ _ _ (h_step_47231 p Λ (m 1) hp).2]
    simp [mul_assoc]

end AuxNs3019.AuxNs6114.AuxNs3397
