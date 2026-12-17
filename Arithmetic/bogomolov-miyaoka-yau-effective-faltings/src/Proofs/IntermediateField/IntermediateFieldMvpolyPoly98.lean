import Proofs.General.AuxLemmas811

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5216

namespace aux_sym_5167.AuxNs5921.AuxNs5975

scoped instance (priority := high) h_step_3257 : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def auxDef_5222 : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem aux_ne_zero_lem_1172 : auxDef_5222 ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [auxDef_5222] using h

def aux_sym_215 : AuxNs400 ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  intermediate_field_fld_3 := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def mvpolyDef_13 : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem aeval_eq_lem_86 : aeval aux_sym_215.x mvpolyDef_13 = auxDef_5222 := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def auxDef_13688 : AuxNs4000 aux_sym_215 where
  count := 1
  size := 1
  eqn _ _ := mvpolyDef_13
  deg _ := 6
  level := 2
  weight _ := 1
  aux_sym_1705 := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [aeval_eq_lem_86]; exact aux_ne_zero_lem_1172⟩

def aux_sym_363 : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / auxDef_5222

end aux_sym_5167.AuxNs5921.AuxNs5975
