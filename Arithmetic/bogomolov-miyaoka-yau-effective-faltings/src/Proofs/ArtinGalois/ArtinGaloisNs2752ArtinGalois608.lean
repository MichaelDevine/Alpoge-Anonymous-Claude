import Proofs.CoreArithmetic.ArtinGaloisNs2722ArtinGaloisEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.WittSubspaceNs904

namespace Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752

scoped instance (priority := high) h_step_hyp_3702 : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def artinGaloisDef_608 : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem artin_galois_ne_zero_lem_874 : artinGaloisDef_608 ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [artinGaloisDef_608] using h

def poly_eq_lem_2 : ArtinGaloisNs80 ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  adjoin_x := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def mvpolyPolyDef_68 : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem artin_galois_eq_lem_5354 : aeval poly_eq_lem_2.x mvpolyPolyDef_68 = artinGaloisDef_608 := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def artinGaloisDef_1570 : PolynomialRingsNs1372 poly_eq_lem_2 where
  count := 1
  size := 1
  eqn _ _ := mvpolyPolyDef_68
  deg _ := 6
  level := 2
  weight _ := 1
  witt_subspace_le_lem_176 := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [artin_galois_eq_lem_5354]; exact artin_galois_ne_zero_lem_874⟩

def ArtinGaloisStruct12 : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / artinGaloisDef_608

end Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752
