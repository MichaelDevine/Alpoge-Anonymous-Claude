import Proofs.CoreArithmetic.ArtinGaloisNs780AbsLe1476

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem core_arithmetic_eq_lem_20610 (c : Fin 4 → F) (k l m : Fin 4) :
    c m * mvpoly_poly_coeff_ne_zero_lem D c k l = c k * mvpoly_poly_coeff_ne_zero_lem D c m l + c l * mvpoly_poly_coeff_ne_zero_lem D c k m := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem core_arithmetic_eq_lem_19642 (c : Fin 4 → F) (k l : Fin 4) : v (mvpoly_poly_coeff_ne_zero_lem D c k l) = v (mvpoly_poly_coeff_ne_zero_lem D c l k) := by
  have : mvpoly_poly_coeff_ne_zero_lem D c k l = -mvpoly_poly_coeff_ne_zero_lem D c l k := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  rw [this, Valuation.map_neg]

theorem core_arithmetic_eq_lem_18384 [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 = c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination hD
  simp only [mvpoly_poly_coeff_ne_zero_lem]
  linear_combination -(D (c 3)) * e + c 3 * h'

def IsCoreArithmeticLePred494 (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)

theorem core_arithmetic_le_lem_6696 (c : Fin 4 → F) (k l : Fin 4) : v (mvpoly_poly_coeff_ne_zero_lem D c k l) ≤ IsCoreArithmeticLePred494 D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem core_arithmetic_exists_lem_198 (c : Fin 4 → F) : ∃ k l, v (mvpoly_poly_coeff_ne_zero_lem D c k l) = IsCoreArithmeticLePred494 D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem core_arithmetic_eq_lem_14694 (c : Fin 4 → F) : tensor_liouville_eq_lem D v c = IsCoreArithmeticLePred494 D v c / norm_le_lem v c ^ 2 := rfl

end
end Arithmetic2.ArtinGaloisNs780
