module

public import Proofs.Weierstrass.WeierstrassNumberFieldPoly7

@[expose] public section

namespace AuxNs3019.AuxNs4284

open IsDedekindDomain NumberField Polynomial

theorem exists_of_number_field_finset_lem (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ g, numberFieldIdealFinsetDef F S g :=
  ⟨max (discr F).natAbs (∏ v ∈ S, Ideal.absNorm v.asIdeal),
    (le_max_left _ _).trans Nat.lt_two_pow_self.le, (le_max_right _ _).trans Nat.lt_two_pow_self.le⟩

theorem aux_lem_32561 : polyCoeffAevalDef 1 3 (2 / 3 : ℚ) := by
  refine ⟨C 3 * X + C (-2), fun h => ?_, natDegree_linear_le, fun i => ?_, ?_⟩
  · simpa using congrArg (fun P : ℤ[X] => P.coeff 0) h
  · rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num

theorem aux_lem_3085 {m : ℕ → ℕ → ℕ} (h : numberFieldFinrankFinsetDef_29 m) :
    weierstrassNumberFieldPrimeDef_7 := fun F _ _ S => by
  obtain ⟨g, hg⟩ := exists_of_number_field_finset_lem F S
  exact Set.finite_of_encard_le_coe (h F S g hg)

end AuxNs3019.AuxNs4284
