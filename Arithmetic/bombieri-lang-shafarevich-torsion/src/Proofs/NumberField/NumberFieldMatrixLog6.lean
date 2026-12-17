import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs3717

theorem matrix_lem_48 (A : AuxStruct6) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.aux_sym_2528 ℓ U ⊔ A.B.aux_sym_2528 ℓ U') := by
  have cast : aux_sym_9362 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [AuxNs4244.matrixEnnrealNnrealDef_2, cast, A.B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]

theorem matrix_ne_lem_2 (A : AuxStruct6) {U U' : A.M.Sub Unit} (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') :
    A.B.auxDef_10820 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.aux_sym_6126 U') ≠ ∞ :=
  A.dg.summable _ _ (AuxStruct26.AuxNs457.aux_sym_6126 hU hU')

theorem ne_of_log_ennreal_lem {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem log_of_ennreal_nnreal_lem {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end AuxNs3717

open AuxNs3717 in
theorem aux_lem_949 : AuxNs3717 := by
  intro A U U' hU hU'
  have h := matrix_ne_lem_2 A hU hU'
  simp only [AuxNs4244.auxDef_10820, matrix_lem_48] at h
  exact ⟨ne_of_log_ennreal_lem h, log_of_ennreal_nnreal_lem h⟩

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
