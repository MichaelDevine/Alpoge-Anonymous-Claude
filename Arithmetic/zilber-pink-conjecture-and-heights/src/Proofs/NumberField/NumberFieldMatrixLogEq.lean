import Proofs.NumberField.NumberFieldMatrixLog3
import Proofs.Measure.MeasurePolyMatrixEq22
import Proofs.Polynomial.PolyMatrixDet49

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4483

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_lem_8687 {R : Type} [CommRing R] (s : R) : matrixDef_184 s * matrixDef_184 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_184, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_injective_lem_13 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (matrixDef_277 (matrixDef_184 s) e).mulVec := by
  have h : matrixDef_277 (matrixDef_184 (-s)) e * matrixDef_277 (matrixDef_184 s) e = 1 := by
    rw [← eq_of_matrix_lem_552, aux_eq_lem_8687, matrix_eq_lem_212]
  intro v w hvw
  have := congrArg (matrixDef_277 (matrixDef_184 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem aux_le_lem_8260 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_le_lem_459 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    aux_sym_2211 (matrixDef_277 (matrixDef_184 s) e k i) ≤ e * (Real.log 2 + aux_sym_2211 s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_step_1308 : matrixDef_277 (matrixDef_184 s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    AuxNs2728.aux_eq_lem_1548 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have aux_sym_5406 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((matrixDef_277 (matrixDef_184 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_step_1308]
    refine (aux_le_lem_8260 s _ _ _).trans ?_
    exact mul_le_mul hch aux_sym_5406 (pow_nonneg (house_nonneg _) _) (by positivity)
  have aux_sym_5417 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at aux_sym_5417
  unfold aux_sym_2211
  rw [← hm]
  linarith

end AuxNs4483

theorem aux_lem_20975 : AuxNs4483 := by
  intro A s e S hS
  have h := A.dg.matrix_fld_5 (matrixDef_277 (matrixDef_184 s) e) S (e * (Real.log 2 + aux_sym_2211 s)) hS
    (AuxNs4483.matrix_injective_lem_13 s e) (AuxNs4483.log_le_lem_459 s e)
  rwa [Fintype.card_fin] at h

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
