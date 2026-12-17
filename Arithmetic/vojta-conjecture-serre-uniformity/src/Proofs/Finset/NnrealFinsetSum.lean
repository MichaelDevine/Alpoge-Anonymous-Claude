import Proofs.Matrix.MatrixZmodPrime8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs1868

variable {n : ℕ}

def sumDef_16 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 Bool n κ x y * b y

def nnrealDef_47 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem eq_of_nnreal_lem_489 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    sumDef_16 κ (a + a') b = sumDef_16 κ a b + sumDef_16 κ a' b := by
  simp only [sumDef_16, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem eq_of_nnreal_lem_231 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    sumDef_16 κ a (b + b') = sumDef_16 κ a b + sumDef_16 κ a b' := by
  simp only [sumDef_16, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_11221 (κ : ℝ) (q r : Bool × Fin n) :
    sumDef_16 κ (nnrealDef_47 q) (nnrealDef_47 r) = aux_decl_156 Bool n κ q r := by
  simp only [sumDef_16, nnrealDef_47, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_lem_23998 (h : 0 < n) : nnrealDef_161 (⟨0, h⟩ : Fin n) = nnrealDef_47 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [nnrealDef_161, nnrealDef_47, Fin.ext_iff]

theorem aux_eq_lem_13714 {k : ℕ} (h : k + 1 < n) :
    nnrealDef_161 (⟨k + 1, h⟩ : Fin n) = nnrealDef_47 (false, ⟨k + 1, h⟩) + nnrealDef_47 (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [nnrealDef_161, nnrealDef_47, Fin.ext_iff]

theorem aux_eq_lem_2120 (h : 0 < n) :
    aux_sym_2299 (⟨0, h⟩ : Fin n) = nnrealDef_47 (false, ⟨0, h⟩) + nnrealDef_47 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [aux_sym_2299, nnrealDef_47, Fin.ext_iff]

theorem aux_eq_lem_13058 {k : ℕ} (h : k + 1 < n) :
    aux_sym_2299 (⟨k + 1, h⟩ : Fin n) = (nnrealDef_47 (false, ⟨k + 1, h⟩) + nnrealDef_47 (true, ⟨k + 1, h⟩)) +
      (nnrealDef_47 (false, ⟨k, by omega⟩) + nnrealDef_47 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [aux_sym_2299, nnrealDef_47, Fin.ext_iff]

end AuxNs1868

open AuxNs1868 in
theorem aux_lem_6077 : AuxNs1868 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j aux_sym_5944 hw
  have key : ∀ a b, aux_sym_6129 (ξ Z w a) (ξ Z w b) = sumDef_16 κ a b := fun a b => hξ.gram Z w a b aux_sym_5944 hw
  rw [← aux_sym_2604, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [aux_lem_23998 hj, aux_eq_lem_2120 hj]
    simp only [eq_of_nnreal_lem_489, eq_of_nnreal_lem_231, aux_eq_lem_11221]
    simp [aux_decl_156]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [aux_eq_lem_13714 hj, aux_eq_lem_13058 hj]
    simp only [eq_of_nnreal_lem_489, eq_of_nnreal_lem_231, aux_eq_lem_11221]
    simp [aux_decl_156]
    exact ⟨by ring, by ring, by ring⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
