module
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasureZmodPrime162
public import Proofs.Measure.MeasureMatrixZmod31
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs933
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime]

def matrixZmodDef_24 (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem of_zmod_lem_47 (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (matrixZmodDef_24 n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [matrixZmodDef_24, Matrix.det_fin_two_of]
  | coe s => simp [matrixZmodDef_24, Matrix.det_fin_two_of]

theorem eq_of_zmod_lem_352 {n : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    aux_sym_378 (matrixZmodDef_24 n v 0) ![E₁, E₂] = aux_sym_4010 E₁ E₂ v := by
  rw [AuxNs3348.aux_eq_lem_3432]
  cases v with
  | infty => funext ω; simp [matrixZmodDef_24, aux_sym_4010]
  | coe s => funext ω; simp [matrixZmodDef_24, aux_sym_4010]

theorem eq_of_zmod_lem_120 {n : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    aux_sym_378 (matrixZmodDef_24 n v 1) ![E₁, E₂] = aux_sym_8286 E₁ E₂ v := by
  rw [AuxNs3348.aux_eq_lem_3432]
  cases v with
  | infty => funext ω; simp [matrixZmodDef_24, aux_sym_8286]
  | coe s => funext ω; simp [matrixZmodDef_24, aux_sym_8286]

theorem zmod_eq_lem_245 {n : ℕ} (hn : 1 ≤ n) : aux_sym_1611 p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [aux_sym_1611, ZMod.val_one]

theorem zmod_eq_lem_122 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : aux_sym_1611 p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold aux_sym_1611
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem zmod_eq_zero_lem_7 {n : ℕ} : aux_sym_1611 p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [aux_sym_1611]

theorem zmod_eq_lem_55 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : aux_sym_1611 p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact zmod_eq_lem_122 hn s

theorem eq_of_zmod_lem_136 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    aux_sym_623 i (matrixZmodDef_24 n v 0) ![E₁, E₂] = aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [aux_sym_623, aux_sym_378, matrixZmodDef_24, aux_sym_4010, Fin.sum_univ_two, zmod_eq_lem_245 hn, zmod_eq_lem_55 hn, zmod_eq_zero_lem_7]
  | coe s => simp [aux_sym_623, aux_sym_378, matrixZmodDef_24, aux_sym_4010, Fin.sum_univ_two, zmod_eq_lem_245 hn, zmod_eq_lem_55 hn, zmod_eq_zero_lem_7]

theorem eq_of_zmod_lem_181 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    aux_sym_623 i (matrixZmodDef_24 n v 1) ![E₁, E₂] = aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [aux_sym_623, aux_sym_378, matrixZmodDef_24, aux_sym_8286, Fin.sum_univ_two, zmod_eq_lem_245 hn, zmod_eq_lem_55 hn, zmod_eq_zero_lem_7]
  | coe s => simp [aux_sym_623, aux_sym_378, matrixZmodDef_24, aux_sym_8286, Fin.sum_univ_two, zmod_eq_lem_245 hn, zmod_eq_lem_55 hn, zmod_eq_zero_lem_7]

end aux_sym_9833.Cone.AuxNs933
