module
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureMatrixNs60

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem aux_eq_lem_5205 (v : AuxNs269) (Z Z' : Fin (m + 1) → ℤ) : auxDef_22 v (Z + Z') = auxDef_22 v Z + auxDef_22 v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (matrixDef_314 m s) Z Z'

private theorem aux_eq_lem_10021 (v : AuxNs269) (Z Z' : Fin (m + 1) → ℤ) : auxDef_22 v (Z - Z') = auxDef_22 v Z - auxDef_22 v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (matrixDef_314 m s) Z Z'

private theorem aux_eq_lem_12505 (v : AuxNs269) (c : ℤ) (Z : Fin (m + 1) → ℤ) : auxDef_22 v (c • Z) = c • auxDef_22 v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (matrixDef_314 m s) c Z

theorem aux_eq_lem_987 (v : AuxNs269) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    auxDef_10052 v i (x + y) = auxDef_10052 v i x + auxDef_10052 v i y := by
  funext p
  exact congrFun (aux_eq_lem_5205 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem aux_eq_lem_6722 (v : AuxNs269) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    auxDef_10052 v i (x - y) = auxDef_10052 v i x - auxDef_10052 v i y := by
  funext p
  exact congrFun (aux_eq_lem_10021 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem aux_eq_lem_12463 (v : AuxNs269) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    auxDef_10052 v i (c • x) = c • auxDef_10052 v i x := by
  funext p
  exact congrFun (aux_eq_lem_12505 v c (fun l => x (p.1, l))) p.2

private theorem aux_lem_2264 (s : ℤ) (aux_sym_9143 : k ≤ m) (D : AuxStruct196 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    auxDef_22 (some s) (fun j => auxDef_4143 (m := m) k D (φ, j)) l =
      auxDef_22 (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : auxDef_22 (some s) (fun j => auxDef_4143 (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [auxDef_22, aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314, auxDef_4143, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : auxDef_22 (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [auxDef_22, aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem aux_eq_lem_16619 (s : ℤ) {i : ℕ} (hi : i ≤ k) (aux_sym_9143 : k ≤ m) {D D' : AuxStruct196 κ k → ℤ}
    (h : auxDef_10052 (some s) i D = auxDef_10052 (some s) i D') :
    auxDef_10052 (some s) i (auxDef_4143 (m := m) k D) = auxDef_10052 (some s) i (auxDef_4143 (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [auxDef_10052] at e ⊢
  rw [aux_lem_2264 s aux_sym_9143 D p.1 p.2 hl, aux_lem_2264 s aux_sym_9143 D' p.1 p.2 hl]
  exact e

private theorem aux_le_lem_3056 (D : AuxStruct196 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    auxDef_22 none (fun j => auxDef_4143 (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [auxDef_22, Function.comp, auxDef_4143, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem aux_eq_zero_lem_722 {i : ℕ} (hi : i + k < m) (D : AuxStruct196 κ k → ℤ) :
    auxDef_10052 none i (auxDef_4143 (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [auxDef_10052, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [aux_le_lem_3056]
  simp only [hk, ↓reduceDIte]

theorem aux_eq_lem_12083 {i : ℕ} (hi : m ≤ i + k) (aux_sym_9143 : k ≤ m) {D D' : AuxStruct196 κ k → ℤ}
    (h : auxDef_10052 none (i + k - m) D = auxDef_10052 none (i + k - m) D') :
    auxDef_10052 none i (auxDef_4143 (m := m) k D) = auxDef_10052 none i (auxDef_4143 (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [auxDef_10052]
  rw [aux_le_lem_3056, aux_le_lem_3056]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [auxDef_10052, auxDef_22, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end aux_sym_10207.AuxNs77.MeasureMatrixNs60
