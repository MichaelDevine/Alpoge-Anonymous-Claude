module

public import Proofs.Polynomial.PolyMatrixCoeff3
public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Polynomial.PolyMatrixDet49
public import Proofs.Polynomial.PolyMatrixDet46
public import Proofs.Matrix.MatrixDetFinsetIff
public import Proofs.Measure.MeasurePolySubmodule2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778 aux_sym_10207.aux_sym_4778.AuxNs6776

variable {A : aux_sym_279} {k : ℕ}

theorem aux_eq_lem_3596 (c : ℤ) : (aux_sym_9362 ℚ (aux_sym_3825 c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_3825, aux_sym_9362, Matrix.mul_apply, Fin.sum_univ_two]

theorem aux_eq_lem_2664 (c : ℤ) (e : ℕ) : matrixDef_277 !![1, (c : ℚ); 0, 1] e = aux_sym_9362 ℚ (aux_sym_8814 c e) := by
  ext m n
  rw [AuxNs2728.aux_eq_lem_1548]
  simp [aux_sym_8814, aux_sym_9362]

theorem aux_lem_2397 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    aux_sym_47 W (aux_sym_9362 ℚ (aux_sym_8814 c N)) y (Fin.castLE hd m) =
      aux_sym_47 W (aux_sym_9362 ℚ (aux_sym_8814 c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [aux_sym_4249.aux_sym_9294, aux_sym_4249.aux_sym_9294,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [aux_sym_8814, aux_sym_9362]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem aux_eq_zero_lem_2066 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    aux_sym_47 W (aux_sym_9362 ℚ (aux_sym_8814 c N)) y m = 0 := by
  rw [aux_sym_4249.aux_sym_9294]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [aux_sym_8814, aux_sym_9362, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem aux_iff_lem_427 (E : AuxNs3693 A k) (node : Fin k → ℤ) (hg : ∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.aux_decl_973 e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8814 (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [AuxNs2728.aux_eq_lem_5943, aux_sym_10033.AuxNs777.i_inf_iff_lem]
  refine forall_congr' fun v => ?_
  rw [AuxNs2728.aux_sym_118, aux_sym_10033.AuxNs6545.eq_of_det_lem_6 (E.det v), AuxStruct26.Sub.iff_of_matrix_lem, AuxNs2728.aux_decl_4,
    aux_sym_10033.aux_iff_lem_857, hR v, E.cast v, hg v, aux_eq_lem_3596, aux_eq_lem_2664]

theorem aux_iff_lem_1453 (E : AuxNs3693 A k) (node : Fin k → ℤ) (hg : ∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.aux_decl_973 N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.aux_decl_973 (d + 1)).1 := by
  rw [aux_iff_lem_427 E node hg hR, aux_iff_lem_427 E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [aux_lem_2397 _ hd y hy] at hm
  · by_cases h_step_23904 : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← aux_lem_2397 _ hd y hy] at hm
      exact hm
    · rw [aux_eq_zero_lem_2066 _ y hy m (by omega)]
      exact zero_mem _


end aux_sym_10207.aux_sym_4778.AuxNs6776.AuxNs3676
