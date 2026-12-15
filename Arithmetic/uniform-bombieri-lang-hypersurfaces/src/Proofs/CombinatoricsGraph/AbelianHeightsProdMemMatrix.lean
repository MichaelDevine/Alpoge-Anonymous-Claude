module
public import Proofs.CombinatoricsGraph.AbelianHeightsNormProdEq
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem prod_mem_of_matrix_lem_18 (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    matrixDef_304 (S + Pi.single k {l}) τ a z =
      matrixSumMatrixDef_30 (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, matrixSumMatrixDef_30 (S i) τ (a i) (z i) := by
  rw [matrixDef_304, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem has_deriv_sum_eq_of_matrix_lem (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => matrixDef_304 S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * matrixDef_304 (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => matrixSumMatrixDef_30 (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => has_deriv_sum_eq_of_matrix_lem_4 (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => matrixDef_304 S τ a (z + t • V)) h ?_
  simp only [prod_mem_of_matrix_lem_18, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem has_deriv_sum_eq_of_matrix_lem_10 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => matrixDef_304 S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * matrixDef_304 (S + Pi.single k {j}) τ a z) 0 := by
  refine (has_deriv_sum_eq_of_matrix_lem S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem sum_eq_lem_1934 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    sumDef_56 (z + t • fun k => c k • Pi.single j 1) β =
      sumDef_56 z β + t • fun k => (∑ m, (matrixDef_762 k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (matrixDef_762 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (matrixDef_762 k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (matrixDef_762 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (matrixDef_762 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (matrixDef_762 k m : ℂ) * z m l +
        t * ((∑ m, (matrixDef_762 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem sum_lt_lem_168 (i k : Fin 4) : matrixDef_762 k i = matrixDef_762 i k := by
  fin_cases i <;> fin_cases k <;> simp [matrixDef_762]

private theorem sum_eq_lem_2096 (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem sum_eq_lem_1584 (i k : Fin 4) :
    ∑ m, (matrixDef_762 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = matrixDef_762 i k := by
  simp_rw [mul_comm (matrixDef_762 k _ : ℂ)]
  rw [sum_eq_lem_2096, sum_lt_lem_168]

theorem sum_prop_of_matrix_lem_16 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    matrixDef_304 (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      sumDef_108 a β * ∑ k, (matrixDef_762 i k : ℂ) *
        matrixDef_304 (Pi.single k {j}) τ (sumDef_470 a α) (sumDef_56 z β) := by
  have hL := has_deriv_sum_eq_of_matrix_lem_10 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, sumDef_108 a β *
      matrixDef_304 0 τ (sumDef_470 a α) (sumDef_56 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, sumDef_108 a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (matrixDef_762 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          matrixDef_304 (0 + Pi.single k {j}) τ (sumDef_470 a α) (sumDef_56 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [sum_eq_lem_1934]
    exact has_deriv_sum_eq_of_matrix_lem_10 0 hτ _ _ _ j
  have e : (fun t : ℂ => matrixDef_304 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, sumDef_108 a β *
        matrixDef_304 0 τ (sumDef_470 a α) (sumDef_56 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => combinatorics_graph_prop_of_matrix_sum_lem_8 hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_eq_lem_2096, sum_eq_lem_1584, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_prop_of_matrix_lem_14 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    matrixDef_304 (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      sumDef_108 a β * ∑ k, ∑ k', (matrixDef_762 i k : ℂ) * (matrixDef_762 i' k' : ℂ) *
        matrixDef_304 (Pi.single k {j} + Pi.single k' {j'}) τ (sumDef_470 a α) (sumDef_56 z β) := by
  have hL := has_deriv_sum_eq_of_matrix_lem_10 (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, sumDef_108 a β *
      ∑ k, (matrixDef_762 i k : ℂ) * matrixDef_304 (Pi.single k {j}) τ (sumDef_470 a α)
        (sumDef_56 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, sumDef_108 a β * ∑ k, (matrixDef_762 i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (matrixDef_762 k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          matrixDef_304 (Pi.single k {j} + Pi.single k' {j'}) τ (sumDef_470 a α) (sumDef_56 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [sum_eq_lem_1934]
    exact has_deriv_sum_eq_of_matrix_lem_10 _ hτ _ _ _ j'
  have e : (fun t : ℂ => matrixDef_304 (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, sumDef_108 a β *
        ∑ k, (matrixDef_762 i k : ℂ) * matrixDef_304 (Pi.single k {j}) τ (sumDef_470 a α)
          (sumDef_56 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => sum_prop_of_matrix_lem_16 hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_eq_lem_2096, sum_eq_lem_1584] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic2.AbelianHeights
