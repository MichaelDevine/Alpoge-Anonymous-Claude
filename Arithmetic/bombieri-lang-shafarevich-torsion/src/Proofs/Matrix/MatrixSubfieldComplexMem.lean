module
public import Proofs.MvPolynomial.MvpolyMatrixRingHom23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

private theorem aux_mem_lem_2174 (hM : 0 < M) {m : auxDef_912 g M →₀ ℕ}
    (n : auxDef_1101 m → Fin g → ℤ) : complexExpSumDef_9 n ∈ subfieldComplexDef M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, auxDef_6545 n s j *
        (((auxDef_9345 s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((auxDef_9345 s.1).1 j : ℕ)) *
        ((auxDef_9345 s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [auxDef_6545]
    field_simp
  rw [complexExpSumDef_9, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((auxDef_9345 s.1).1 j : ℕ)) *
    ((auxDef_9345 s.1).2 j : ℕ)
  have h_step_7752 : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      complexExpDef_8 M 1 ^ r := by
    rw [complexExpDef_8, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h_step_7752]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem eq_of_matrix_lem_913 (hM : 0 < M) (m : auxDef_912 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : auxDef_1101 m → Fin g → ℤ | matrixSumDef_15 n = A} := by
  refine (Set.Finite.pi (t := fun _ : auxDef_1101 m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : auxDef_6545 n s j * auxDef_6545 n s j ≤ A j j := by
    rw [← hn, matrixSumDef_15, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => auxDef_6545 n s j * auxDef_6545 n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have aux_sym_4153 : (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((auxDef_9345 s.1).1 j).isLt
  have hu : auxDef_6545 n s j =
      n s j + (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |auxDef_6545 n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (auxDef_6545 n s j), abs_nonneg (auxDef_6545 n s j),
      sq_nonneg (|auxDef_6545 n s j| - 1)]
  have h1 := le_abs_self (auxDef_6545 n s j)
  have h2 := neg_abs_le (auxDef_6545 n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem aux_lem_10084 {m : auxDef_912 g M →₀ ℕ}
    (n : auxDef_1101 m → Fin g → ℤ) : (matrixSumDef_15 n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [matrixSumDef_15, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem aux_eq_lem_9813 (hM : 0 < M) {m : auxDef_912 g M →₀ ℕ}
    (n : auxDef_1101 m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * matrixSumDef_15 n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixSumDef_15 n j k =
      ((∑ s, (n s j * M + ((auxDef_9345 s.1).1 j : ℕ)) *
        (n s k * M + ((auxDef_9345 s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [matrixSumDef_15, Matrix.sum_apply, Matrix.of_apply, auxDef_6545]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem aux_eq_lem_14210 (hM : 0 < M) {m : auxDef_912 g M →₀ ℕ}
    (n : auxDef_1101 m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * sumDef_133 n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * sumDef_133 n j =
      ((∑ s, if auxDef_14093 s.1 then
        (M : ℤ) * (n s j * M + ((auxDef_9345 s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [sumDef_133, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [auxDef_6545]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem aux_lem_30242 (g M : ℕ) : matrixDef_301 g M := by
  intro hM m A v
  have hfin : Set.Finite {n : auxDef_1101 m → Fin g → ℤ |
      matrixSumDef_15 n = A ∧ sumDef_133 n = v} :=
    (eq_of_matrix_lem_913 hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun aux_sym_8036 => ?_⟩
  · have : Finite {n : auxDef_1101 m → Fin g → ℤ //
        matrixSumDef_15 n = A ∧ sumDef_133 n = v} := hfin
    have := Fintype.ofFinite {n : auxDef_1101 m → Fin g → ℤ //
        matrixSumDef_15 n = A ∧ sumDef_133 n = v}
    rw [matrixComplexSumDef_15, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (aux_mem_lem_2174 hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, aux_sym_6589⟩⟩ : Nonempty {n : auxDef_1101 m → Fin g → ℤ //
        matrixSumDef_15 n = A ∧ sumDef_133 n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact aux_sym_8036 (by rw [matrixComplexSumDef_15, tsum_empty])
    subst hA aux_sym_6589
    exact ⟨aux_lem_10084 n, aux_eq_lem_9813 hM n,
      aux_eq_lem_14210 hM n⟩

end aux_sym_5167.aux_sym_6953
