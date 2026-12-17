module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

private lemma sum_eq_lem_699 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) (j : Fin g) :
    matrixSumDef_12 n j j = ∑ s, auxDef_12507 n s j ^ 2 := by
  simp [matrixSumDef_12, Matrix.sum_apply, sq]

private lemma sum_le_lem_321 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) (s : auxDef_9213 m) (j : Fin g) :
    auxDef_12507 n s j ^ 2 ≤ ∑ i, matrixSumDef_12 n i i := by
  have diag_nonneg : ∀ i, 0 ≤ matrixSumDef_12 n i i := fun i => by
    rw [sum_eq_lem_699]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc auxDef_12507 n s j ^ 2 ≤ ∑ t, auxDef_12507 n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => auxDef_12507 n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = matrixSumDef_12 n j j := (sum_eq_lem_699 n j).symm
    _ ≤ ∑ i, matrixSumDef_12 n i i :=
        Finset.single_le_sum (f := fun i => matrixSumDef_12 n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma aux_le_lem_2542 {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma aux_le_lem_10558 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ} (hM : 0 < M)
    (n : auxDef_9213 m → Fin g → ℤ) (s : auxDef_9213 m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |auxDef_12507 n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((auxDef_8973 s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have aux_sym_4153 : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((auxDef_8973 s).1 j).isLt
  have hu : auxDef_12507 n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (auxDef_12507 n s j)
    linarith
  · have := le_abs_self (auxDef_12507 n s j)
    linarith

theorem aux_lem_15564 : matrixDef_340 g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : auxDef_9213 m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : matrixSumDef_12 n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : auxDef_12507 n s j ^ 2 ≤ T := by
    have := sum_le_lem_321 n s j
    rwa [hn] at this
  have h1 := aux_le_lem_2542 hsq
  have h2 := aux_le_lem_10558 hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end aux_sym_5167.aux_sym_6953
