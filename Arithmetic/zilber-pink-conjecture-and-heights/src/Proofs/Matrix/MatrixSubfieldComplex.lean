module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

private lemma aux_lem_8074 (hM : 0 < M) {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) (s : auxDef_9213 m) (j : Fin g) :
    (M : ℚ) * auxDef_12507 n s j =
      (((M : ℤ) * n s j + (((auxDef_8973 s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [auxDef_12507]
  push_cast
  field_simp

private lemma sum_eq_lem_680 (hM : 0 < M) {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) :
    complexExpSumDef_4 n = complexExpDef_8 M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((auxDef_8973 s).1 j : ℕ) : ℤ)) *
        (((auxDef_8973 s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, auxDef_12507 n s j * (((auxDef_8973 s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((auxDef_8973 s).1 j : ℕ) : ℤ)) *
        (((auxDef_8973 s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := aux_lem_8074 hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [complexExpSumDef_4, hq, complexExpDef_8, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma aux_mem_lem_2454 (hM : 0 < M) {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) : complexExpSumDef_4 n ∈ subfieldComplexDef M := by
  rw [sum_eq_lem_680 hM]
  exact Subfield.zpow_mem (subfieldComplexDef M)
    (Subfield.subset_closure (Set.mem_singleton (complexExpDef_8 M 1))) _

private lemma aux_lem_15942 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) : (matrixSumDef_12 n).IsSymm := by
  ext j k
  simp [matrixSumDef_12, Matrix.sum_apply, mul_comm]

private lemma aux_eq_lem_4992 (hM : 0 < M)
    {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ} (n : auxDef_9213 m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * matrixSumDef_12 n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixSumDef_12 n j k =
      ((∑ s, ((M : ℤ) * n s j + (((auxDef_8973 s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((auxDef_8973 s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [matrixSumDef_12, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := aux_lem_8074 hM n s j
    have hk := aux_lem_8074 hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma aux_eq_lem_7241 (hM : 0 < M)
    {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ} (n : auxDef_9213 m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * sumDef_227 n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * sumDef_227 n j =
      ((∑ s : auxDef_9213 m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((auxDef_8973 s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [sumDef_227, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := aux_lem_8074 hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem aux_lem_32033 : matrixDef_299 g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : auxDef_9213 m → Fin g → ℤ | matrixSumDef_12 n = A ∧ sumDef_227 n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : auxDef_9213 m → Fin g → ℤ //
      matrixSumDef_12 n = A ∧ sumDef_227 n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : auxDef_9213 m → Fin g → ℤ //
      matrixSumDef_12 n = A ∧ sumDef_227 n = v}
  refine ⟨?_, fun aux_sym_8036 => ?_⟩
  · rw [matrixComplexSumDef_21, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => aux_mem_lem_2454 hM n.1
  · obtain ⟨n, hA, aux_sym_6589⟩ : ∃ n : auxDef_9213 m → Fin g → ℤ,
        matrixSumDef_12 n = A ∧ sumDef_227 n = v := by
      by_contra h
      apply aux_sym_8036
      have : IsEmpty {n : auxDef_9213 m → Fin g → ℤ //
          matrixSumDef_12 n = A ∧ sumDef_227 n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [matrixComplexSumDef_21, tsum_empty]
    subst hA aux_sym_6589
    exact ⟨aux_lem_15942 n, aux_eq_lem_4992 hM n,
      aux_eq_lem_7241 hM n⟩

end aux_sym_5167.aux_sym_6953
