module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Matrix.MatrixIdealLe
public import Proofs.Matrix.MatrixIdealRingHomEq
public import Proofs.Matrix.MatrixSubmoduleIdealEq2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem aux_lem_531 {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.aux_lem_585 (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.aux_lem_585 (pow_ne_zero k ha) ha, ih]
    ring

theorem aux_lem_20887 (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ aux_sym_10033.aux_sym_8762 (a, 1) e k i - (aux_sym_10033.aux_sym_8762 (a, 1) n * aux_sym_10033.trunc O n e) k i := by
  simp only [aux_sym_10033.aux_sym_8762, aux_sym_10033.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem aux_le_lem_1584 {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (aux_sym_5952 : Γ.map (aux_sym_10033.trunc 𝔽 n e) ≤ H) :
    B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (a, 1) e) (B.aux_sym_2528 Γ) ≤
      B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (a, 1) n) (B.aux_sym_2528 H) ⊔ B.T.aux_sym_9569 ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.fld_288 Γ
  have h1 := B.le_of_matrix_lem_137 (pow_ne_zero n ha) (aux_lem_20887 a e n) hY.1.1 hY.1.2.1
  rw [aux_lem_531 B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.eq_of_matrix_lem_531]
  apply (B.of_matrix_lem_375 _).monotone_l
  have aux_sym_6778 : toF (𝔽 := 𝔽) (aux_sym_10033.trunc O n e) = aux_sym_10033.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, aux_sym_10033.trunc]
    split_ifs <;> simp
  calc B.aux_decl_385 (aux_sym_10033.trunc O n e) (B.aux_sym_2528 Γ) ≤ B.aux_sym_2528 (Γ.map (toF (𝔽 := 𝔽) (aux_sym_10033.trunc O n e))) := B.aux_sym_6195 _ Γ
    _ = B.aux_sym_2528 (Γ.map (aux_sym_10033.trunc 𝔽 n e)) := by rw [aux_sym_6778]
    _ ≤ B.aux_sym_2528 H := B.aux_sym_2528.monotone aux_sym_5952

end aux_sym_9833.Field.AuxNs281
