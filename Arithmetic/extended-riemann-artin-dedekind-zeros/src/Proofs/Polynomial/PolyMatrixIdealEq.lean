module

public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Polynomial.PolyMatrixSubmoduleEq6
public import Proofs.Matrix.MatrixSubmoduleIdealEq2
public import Proofs.Matrix.MatrixIdealEnnrealEq
public import Proofs.Matrix.MatrixIdealLe
public import Proofs.Matrix.MatrixIdealRingHomEq
public import Proofs.Matrix.MatrixIdealEnnrealEq2

@[expose] public section

noncomputable section
open Polynomial
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem aux_eq_lem_14290 {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.aux_lem_585 (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.aux_lem_585 (pow_ne_zero k ha) ha, aux_eq_lem_14290 ha k]
    ring

theorem matrix_eq_lem_214 (S : B.T.Sub ι) : B.aux_decl_385 (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [AuxStruct26.Sub.matrix_eq_lem_244, map_bot]

open Classical in
def matrixDef_284 {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem aux_eq_lem_2737 {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (matrixDef_284 (R := O) j) = matrixDef_284 j := by
  ext k i
  simp only [toF, Matrix.map_apply, matrixDef_284]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem poly_eq_lem_86 (n : ℕ) : toF (𝔽 := 𝔽) (aux_sym_10033.polyMatrixCoeffDef_3 (X : O[X]) n n) = aux_sym_10033.polyMatrixCoeffDef_3 (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, aux_sym_10033.polyMatrixCoeffDef_3, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem sum_lem_145 (a : O) (n : ℕ) : aux_sym_10033.aux_sym_8762 (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (matrixDef_284 j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [matrixDef_284, aux_sym_10033.aux_sym_8762]
  · intro b _ hb
    simp [matrixDef_284, Ne.symm hb]
  · simp

theorem aux_le_lem_3713 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.aux_sym_9569 ((i * B.val a : ℕ) : ℝ) (B.aux_sym_2528 (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.aux_decl_385 (matrixDef_284 j) Y ≤ B.aux_sym_2528 (U j)) : B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (a, 1) n) Y ≤ N := by
  classical
  rw [sum_lem_145]
  refine Finset.sum_induction _ (fun t => B.aux_decl_385 t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.le_of_matrix_lem_13 t t' Y).trans (sup_le h h')
  · rw [matrix_eq_lem_214]
    exact bot_le
  · intro j _
    have hmul : B.aux_decl_385 (a ^ (j : ℕ) • (matrixDef_284 j : Matrix Unit (Fin n) O)) Y =
        B.aux_decl_385 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.aux_decl_385 (matrixDef_284 j) Y) := by
      rw [B.eq_of_matrix_lem_531, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.aux_decl_385 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.aux_sym_2528 (U j)) :=
          (B.of_matrix_lem_375 _).monotone_l (hY j)
      _ = B.T.aux_sym_9569 (B.val (a ^ (j : ℕ)) : ℝ) (B.aux_sym_2528 (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.fld_288 _).1.1
      _ ≤ N := by
          rw [B.aux_eq_lem_14290 ha]
          exact hN j

omit [IsDomain O] in
theorem poly_matrix_lem_2 (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (aux_sym_10033.aux_sym_8762 (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - aux_sym_10033.polyMatrixCoeffDef_3 (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (aux_sym_10033.aux_sym_8762 (a, 1) n * aux_sym_10033.polyMatrixCoeffDef_3 (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, aux_sym_10033.aux_sym_8762, aux_sym_10033.polyMatrixCoeffDef_3, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [aux_sym_10033.aux_sym_8762, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem aux_le_lem_4726 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.aux_sym_9569 ((i * B.val a : ℕ) : ℝ) (B.aux_sym_2528 (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_step_45126 : H.map (aux_sym_10033.polyMatrixCoeffDef_3 (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.aux_sym_9569 (B.val a : ℝ) (B.aux_sym_2528 (H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U (j + (i + 1)))) ≤
      B.aux_sym_2528 (H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U (j + i)) ⊔ B.aux_sym_1175 (aux_sym_10033.aux_sym_8762 (a, 1) n) N := by
  classical
  have hS := (B.fld_288 (H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U (j + (i + 1)))).1
  have aux_sym_9897 : B.aux_decl_385 (a • (1 : Matrix (Fin n) (Fin n) O)) (B.aux_sym_2528 (H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U (j + (i + 1))))
      = B.T.aux_sym_9569 (B.val a : ℝ) (B.aux_sym_2528 (H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← aux_sym_9897]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = aux_sym_10033.polyMatrixCoeffDef_3 (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - aux_sym_10033.polyMatrixCoeffDef_3 (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.le_of_matrix_lem_13 _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.aux_sym_6195 _ _) (B.aux_sym_2528.monotone ?_)
    rw [poly_eq_lem_86]
    refine le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans h_step_45126) ?_
    exact (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (AuxNs4651.aux_le_lem_226 U n i)
  · refine (B.of_matrix_lem_375 (aux_sym_10033.aux_sym_8762 (a, 1) n)).le_u ?_
    rw [B.eq_of_matrix_lem_531]
    refine (B.le_of_matrix_lem_137 (pow_ne_zero n ha) (poly_matrix_lem_2 a n) hS.1 hS.2.1).trans ?_
    rw [matrix_eq_lem_214, bot_sup_eq, B.aux_eq_lem_14290 ha, ← B.aux_eq_lem_9487, ← top]
    exact hN n

theorem ennreal_le_lem_2 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.aux_sym_9569 ((i * B.val a : ℕ) : ℝ) (B.aux_sym_2528 (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_step_45126 : H.map (aux_sym_10033.polyMatrixCoeffDef_3 (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (a, 1) n) (B.aux_sym_2528 H)) N +
      ENNReal.ofReal (B.val a * aux_sym_3844.aux_sym_6360 (H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * aux_sym_3844.aux_sym_6360 H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.AuxNs94 (B.aux_sym_2528 (F i)) := fun i => (B.fld_288 _).1
  have mono' : ∀ i, B.aux_sym_2528 (F i) ≤ B.aux_sym_2528 (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.aux_sym_2528.monotone (inf_le_inf_left _ (aux_sym_10033.aux_le_lem_1151 fun j => mono (by omega)))
  have h₀ : B.aux_sym_2528 (F 0) ≤ B.aux_sym_1175 (aux_sym_10033.aux_sym_8762 (a, 1) n) N := by
    refine (B.of_matrix_lem_375 _).le_u (B.aux_le_lem_3713 ha hN fun j => (B.of_matrix_lem_375 _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).aux_sym_254 (toF (matrixDef_284 (R := O) j)) := by
      rw [aux_eq_lem_2737, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [aux_sym_10033.aux_sym_3244, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').aux_sym_254 (matrixDef_284 (R := 𝔽) j')) j
    exact (B.aux_sym_2528.monotone hle).trans ((B.aux_sym_4424 _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.aux_sym_9569 (B.val a : ℝ) (B.aux_sym_2528 (F (i + 1))) ≤ B.aux_sym_2528 (F i) ⊔ B.aux_sym_1175 (aux_sym_10033.aux_sym_8762 (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.aux_le_lem_4726 ha top hN h_step_45126 i
  have hc := AuxNs4651.ennreal_le_lem_18 pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, aux_sym_10033.aux_eq_lem_13467, inf_top_eq]
  have hF0 : F 0 = H ⊓ aux_sym_10033.aux_sym_3244 fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.fld_288 _).2, (B.fld_288 _).2] at hc
  have e : B.T.rel (B.aux_decl_385 (aux_sym_10033.aux_sym_8762 (a, 1) n) (B.aux_sym_2528 H)) N =
      B.T.rel (B.aux_sym_2528 H) (B.aux_sym_1175 (aux_sym_10033.aux_sym_8762 (a, 1) n) N) := by
    rw [← B.eq_of_matrix_lem_715]
    exact (AuxStruct318.aux_eq_lem_15046 _ _ _).symm
  rw [e]
  exact hc

end aux_sym_9833.Field.AuxNs281
