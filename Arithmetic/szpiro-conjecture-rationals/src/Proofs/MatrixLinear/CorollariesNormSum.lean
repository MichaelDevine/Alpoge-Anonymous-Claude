module
public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

@[expose] public section

namespace Corollaries

open Matrix Finset

private noncomputable def normSumDef {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def matrixDef_78 {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def IsMatrixSumMatrixNeZeroPred {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ normSumDef B (matrixDef_78 v)

private lemma sum_eq_of_matrix_lem_124 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = normSumDef B (matrixDef_78 v) := by
  simp only [normSumDef, dotProduct, mulVec, matrixDef_78, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matrix_linear_eq_of_matrix_lem_738 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    normSumDef (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (matrixDef_78 w) =
      normSumDef B (matrixDef_78 (Uᵀ *ᵥ w)) := by
  have hw : matrixDef_78 (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ matrixDef_78 w := by
    funext i
    rw [show matrixDef_78 w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [matrixDef_78, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, normSumDef, normSumDef, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma sum_eq_of_matrix_lem_214 {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma matrix_ne_zero_lem_62 {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma matrix_eq_lem_1166 {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma matrix_det_eq_lem_314 {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def matrixMatrixDef_254 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma matrix_eq_lem_2038 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    normSumDef (matrixMatrixDef_254 U B) (matrixDef_78 w) =
      normSumDef B (matrixDef_78 ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  matrix_linear_eq_of_matrix_lem_738 B U w

private lemma det_eq_of_matrix_lem_192 {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : IsMatrixSumMatrixNeZeroPred B μ) :
    (matrixMatrixDef_254 U B).IsSymm ∧ (matrixMatrixDef_254 U B).det = B.det ∧ IsMatrixSumMatrixNeZeroPred (matrixMatrixDef_254 U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [matrixMatrixDef_254, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [matrixMatrixDef_254, det_mul, det_transpose, hd]
    linear_combination B.det * matrix_det_eq_lem_314 U
  · intro w hw
    rw [matrix_eq_lem_2038]
    exact hμ _ (matrix_ne_zero_lem_62 U hw)

private def matrixMatrixDef_224 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def matrixMatrixDef_144 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma matrix_linear_eq_lem_4416 {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    matrixDef_78 (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (matrixDef_78 y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma matrix_linear_eq_of_matrix_lem_728 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    normSumDef B (Fin.cons x y) =
      B 0 0 * (x + matrixMatrixDef_224 B ⬝ᵥ y / B 0 0) ^ 2 + normSumDef (matrixMatrixDef_144 B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : normSumDef (matrixMatrixDef_144 B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (matrixMatrixDef_224 B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (matrixMatrixDef_224 B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [matrixMatrixDef_224]; ring
    rw [hsq, ← Finset.sum_sub_distrib, normSumDef, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, matrixMatrixDef_144, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : normSumDef B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (matrixMatrixDef_224 B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [normSumDef, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, matrixMatrixDef_224]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma det_eq_of_matrix_lem_194 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (matrixMatrixDef_144 B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = matrixMatrixDef_144 B := by
    ext i j
    simp only [A, c, matrixMatrixDef_144, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma matrix_linear_prop_of_matrix_lem_264 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (matrixMatrixDef_144 B).IsSymm := by
  ext i j
  simp only [matrixMatrixDef_144, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma matrix_linear_le_lem_1180 (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma matrix_linear_prop_of_matrix_lem_168 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : IsMatrixSumMatrixNeZeroPred B μ) :
    IsMatrixSumMatrixNeZeroPred (matrixMatrixDef_144 B) (μ - B 0 0 / 4) := by
  intro y hy
  have core_arithmetic_eq_lem_15176 : (Fin.cons (round (-(matrixMatrixDef_224 B ⬝ᵥ matrixDef_78 y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ core_arithmetic_eq_lem_15176
  rw [matrix_linear_eq_lem_4416, matrix_linear_eq_of_matrix_lem_728 hB h0.ne'] at h1
  have h2 := matrix_linear_le_lem_1180 (matrixMatrixDef_224 B ⬝ᵥ matrixDef_78 y / B 0 0)
  nlinarith

private lemma matrix_linear_eq_of_matrix_lem_848 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    normSumDef B (matrixDef_78 (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [normSumDef, dotProduct, mulVec, Fin.sum_univ_succ, matrixDef_78]

private lemma matrix_exists_lem_110 {n : ℕ} (v : Fin (n + 1) → ℤ) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have h_card_hyp_180 : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, h_card_hyp_180⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm core_arithmetic_eq_lem_15176
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have h_tendsto_hyp_58 : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨h_tendsto_hyp_58.unit, bN.repr ⟨v, h_card_hyp_180⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma matrix_linear_eq_of_matrix_lem_986 {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma matrix_ne_zero_lem_68 {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma matrix_linear_eq_of_matrix_lem_84 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    normSumDef B (matrixDef_78 (g • w)) = (g : ℝ) ^ 2 * normSumDef B (matrixDef_78 w) := by
  have : matrixDef_78 (g • w) = (g : ℝ) • matrixDef_78 w := by
    funext i
    simp [matrixDef_78]
  rw [this, normSumDef, mulVec_smul, smul_dotProduct, dotProduct_smul, normSumDef]
  simp only [smul_eq_mul]
  ring

private lemma det_le_of_matrix_lem_32 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : IsMatrixSumMatrixNeZeroPred B μ) (v : Fin (n + 1) → ℤ) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (matrixMatrixDef_254 U B).IsSymm ∧ (matrixMatrixDef_254 U B).det = B.det ∧
      IsMatrixSumMatrixNeZeroPred (matrixMatrixDef_254 U B) μ ∧ matrixMatrixDef_254 U B 0 0 ≤ normSumDef B (matrixDef_78 v) := by
  obtain ⟨U, g, hg⟩ := matrix_exists_lem_110 v core_arithmetic_eq_lem_15176
  obtain ⟨h1, h2, h3⟩ := det_eq_of_matrix_lem_192 U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have h_le_hyp_6554 : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply core_arithmetic_eq_lem_15176
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply core_arithmetic_eq_lem_15176
    rw [hg, zero_smul]
  have h_eq_hyp_6100 : matrixMatrixDef_254 U B 0 0 =
      normSumDef B (matrixDef_78 ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← matrix_linear_eq_of_matrix_lem_848 (matrixMatrixDef_254 U B), matrix_eq_lem_2038, matrix_linear_eq_of_matrix_lem_986]
  have hpos := hμ _ h_le_hyp_6554
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [h_eq_hyp_6100, hg, matrix_linear_eq_of_matrix_lem_84]
  nlinarith

private lemma abs_le_of_matrix_lem_6 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → IsMatrixSumMatrixNeZeroPred B μ → ∀ c : ℝ, {v : Fin k → ℤ | normSumDef B (matrixDef_78 v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ normSumDef B (matrixDef_78 v) = q}
    have h_nonempty_hyp_44 : S.Nonempty := ⟨_, Fin.cons 1 0, matrix_ne_zero_lem_68, rfl⟩
    have h_step_hyp_9554 : BddBelow S := ⟨μ, by rintro q ⟨v, core_arithmetic_eq_lem_15176, rfl⟩; exact hμ v core_arithmetic_eq_lem_15176⟩
    have hinf : μ ≤ sInf S := le_csInf h_nonempty_hyp_44 (by rintro q ⟨v, core_arithmetic_eq_lem_15176, rfl⟩; exact hμ v core_arithmetic_eq_lem_15176)
    have artin_galois_exists_of_submodule_matrix_lem : IsMatrixSumMatrixNeZeroPred B (sInf S) := fun v core_arithmetic_eq_lem_15176 => csInf_le h_step_hyp_9554 ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨q, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt h_nonempty_hyp_44 (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := det_le_of_matrix_lem_32 hB (by linarith) artin_galois_exists_of_submodule_matrix_lem v core_arithmetic_eq_lem_15176
    have hm1 : sInf S ≤ matrixMatrixDef_254 U B 0 0 := by
      have := h3 _ matrix_ne_zero_lem_68
      rwa [matrix_linear_eq_of_matrix_lem_848] at this
    have hm0 : 0 < matrixMatrixDef_254 U B 0 0 := by linarith
    have hS := matrix_linear_prop_of_matrix_lem_168 h1 hm0 h3
    have hY := abs_le_of_matrix_lem_6 n _ _ (matrix_linear_prop_of_matrix_lem_264 h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | normSumDef (matrixMatrixDef_254 U B) (matrixDef_78 w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|matrixMatrixDef_224 (matrixMatrixDef_254 U B) ⬝ᵥ matrixDef_78 y / matrixMatrixDef_254 U B 0 0| + |c| / matrixMatrixDef_254 U B 0 0 + 1⌉)
        ⌈|matrixMatrixDef_224 (matrixMatrixDef_254 U B) ⬝ᵥ matrixDef_78 y / matrixMatrixDef_254 U B 0 0| + |c| / matrixMatrixDef_254 U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, matrix_linear_eq_lem_4416, matrix_linear_eq_of_matrix_lem_728 h1 hm0.ne'] at hw
      generalize ht : matrixMatrixDef_224 (matrixMatrixDef_254 U B) ⬝ᵥ matrixDef_78 (Fin.tail w) / matrixMatrixDef_254 U B 0 0 = t at hw
      have polynomial_rings_eq_lem_1442 : 0 ≤ normSumDef (matrixMatrixDef_144 (matrixMatrixDef_254 U B)) (matrixDef_78 (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : matrixDef_78 (Fin.tail w) = 0 := by funext i; simp [matrixDef_78, h0]
          simp [this, normSumDef]
        · linarith [hS _ h0]
      have hsq : 0 ≤ matrixMatrixDef_254 U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / matrixMatrixDef_254 U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / matrixMatrixDef_254 U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / matrixMatrixDef_254 U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / matrixMatrixDef_254 U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have h_le_hyp_7894 : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / matrixMatrixDef_254 U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast h_le_hyp_7894)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v core_arithmetic_eq_lem_15176
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      matrix_eq_lem_1166 U v⟩
    simp only [Set.mem_ofPred_eq, matrix_eq_lem_2038, matrix_eq_lem_1166]
    exact core_arithmetic_eq_lem_15176

private lemma convex_measure_exists_lem_158 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : IsMatrixSumMatrixNeZeroPred B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ IsMatrixSumMatrixNeZeroPred B (normSumDef B (matrixDef_78 v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ normSumDef B (matrixDef_78 v) ≤ normSumDef B (matrixDef_78 e)}
  have hs : s.Finite := (abs_le_of_matrix_lem_6 _ B μ hB hμ0 hμ (normSumDef B (matrixDef_78 e))).subset
    fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  obtain ⟨v, core_arithmetic_eq_lem_15176, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image s (fun v => normSumDef B (matrixDef_78 v)) hs
    ⟨e, matrix_ne_zero_lem_68, le_rfl⟩
  refine ⟨v, core_arithmetic_eq_lem_15176.1, fun w hw => ?_⟩
  by_cases h : normSumDef B (matrixDef_78 w) ≤ normSumDef B (matrixDef_78 e)
  · exact artin_galois_exists_of_submodule_matrix_lem w ⟨hw, h⟩
  · linarith [core_arithmetic_eq_lem_15176.2]

private lemma matrix_abs_prod_exists_lem (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma matrix_det_abs_le_lem_8 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → IsMatrixSumMatrixNeZeroPred B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, normSumDef B (matrixDef_78 ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_36904⟩ := convex_measure_exists_lem_158 hB hμ0 hμ
    have h_lt_hyp_1372 : 0 < normSumDef B (matrixDef_78 v) := lt_of_lt_of_le hμ0 (hμ v core_arithmetic_eq_lem_15176)
    obtain ⟨U, h1, h2, h3, h4⟩ := det_le_of_matrix_lem_32 hB h_lt_hyp_1372 h_step_hyp_36904 v core_arithmetic_eq_lem_15176
    have hm : IsMatrixSumMatrixNeZeroPred (matrixMatrixDef_254 U B) (matrixMatrixDef_254 U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < matrixMatrixDef_254 U B 0 0 := by
      have := h3 _ matrix_ne_zero_lem_68
      rw [matrix_linear_eq_of_matrix_lem_848] at this
      linarith
    have hS := matrix_linear_prop_of_matrix_lem_168 h1 hm0 hm
    obtain ⟨V, hV⟩ := matrix_det_abs_le_lem_8 n (matrixMatrixDef_144 (matrixMatrixDef_254 U B)) _ (matrix_linear_prop_of_matrix_lem_264 h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(matrixMatrixDef_224 (matrixMatrixDef_254 U B) ⬝ᵥ matrixDef_78 ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        matrixMatrixDef_254 U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have h_le_hyp_6386 : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at h_le_hyp_6386
      exact not_isUnit_zero h_le_hyp_6386
    have h_det_hyp_52 : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, h_det_hyp_52]
      exact h_le_hyp_6386
    refine ⟨hW.unit * U, ?_⟩
    have artin_galois_le_lem_3434 : ∀ l, normSumDef B (matrixDef_78 (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = normSumDef (matrixMatrixDef_254 U B) (matrixDef_78 (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, sum_eq_of_matrix_lem_214, matrix_eq_lem_2038]
    simp only [artin_galois_le_lem_3434]
    rw [Fin.prod_univ_succ]
    have h_prod_ne_zero_hyp_6 : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [h_prod_ne_zero_hyp_6, hWs, matrix_linear_eq_of_matrix_lem_848]
    have hfac : ∀ l ∈ Finset.univ, normSumDef (matrixMatrixDef_254 U B)
        (matrixDef_78 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * normSumDef (matrixMatrixDef_144 (matrixMatrixDef_254 U B))
          (matrixDef_78 ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [matrix_linear_eq_lem_4416, matrix_linear_eq_of_matrix_lem_728 h1 hm0.ne']
      have hr := matrix_linear_le_lem_1180
        (matrixMatrixDef_224 (matrixMatrixDef_254 U B) ⬝ᵥ matrixDef_78 ((V : Matrix (Fin n) (Fin n) ℤ) l) / matrixMatrixDef_254 U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ normSumDef (matrixMatrixDef_254 U B)
        (matrixDef_78 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have mvpoly_poly_tot_deg_le_lem_206 := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at mvpoly_poly_tot_deg_le_lem_206
    rw [matrix_abs_prod_exists_lem, pow_add, ← h2, det_eq_of_matrix_lem_194 h1 hm0.ne']
    calc matrixMatrixDef_254 U B 0 0 * ∏ l, normSumDef (matrixMatrixDef_254 U B)
          (matrixDef_78 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ matrixMatrixDef_254 U B 0 0 * ((4 / 3) ^ n * ∏ l, normSumDef (matrixMatrixDef_144 (matrixMatrixDef_254 U B))
          (matrixDef_78 ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 hm0.le
      _ ≤ matrixMatrixDef_254 U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (matrixMatrixDef_144 (matrixMatrixDef_254 U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (matrixMatrixDef_254 U B 0 0 * (matrixMatrixDef_144 (matrixMatrixDef_254 U B)).det) := by ring

theorem matrix_linear_eq_lem_11290 : IsMatrixDetSumExistsPred2 := by
  intro k B μ hB hμ0 hμ
  have artin_galois_exists_of_submodule_matrix_lem : IsMatrixSumMatrixNeZeroPred B μ := fun v core_arithmetic_eq_lem_15176 => by
    rw [← sum_eq_of_matrix_lem_124]
    exact hμ v core_arithmetic_eq_lem_15176
  obtain ⟨U, hU⟩ := matrix_det_abs_le_lem_8 k B μ hB hμ0 artin_galois_exists_of_submodule_matrix_lem
  refine ⟨U, ?_⟩
  simpa only [sum_eq_of_matrix_lem_124] using hU

end Corollaries
