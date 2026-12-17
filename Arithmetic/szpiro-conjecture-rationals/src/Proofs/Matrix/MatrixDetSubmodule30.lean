module
public import Proofs.Weierstrass.WeierstrassMatrixDet

@[expose] public section

namespace AuxNs3019

open Matrix Finset

private noncomputable def auxDef_1672 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def auxDef_1033 {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def matrixDef_167 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ auxDef_1672 B (auxDef_1033 v)

private lemma sum_eq_of_matrix_lem_34 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = auxDef_1672 B (auxDef_1033 v) := by
  simp only [auxDef_1672, dotProduct, mulVec, auxDef_1033, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma of_matrix_lem_207 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    auxDef_1672 (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (auxDef_1033 w) =
      auxDef_1672 B (auxDef_1033 (Uᵀ *ᵥ w)) := by
  have hw : auxDef_1033 (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ auxDef_1033 w := by
    funext i
    rw [show auxDef_1033 w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [auxDef_1033, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, auxDef_1672, auxDef_1672, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma eq_of_matrix_lem_678 {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma matrix_ne_zero_lem_11 {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma matrix_eq_lem_132 {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma matrix_det_eq_lem_102 {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def matrixDef_308 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma matrix_lem_96 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    auxDef_1672 (matrixDef_308 U B) (auxDef_1033 w) =
      auxDef_1672 B (auxDef_1033 ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  of_matrix_lem_207 B U w

private lemma det_eq_of_matrix_lem_32 {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : matrixDef_167 B μ) :
    (matrixDef_308 U B).IsSymm ∧ (matrixDef_308 U B).det = B.det ∧ matrixDef_167 (matrixDef_308 U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [matrixDef_308, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [matrixDef_308, det_mul, det_transpose, hd]
    linear_combination B.det * matrix_det_eq_lem_102 U
  · intro w hw
    rw [matrix_lem_96]
    exact hμ _ (matrix_ne_zero_lem_11 U hw)

private def matrixDef_273 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def matrixDef_162 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma aux_eq_lem_5259 {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    auxDef_1033 (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (auxDef_1033 y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma of_matrix_lem_204 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    auxDef_1672 B (Fin.cons x y) =
      B 0 0 * (x + matrixDef_273 B ⬝ᵥ y / B 0 0) ^ 2 + auxDef_1672 (matrixDef_162 B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : auxDef_1672 (matrixDef_162 B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (matrixDef_273 B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (matrixDef_273 B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [matrixDef_273]; ring
    rw [hsq, ← Finset.sum_sub_distrib, auxDef_1672, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, matrixDef_162, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : auxDef_1672 B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (matrixDef_273 B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [auxDef_1672, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, matrixDef_273]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma det_eq_of_matrix_lem_33 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (matrixDef_162 B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = matrixDef_162 B := by
    ext i j
    simp only [A, c, matrixDef_162, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma of_matrix_lem_357 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (matrixDef_162 B).IsSymm := by
  ext i j
  simp only [matrixDef_162, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma aux_le_lem_5073 (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma of_matrix_lem_227 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : matrixDef_167 B μ) :
    matrixDef_167 (matrixDef_162 B) (μ - B 0 0 / 4) := by
  intro y hy
  have aux_sym_6589 : (Fin.cons (round (-(matrixDef_273 B ⬝ᵥ auxDef_1033 y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ aux_sym_6589
  rw [aux_eq_lem_5259, of_matrix_lem_204 hB h0.ne'] at h1
  have h2 := aux_le_lem_5073 (matrixDef_273 B ⬝ᵥ auxDef_1033 y / B 0 0)
  nlinarith

private lemma eq_of_matrix_lem_557 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    auxDef_1672 B (auxDef_1033 (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [auxDef_1672, dotProduct, mulVec, Fin.sum_univ_succ, auxDef_1033]

private lemma matrix_eq_lem_107 {n : ℕ} (v : Fin (n + 1) → ℤ) (aux_sym_6589 : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have h_step_54789 : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, h_step_54789⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm aux_sym_6589
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have h_step_23726 : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨h_step_23726.unit, bN.repr ⟨v, h_step_54789⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma eq_of_matrix_lem_651 {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma aux_ne_zero_lem_1123 {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma aux_eq_lem_857 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    auxDef_1672 B (auxDef_1033 (g • w)) = (g : ℝ) ^ 2 * auxDef_1672 B (auxDef_1033 w) := by
  have : auxDef_1033 (g • w) = (g : ℝ) • auxDef_1033 w := by
    funext i
    simp [auxDef_1033]
  rw [this, auxDef_1672, mulVec_smul, smul_dotProduct, dotProduct_smul, auxDef_1672]
  simp only [smul_eq_mul]
  ring

private lemma det_le_of_matrix_lem_15 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : matrixDef_167 B μ) (v : Fin (n + 1) → ℤ) (aux_sym_6589 : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (matrixDef_308 U B).IsSymm ∧ (matrixDef_308 U B).det = B.det ∧
      matrixDef_167 (matrixDef_308 U B) μ ∧ matrixDef_308 U B 0 0 ≤ auxDef_1672 B (auxDef_1033 v) := by
  obtain ⟨U, g, hg⟩ := matrix_eq_lem_107 v aux_sym_6589
  obtain ⟨h1, h2, h3⟩ := det_eq_of_matrix_lem_32 U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have h_step_23455 : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply aux_sym_6589
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply aux_sym_6589
    rw [hg, zero_smul]
  have h_step_35130 : matrixDef_308 U B 0 0 =
      auxDef_1672 B (auxDef_1033 ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← eq_of_matrix_lem_557 (matrixDef_308 U B), matrix_lem_96, eq_of_matrix_lem_651]
  have hpos := hμ _ h_step_23455
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [h_step_35130, hg, aux_eq_lem_857]
  nlinarith

private lemma matrix_le_lem_7 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → matrixDef_167 B μ → ∀ c : ℝ, {v : Fin k → ℤ | auxDef_1672 B (auxDef_1033 v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ auxDef_1672 B (auxDef_1033 v) = q}
    have h_step_50788 : S.Nonempty := ⟨_, Fin.cons 1 0, aux_ne_zero_lem_1123, rfl⟩
    have h_step_8400 : BddBelow S := ⟨μ, by rintro q ⟨v, aux_sym_6589, rfl⟩; exact hμ v aux_sym_6589⟩
    have hinf : μ ≤ sInf S := le_csInf h_step_50788 (by rintro q ⟨v, aux_sym_6589, rfl⟩; exact hμ v aux_sym_6589)
    have aux_sym_2099 : matrixDef_167 B (sInf S) := fun v aux_sym_6589 => csInf_le h_step_8400 ⟨v, aux_sym_6589, rfl⟩
    obtain ⟨q, ⟨v, aux_sym_6589, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt h_step_50788 (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := det_le_of_matrix_lem_15 hB (by linarith) aux_sym_2099 v aux_sym_6589
    have hm1 : sInf S ≤ matrixDef_308 U B 0 0 := by
      have := h3 _ aux_ne_zero_lem_1123
      rwa [eq_of_matrix_lem_557] at this
    have hm0 : 0 < matrixDef_308 U B 0 0 := by linarith
    have hS := of_matrix_lem_227 h1 hm0 h3
    have hY := matrix_le_lem_7 n _ _ (of_matrix_lem_357 h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | auxDef_1672 (matrixDef_308 U B) (auxDef_1033 w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|matrixDef_273 (matrixDef_308 U B) ⬝ᵥ auxDef_1033 y / matrixDef_308 U B 0 0| + |c| / matrixDef_308 U B 0 0 + 1⌉)
        ⌈|matrixDef_273 (matrixDef_308 U B) ⬝ᵥ auxDef_1033 y / matrixDef_308 U B 0 0| + |c| / matrixDef_308 U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, aux_eq_lem_5259, of_matrix_lem_204 h1 hm0.ne'] at hw
      generalize ht : matrixDef_273 (matrixDef_308 U B) ⬝ᵥ auxDef_1033 (Fin.tail w) / matrixDef_308 U B 0 0 = t at hw
      have aux_sym_2439 : 0 ≤ auxDef_1672 (matrixDef_162 (matrixDef_308 U B)) (auxDef_1033 (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : auxDef_1033 (Fin.tail w) = 0 := by funext i; simp [auxDef_1033, h0]
          simp [this, auxDef_1672]
        · linarith [hS _ h0]
      have hsq : 0 ≤ matrixDef_308 U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / matrixDef_308 U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / matrixDef_308 U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / matrixDef_308 U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / matrixDef_308 U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have h_step_28230 : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / matrixDef_308 U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast h_step_28230)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v aux_sym_6589
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      matrix_eq_lem_132 U v⟩
    simp only [Set.mem_ofPred_eq, matrix_lem_96, matrix_eq_lem_132]
    exact aux_sym_6589

private lemma aux_lem_9785 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : matrixDef_167 B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ matrixDef_167 B (auxDef_1672 B (auxDef_1033 v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ auxDef_1672 B (auxDef_1033 v) ≤ auxDef_1672 B (auxDef_1033 e)}
  have hs : s.Finite := (matrix_le_lem_7 _ B μ hB hμ0 hμ (auxDef_1672 B (auxDef_1033 e))).subset
    fun v aux_sym_6589 => aux_sym_6589.2
  obtain ⟨v, aux_sym_6589, aux_sym_2099⟩ := Set.exists_min_image s (fun v => auxDef_1672 B (auxDef_1033 v)) hs
    ⟨e, aux_ne_zero_lem_1123, le_rfl⟩
  refine ⟨v, aux_sym_6589.1, fun w hw => ?_⟩
  by_cases h : auxDef_1672 B (auxDef_1033 w) ≤ auxDef_1672 B (auxDef_1033 e)
  · exact aux_sym_2099 w ⟨hw, h⟩
  · linarith [aux_sym_6589.2]

private lemma aux_eq_lem_5239 (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma matrix_det_le_lem_22 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → matrixDef_167 B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, auxDef_1672 B (auxDef_1033 ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, aux_sym_6589, h_step_32578⟩ := aux_lem_9785 hB hμ0 hμ
    have h_step_33717 : 0 < auxDef_1672 B (auxDef_1033 v) := lt_of_lt_of_le hμ0 (hμ v aux_sym_6589)
    obtain ⟨U, h1, h2, h3, h4⟩ := det_le_of_matrix_lem_15 hB h_step_33717 h_step_32578 v aux_sym_6589
    have hm : matrixDef_167 (matrixDef_308 U B) (matrixDef_308 U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < matrixDef_308 U B 0 0 := by
      have := h3 _ aux_ne_zero_lem_1123
      rw [eq_of_matrix_lem_557] at this
      linarith
    have hS := of_matrix_lem_227 h1 hm0 hm
    obtain ⟨V, hV⟩ := matrix_det_le_lem_22 n (matrixDef_162 (matrixDef_308 U B)) _ (of_matrix_lem_357 h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(matrixDef_273 (matrixDef_308 U B) ⬝ᵥ auxDef_1033 ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        matrixDef_308 U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have h_step_22935 : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at h_step_22935
      exact not_isUnit_zero h_step_22935
    have h_step_26508 : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, h_step_26508]
      exact h_step_22935
    refine ⟨hW.unit * U, ?_⟩
    have aux_sym_10077 : ∀ l, auxDef_1672 B (auxDef_1033 (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = auxDef_1672 (matrixDef_308 U B) (auxDef_1033 (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, eq_of_matrix_lem_678, matrix_lem_96]
    simp only [aux_sym_10077]
    rw [Fin.prod_univ_succ]
    have h_step_30850 : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [h_step_30850, hWs, eq_of_matrix_lem_557]
    have hfac : ∀ l ∈ Finset.univ, auxDef_1672 (matrixDef_308 U B)
        (auxDef_1033 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * auxDef_1672 (matrixDef_162 (matrixDef_308 U B))
          (auxDef_1033 ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [aux_eq_lem_5259, of_matrix_lem_204 h1 hm0.ne']
      have hr := aux_le_lem_5073
        (matrixDef_273 (matrixDef_308 U B) ⬝ᵥ auxDef_1033 ((V : Matrix (Fin n) (Fin n) ℤ) l) / matrixDef_308 U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ auxDef_1672 (matrixDef_308 U B)
        (auxDef_1033 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have aux_sym_8200 := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at aux_sym_8200
    rw [aux_eq_lem_5239, pow_add, ← h2, det_eq_of_matrix_lem_33 h1 hm0.ne']
    calc matrixDef_308 U B 0 0 * ∏ l, auxDef_1672 (matrixDef_308 U B)
          (auxDef_1033 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ matrixDef_308 U B 0 0 * ((4 / 3) ^ n * ∏ l, auxDef_1672 (matrixDef_162 (matrixDef_308 U B))
          (auxDef_1033 ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left aux_sym_8200 hm0.le
      _ ≤ matrixDef_308 U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (matrixDef_162 (matrixDef_308 U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (matrixDef_308 U B 0 0 * (matrixDef_162 (matrixDef_308 U B)).det) := by ring

theorem aux_lem_26696 : matrixDetSumDef := by
  intro k B μ hB hμ0 hμ
  have aux_sym_2099 : matrixDef_167 B μ := fun v aux_sym_6589 => by
    rw [← sum_eq_of_matrix_lem_34]
    exact hμ v aux_sym_6589
  obtain ⟨U, hU⟩ := matrix_det_le_lem_22 k B μ hB hμ0 aux_sym_2099
  refine ⟨U, ?_⟩
  simpa only [sum_eq_of_matrix_lem_34] using hU

end AuxNs3019
