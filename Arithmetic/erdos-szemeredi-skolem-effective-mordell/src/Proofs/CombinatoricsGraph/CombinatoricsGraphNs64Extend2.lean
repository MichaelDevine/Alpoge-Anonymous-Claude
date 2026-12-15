module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace Arithmetic2.ArtinGaloisNs1256.CombinatoricsGraphNs64

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def extend_2 (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem matrix_linear_eq_lem_10724 (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : extend_2 S y c = y c := by
  simp [extend_2]

omit [Fintype C] in
theorem combinatorics_graph_eq_zero_lem_610 (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    extend_2 S y c = 0 := by
  simp [extend_2, hc]

def matrixMatrixDef_248 {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem combinatorics_graph_eq_of_matrix_lem_104 {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ extend_2 S y = matrixMatrixDef_248 M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, matrixMatrixDef_248, submatrix_apply, id]
  calc ∑ c, M r c * extend_2 S y c = ∑ c ∈ S, M r c * extend_2 S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [combinatorics_graph_eq_zero_lem_610 S y hc]).symm
    _ = ∑ c : S, M r c * extend_2 S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [matrix_linear_eq_lem_10724]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem combinatorics_graph_exists_of_matrix_lem (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have coeff_ne_zero_of_val_lem : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card coeff_ne_zero_of_val_lem
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem mvpoly_poly_sum_exists_lem_16 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = matrixMatrixDef_248 M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, h_lt_hyp_1186, coeff_ne_zero_of_val_lem⟩ := hj
  set a' := Function.update a j 0 with h_step_hyp_11394
  have ha' : ∀ c ∉ S, a' c = 0 := by
    intro c hc
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp only [a', Function.update_of_ne hcj]
      exact ha c (by simp [hcj, hc])
  have hsplit : a = a j • Pi.single j 1 + a' := by
    funext c
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp [a', hcj]
  refine ⟨a j, fun h0 => coeff_ne_zero_of_val_lem ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at h_lt_hyp_1186 ⊢
    exact hS a' ha' h_lt_hyp_1186
  · have schemes_curves_eq_lem_3492 : extend_2 S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [extend_2, hc]
      · simp [extend_2, hc, ha' c hc]
    rw [← combinatorics_graph_eq_of_matrix_lem_104, schemes_curves_eq_lem_3492, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, h_lt_hyp_1186]

omit [Fintype R] [Fintype C] in
theorem combinatorics_graph_eq_lem_5012 (S : Finset C) {j : C} (hj : j ∈ S) :
    extend_2 S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [extend_2, hc]
    · simp [extend_2, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [extend_2, hc, hcj]

omit [Fintype R] in
theorem combinatorics_graph_eq_of_matrix_lem_58 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = matrixMatrixDef_248 M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← combinatorics_graph_eq_of_matrix_lem_104, combinatorics_graph_eq_lem_5012 S hj]
  · exact mvpoly_poly_sum_exists_lem_16 hS (hmax j hj)

def matrixMatrixDef_4 (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (matrixMatrixDef_248 M S)ᵀ * matrixMatrixDef_248 M S

theorem det_ne_zero_of_lin_indep_lem_6 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (matrixMatrixDef_4 M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, h_log_hyp_246⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have h_step_hyp_38010 : matrixMatrixDef_248 M S *ᵥ y = 0 := by
    have h2 : (matrixMatrixDef_248 M S *ᵥ y) ⬝ᵥ (matrixMatrixDef_248 M S *ᵥ y) = 0 := by
      calc (matrixMatrixDef_248 M S *ᵥ y) ⬝ᵥ (matrixMatrixDef_248 M S *ᵥ y) = y ⬝ᵥ ((matrixMatrixDef_248 M S)ᵀ *ᵥ (matrixMatrixDef_248 M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (matrixMatrixDef_248 M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (matrixMatrixDef_4 M S *ᵥ y) := by rw [matrixMatrixDef_4, mulVec_mulVec]
        _ = 0 := by rw [h_log_hyp_246, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (extend_2 S y) (fun c hc => combinatorics_graph_eq_zero_lem_610 S y hc)
    (by rw [combinatorics_graph_eq_of_matrix_lem_104]; exact h_step_hyp_38010)
  funext c
  simpa [matrix_linear_eq_lem_10724] using congrFun h3 c

def MatrixLinearNs66 (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (matrixMatrixDef_4 M S).det • Pi.single j 1 -
    extend_2 S ((matrixMatrixDef_4 M S).adjugate *ᵥ ((matrixMatrixDef_248 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem combinatorics_graph_eq_zero_of_matrix_lem {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = matrixMatrixDef_248 M S *ᵥ w) : M *ᵥ MatrixLinearNs66 M S j = 0 := by
  have h : e • (M *ᵥ MatrixLinearNs66 M S j) = 0 := by
    calc e • (M *ᵥ MatrixLinearNs66 M S j)
        = (matrixMatrixDef_4 M S).det • (e • (M *ᵥ Pi.single j 1)) - matrixMatrixDef_248 M S *ᵥ ((matrixMatrixDef_4 M S).adjugate *ᵥ
            ((matrixMatrixDef_248 M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [MatrixLinearNs66, mulVec_sub, mulVec_smul, combinatorics_graph_eq_of_matrix_lem_104, smul_sub]
          rw [smul_comm]
      _ = (matrixMatrixDef_4 M S).det • (matrixMatrixDef_248 M S *ᵥ w) - matrixMatrixDef_248 M S *ᵥ (((matrixMatrixDef_4 M S).adjugate * matrixMatrixDef_4 M S) *ᵥ
          w) := by
          rw [hw, matrixMatrixDef_4, mulVec_mulVec w (matrixMatrixDef_248 M S)ᵀ (matrixMatrixDef_248 M S),
            mulVec_mulVec w ((matrixMatrixDef_248 M S)ᵀ * matrixMatrixDef_248 M S).adjugate ((matrixMatrixDef_248 M S)ᵀ * matrixMatrixDef_248 M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem sum_eq_of_matrix_det_lem_6 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((matrixMatrixDef_4 M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (MatrixLinearNs66 M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (matrixMatrixDef_4 M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (MatrixLinearNs66 M S j c : Λ) with h_step_hyp_12596
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have h_step_hyp_41694 : ∀ j, (MatrixLinearNs66 M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [MatrixLinearNs66, Pi.sub_apply, Pi.smul_apply, combinatorics_graph_eq_zero_lem_610 _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [h_step_hyp_12596, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h_step_hyp_41694, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have h_step_hyp_61512 : M.map f *ᵥ y = 0 := by
    have core_arithmetic_eq_lem_15176 : ∀ j, M.map f *ᵥ (fun c => (MatrixLinearNs66 M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (MatrixLinearNs66 M S j) r
      obtain ⟨e, he, w, hw⟩ := combinatorics_graph_eq_of_matrix_lem_58 hS hmax j
      rw [combinatorics_graph_eq_zero_of_matrix_lem he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [h_step_hyp_12596, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, core_arithmetic_eq_lem_15176]
  have hyS : y = extend_2 S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [extend_2, hc]
    · rw [hoff c hc, combinatorics_graph_eq_zero_lem_610 _ _ hc]
  have hP : matrixMatrixDef_248 (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← combinatorics_graph_eq_of_matrix_lem_104, ← hyS, h_step_hyp_61512]
  have hG : (matrixMatrixDef_4 M S).map f = (matrixMatrixDef_248 (M.map f) S)ᵀ * matrixMatrixDef_248 (M.map f) S := by
    rw [matrixMatrixDef_4, Matrix.map_mul, transpose_map]; rfl
  have diff_det_eq_of_matrix_lem_6 : ((matrixMatrixDef_4 M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((matrixMatrixDef_4 M S).map f).adjugate *ᵥ (((matrixMatrixDef_4 M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, diff_det_eq_of_matrix_lem_6, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [extend_2]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (MatrixLinearNs66 M S j c : Λ) := by
    rw [← sub_eq_zero, ← h_step_hyp_12596]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem abs_sum_le_lem_14 {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem det_abs_le_of_matrix_lem_16 {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(matrixMatrixDef_4 M S).det| ≤ bound R C H ∧ ∀ j c, |MatrixLinearNs66 M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have h_le_hyp_11368 : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have h_step_hyp_9926 : ∀ i j, |matrixMatrixDef_4 M S i j| ≤ Y := by
    intro i j
    have := abs_sum_le_lem_14 (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [matrixMatrixDef_4, mul_apply, transpose_apply, matrixMatrixDef_248, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  have diff_det_eq_of_matrix_lem_6 : |(matrixMatrixDef_4 M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) h_step_hyp_9926
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(matrixMatrixDef_4 M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(matrixMatrixDef_4 M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact h_step_hyp_9926 a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((matrixMatrixDef_248 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := abs_sum_le_lem_14 (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, matrixMatrixDef_248, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((matrixMatrixDef_4 M S).adjugate *ᵥ ((matrixMatrixDef_248 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using abs_sum_le_lem_14 _ _ (fun k => hadj c k) (fun k => hq j k)
  have schemes_curves_eq_lem_3492 : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |extend_2 S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [extend_2, hc] using hy ⟨c, hc⟩
    · rw [combinatorics_graph_eq_zero_lem_610 _ _ hc, abs_zero]; positivity
  have h_step_hyp_41694 : ∀ j c, |MatrixLinearNs66 M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [MatrixLinearNs66, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(matrixMatrixDef_4 M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((matrixMatrixDef_4 M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (schemes_curves_eq_lem_3492 _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have h_eq_hyp_322 : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg h_ne_zero_hyp_1368 (sub_nonneg.mpr h_le_hyp_11368)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ h_le_hyp_11368 (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨diff_det_eq_of_matrix_lem_6.trans (by linarith), fun j c => (h_step_hyp_41694 j c).trans h_eq_hyp_322⟩

omit [DecidableEq C] in
theorem sum_eq_of_matrix_abs_lem (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := combinatorics_graph_exists_of_matrix_lem M
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := det_abs_le_of_matrix_lem_16 hM S
  refine ⟨(matrixMatrixDef_4 M S).det, MatrixLinearNs66 M S, det_ne_zero_of_lin_indep_lem_6 hS, hd, core_arithmetic_eq_lem_15176, fun j => ?_,
    fun Λ _ hu x hx => sum_eq_of_matrix_det_lem_6 hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := combinatorics_graph_eq_of_matrix_lem_58 hS hmax j
  exact combinatorics_graph_eq_zero_of_matrix_lem he hw


end Arithmetic2.ArtinGaloisNs1256.CombinatoricsGraphNs64
