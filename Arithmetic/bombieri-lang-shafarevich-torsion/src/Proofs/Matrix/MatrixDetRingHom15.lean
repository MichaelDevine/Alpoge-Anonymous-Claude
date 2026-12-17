module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace aux_sym_5167.AuxNs2876.MatrixDetNs4

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def aux_sym_383 (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem aux_eq_lem_12587 (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : aux_sym_383 S y c = y c := by
  simp [aux_sym_383]

omit [Fintype C] in
theorem eq_zero_of_finset_lem_60 (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    aux_sym_383 S y c = 0 := by
  simp [aux_sym_383, hc]

def matrixFinsetDef_15 {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem eq_of_matrix_finset_lem_6 {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ aux_sym_383 S y = matrixFinsetDef_15 M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, matrixFinsetDef_15, submatrix_apply, id]
  calc ∑ c, M r c * aux_sym_383 S y c = ∑ c ∈ S, M r c * aux_sym_383 S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [eq_zero_of_finset_lem_60 S y hc]).symm
    _ = ∑ c : S, M r c * aux_sym_383 S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [aux_eq_lem_12587]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem aux_lem_48 (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have aux_sym_8036 : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card aux_sym_8036
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem aux_lem_4896 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = matrixFinsetDef_15 M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, h_step_29088, aux_sym_8036⟩ := hj
  set a' := Function.update a j 0 with h_step_10003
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
  refine ⟨a j, fun h0 => aux_sym_8036 ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at h_step_29088 ⊢
    exact hS a' ha' h_step_29088
  · have aux_sym_9549 : aux_sym_383 S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [aux_sym_383, hc]
      · simp [aux_sym_383, hc, ha' c hc]
    rw [← eq_of_matrix_finset_lem_6, aux_sym_9549, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, h_step_29088]

omit [Fintype R] [Fintype C] in
theorem aux_eq_lem_13259 (S : Finset C) {j : C} (hj : j ∈ S) :
    aux_sym_383 S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [aux_sym_383, hc]
    · simp [aux_sym_383, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [aux_sym_383, hc, hcj]

omit [Fintype R] in
theorem ne_zero_of_matrix_finset_lem {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = matrixFinsetDef_15 M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← eq_of_matrix_finset_lem_6, aux_eq_lem_13259 S hj]
  · exact aux_lem_4896 hS (hmax j hj)

def aux_decl_156 (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (matrixFinsetDef_15 M S)ᵀ * matrixFinsetDef_15 M S

theorem det_ne_zero_lem_48 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (aux_decl_156 M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, h_step_25476⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have h_step_33559 : matrixFinsetDef_15 M S *ᵥ y = 0 := by
    have h2 : (matrixFinsetDef_15 M S *ᵥ y) ⬝ᵥ (matrixFinsetDef_15 M S *ᵥ y) = 0 := by
      calc (matrixFinsetDef_15 M S *ᵥ y) ⬝ᵥ (matrixFinsetDef_15 M S *ᵥ y) = y ⬝ᵥ ((matrixFinsetDef_15 M S)ᵀ *ᵥ (matrixFinsetDef_15 M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (matrixFinsetDef_15 M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (aux_decl_156 M S *ᵥ y) := by rw [aux_decl_156, mulVec_mulVec]
        _ = 0 := by rw [h_step_25476, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (aux_sym_383 S y) (fun c hc => eq_zero_of_finset_lem_60 S y hc)
    (by rw [eq_of_matrix_finset_lem_6]; exact h_step_33559)
  funext c
  simpa [aux_eq_lem_12587] using congrFun h3 c

def AuxNs209 (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (aux_decl_156 M S).det • Pi.single j 1 -
    aux_sym_383 S ((aux_decl_156 M S).adjugate *ᵥ ((matrixFinsetDef_15 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem eq_zero_of_matrix_finset_lem {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = matrixFinsetDef_15 M S *ᵥ w) : M *ᵥ AuxNs209 M S j = 0 := by
  have h : e • (M *ᵥ AuxNs209 M S j) = 0 := by
    calc e • (M *ᵥ AuxNs209 M S j)
        = (aux_decl_156 M S).det • (e • (M *ᵥ Pi.single j 1)) - matrixFinsetDef_15 M S *ᵥ ((aux_decl_156 M S).adjugate *ᵥ
            ((matrixFinsetDef_15 M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [AuxNs209, mulVec_sub, mulVec_smul, eq_of_matrix_finset_lem_6, smul_sub]
          rw [smul_comm]
      _ = (aux_decl_156 M S).det • (matrixFinsetDef_15 M S *ᵥ w) - matrixFinsetDef_15 M S *ᵥ (((aux_decl_156 M S).adjugate * aux_decl_156 M S) *ᵥ
          w) := by
          rw [hw, aux_decl_156, mulVec_mulVec w (matrixFinsetDef_15 M S)ᵀ (matrixFinsetDef_15 M S),
            mulVec_mulVec w ((matrixFinsetDef_15 M S)ᵀ * matrixFinsetDef_15 M S).adjugate ((matrixFinsetDef_15 M S)ᵀ * matrixFinsetDef_15 M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem aux_lem_8368 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((aux_decl_156 M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (AuxNs209 M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (aux_decl_156 M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (AuxNs209 M S j c : Λ) with h_step_11123
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have h_step_36781 : ∀ j, (AuxNs209 M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [AuxNs209, Pi.sub_apply, Pi.smul_apply, eq_zero_of_finset_lem_60 _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [h_step_11123, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h_step_36781, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have h_step_54427 : M.map f *ᵥ y = 0 := by
    have aux_sym_6589 : ∀ j, M.map f *ᵥ (fun c => (AuxNs209 M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (AuxNs209 M S j) r
      obtain ⟨e, he, w, hw⟩ := ne_zero_of_matrix_finset_lem hS hmax j
      rw [eq_zero_of_matrix_finset_lem he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [h_step_11123, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, aux_sym_6589]
  have hyS : y = aux_sym_383 S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [aux_sym_383, hc]
    · rw [hoff c hc, eq_zero_of_finset_lem_60 _ _ hc]
  have hP : matrixFinsetDef_15 (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← eq_of_matrix_finset_lem_6, ← hyS, h_step_54427]
  have hG : (aux_decl_156 M S).map f = (matrixFinsetDef_15 (M.map f) S)ᵀ * matrixFinsetDef_15 (M.map f) S := by
    rw [aux_decl_156, Matrix.map_mul, transpose_map]; rfl
  have aux_sym_6395 : ((aux_decl_156 M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((aux_decl_156 M S).map f).adjugate *ᵥ (((aux_decl_156 M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, aux_sym_6395, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [aux_sym_383]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (AuxNs209 M S j c : Λ) := by
    rw [← sub_eq_zero, ← h_step_11123]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem sum_le_lem_19 {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem det_le_of_matrix_finset_lem_3 {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(aux_decl_156 M S).det| ≤ bound R C H ∧ ∀ j c, |AuxNs209 M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have h_step_40752 : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have h_step_8739 : ∀ i j, |aux_decl_156 M S i j| ≤ Y := by
    intro i j
    have := sum_le_lem_19 (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [aux_decl_156, mul_apply, transpose_apply, matrixFinsetDef_15, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have h_step_37854 : 0 ≤ A := by positivity
  have aux_sym_6395 : |(aux_decl_156 M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) h_step_8739
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(aux_decl_156 M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(aux_decl_156 M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact h_step_8739 a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((matrixFinsetDef_15 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := sum_le_lem_19 (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, matrixFinsetDef_15, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((aux_decl_156 M S).adjugate *ᵥ ((matrixFinsetDef_15 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using sum_le_lem_19 _ _ (fun k => hadj c k) (fun k => hq j k)
  have aux_sym_9549 : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |aux_sym_383 S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [aux_sym_383, hc] using hy ⟨c, hc⟩
    · rw [eq_zero_of_finset_lem_60 _ _ hc, abs_zero]; positivity
  have h_step_36781 : ∀ j c, |AuxNs209 M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [AuxNs209, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(aux_decl_156 M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((aux_decl_156 M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (aux_sym_9549 _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have h_step_2030 : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg h_step_37854 (sub_nonneg.mpr h_step_40752)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ h_step_40752 (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨aux_sym_6395.trans (by linarith), fun j c => (h_step_36781 j c).trans h_step_2030⟩

omit [DecidableEq C] in
theorem sum_ne_zero_of_matrix_lem (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := aux_lem_48 M
  obtain ⟨hd, aux_sym_6589⟩ := det_le_of_matrix_finset_lem_3 hM S
  refine ⟨(aux_decl_156 M S).det, AuxNs209 M S, det_ne_zero_lem_48 hS, hd, aux_sym_6589, fun j => ?_,
    fun Λ _ hu x hx => aux_lem_8368 hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := ne_zero_of_matrix_finset_lem hS hmax j
  exact eq_zero_of_matrix_finset_lem he hw


end aux_sym_5167.AuxNs2876.MatrixDetNs4
