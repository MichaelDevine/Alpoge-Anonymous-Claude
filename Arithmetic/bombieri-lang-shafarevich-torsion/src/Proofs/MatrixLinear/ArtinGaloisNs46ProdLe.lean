import Mathlib

set_option linter.deprecated false

noncomputable section

open Matrix

namespace ProjectiveVarieties.K.ArtinGaloisNs46

variable {L ι σ Λ α : Type} [Field L] {v : AbsoluteValue L ℝ}

theorem prod_le_lem (s : Finset α) {x : α → L} (h : ∀ a, v (x a) ≤ 1) : v (∏ a ∈ s, x a) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun a _ => h a

theorem convexMeasureDef_624 [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {k k' : Matrix ι ι L} (e : k' * k = 1) (x : (α → ι) → L) (I : α → ι) :
    ∑ J : α → ι, (∏ s, k' (I s) (J s)) * ∑ K : α → ι, (∏ s, k (J s) (K s)) * x K = x I := by
  simp only [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have : ∀ K : α → ι, ∑ J : α → ι, ∏ s, k' (I s) (J s) * k (J s) (K s) = ∏ s, (1 : Matrix ι ι L) (I s) (K s) := fun K => by
    simp only [← e, mul_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [← Finset.sum_mul, this]
  rw [Finset.sum_eq_single I (fun K _ n => ?_) fun h => (h (Finset.mem_univ I)).elim]
  · simp
  · obtain ⟨s, n⟩ := Function.ne_iff.1 n
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ s) (by exact one_apply_ne' n)) _

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

omit [DecidableEq ι] in
theorem sum_exists_lem_8 (k : Matrix ι ι L) (S : Matrix ι σ L) (I : σ → ι) :
    ((k * S).submatrix I id).det = ∑ J : σ → ι, (∏ s, k (I s) (J s)) * (S.submatrix J id).det := by
  have : (k * S).submatrix I id = fun s => ∑ j, k (I s) j • S j := by
    ext s t
    simp [mul_apply]
  rw [this]
  refine (detRowAlternating.toMultilinearMap.map_sum fun s j => k (I s) j • S j).trans (Finset.sum_congr rfl fun J _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ (fun s => k (I s) (J s)) fun s => S (J s)

omit [DecidableEq ι] in
theorem mvpolyPolyMvpolyDef {S : Matrix ι σ L} (h : LinearIndependent L Sᵀ) : ∃ I : σ → ι, (S.submatrix I id).det ≠ 0 := by
  have := Submodule.exists_fun_fin_finrank_span_eq L (Set.range S.row)
  rw [← rank_eq_finrank_span_row, ← rank_transpose, LinearIndependent.rank_matrix (M := Sᵀ) h] at this
  obtain ⟨g, m, -, li⟩ := this
  choose I e using m
  rw [← funext e] at li
  exact ⟨I ∘ Fintype.equivFin σ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (li.comp _ (Fintype.equivFin σ).injective))).ne_zero⟩

omit [Fintype ι] [DecidableEq ι] in
theorem only {S : Matrix ι σ L} {f : σ → ι} (h : ∀ i ∉ Set.range f, S i = 0) (I : σ → ι) : v (S.submatrix I id).det ≤ v (S.submatrix f id).det := by
  by_cases z : (S.submatrix I id).det = 0
  · rw [z, map_zero]
    exact v.nonneg _
  choose t e using fun s => show I s ∈ Set.range f from by_contra fun n => z (det_eq_zero_of_row_eq_zero s (congrFun (h _ n)))
  have j : Function.Injective t := fun a b u => by_contra fun n => z (det_zero_of_row_eq n (congrArg S ((e a).symm.trans ((congrArg f u).trans (e b)))))
  rw [← funext e, show (S.submatrix (fun s => f (t s)) id) = (S.submatrix f id).submatrix (Equiv.ofBijective t j.bijective_of_finite) id from rfl, det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective t j.bijective_of_finite)) with u | u <;> simp [u]

variable (sum_le_lem_288 : IsNonarchimedean v)
include sum_le_lem_288

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem log_card_sum_le_lem_2 (s : Finset α) {x : α → L} {B : ℝ} (b : 0 ≤ B) (h : ∀ a, v (x a) ≤ B) : v (∑ a ∈ s, x a) ≤ B :=
  Finset.sum_induction x (fun y => v y ≤ B) (fun a c p q => (sum_le_lem_288 a c).trans (max_le p q)) (v.map_zero.trans_le b) fun a _ => h a

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem matrix_card_le_lem_2 [Fintype α] {c : α → α → L} (h : ∀ a b, v (c a b) ≤ 1) (x : α → L) : ⨆ a, v (∑ b, c a b * x b) ≤ ⨆ a, v (x a) :=
  have p := Real.iSup_nonneg fun a => v.nonneg (x a)
  Real.iSup_le (fun a => log_card_sum_le_lem_2 sum_le_lem_288 _ p fun b => (v.map_mul _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) (h a b)).trans
    (le_ciSup (f := fun a => v (x a)) (Finite.bddAbove_range _) b))) p

omit [Fintype σ] [DecidableEq σ]

theorem det_card_le_of_matrix_lem {k : Matrix ι ι L} (h : ∀ i j, v (k i j) ≤ 1) : v k.det ≤ 1 := by
  rw [det_apply']
  refine log_card_sum_le_lem_2 sum_le_lem_288 _ zero_le_one fun p => ?_
  rw [map_mul]
  refine mul_le_one₀ ?_ (v.nonneg _) (prod_le_lem _ fun i => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with u | u <;> simp [u]

theorem matrix_det_le_lem {k : Matrix ι ι L} (h : ∀ i j, v (k i j) ≤ 1) (d : v k.det = 1) : (∀ i j, v (k⁻¹ i j) ≤ 1) ∧ v k⁻¹.det = 1 := by
  refine ⟨fun i j => ?_, by rw [det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, d, inv_one]⟩
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀, d, inv_one, one_mul, adjugate_apply]
  refine det_card_le_of_matrix_lem sum_le_lem_288 fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [h]

theorem witt_subspace_eq_of_fin_place_val_lem [Fintype α] [DecidableEq α] {k : Matrix ι ι L} (h : ∀ i j, v (k i j) ≤ 1) (d : v k.det = 1) (x : (α → ι) → L) :
    ⨆ I : α → ι, v (∑ J : α → ι, (∏ s, k (I s) (J s)) * x J) = ⨆ I, v (x I) := by
  refine le_antisymm (matrix_card_le_lem_2 sum_le_lem_288 (c := fun I J : α → ι => ∏ s, k (I s) (J s)) (fun I J => prod_le_lem _ fun s => h (I s) (J s)) x) ?_
  have u : IsUnit k.det := Ne.isUnit fun z => by simp [z] at d
  exact (iSup_congr fun I => congrArg v (convexMeasureDef_624 (nonsing_inv_mul k u) x I).symm).trans_le
    (matrix_card_le_lem_2 sum_le_lem_288 (c := fun I J : α → ι => ∏ s, k⁻¹ (I s) (J s)) (fun I J => prod_le_lem _ fun s => (matrix_det_le_lem sum_le_lem_288 h d).1 (I s) (J s)) fun J : α → ι => ∑ K : α → ι, (∏ s, k (J s) (K s)) * x K)

omit sum_le_lem_288
variable (v) (F : Subfield L) (κ : ι → Λ)

def ConvexMeasureSitesNs2 (b : Matrix ι ι L) : Prop := ∀ i j, b i j ∈ F ∧ (κ i ≠ κ j → b i j = 0)
def MatrixLinearNs100 (g b : Matrix ι ι L) : Prop := ConvexMeasureSitesNs2 F κ b ∧ ∃ k, g = k * b ∧ ConvexMeasureSitesNs2 F κ k ∧ (∀ i j, v (k i j) ≤ 1) ∧ v k.det = 1

variable {v F κ}
include sum_le_lem_288

theorem MatrixLinearNs100.trans {a b c : Matrix ι ι L} (h : MatrixLinearNs100 v F κ a b) (h' : MatrixLinearNs100 v F κ b c) : MatrixLinearNs100 v F κ a c := by
  obtain ⟨-, k, rfl, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h
  obtain ⟨o, l, rfl, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := h'
  refine ⟨o, k * l, (Matrix.mul_assoc _ _ _).symm, fun i j => ⟨sum_mem fun t _ => mul_mem (linear_recurrence_eq_lem_486 i t).1 (l1 t j).1, fun n => Finset.sum_eq_zero fun t _ => ?_⟩,
    fun i j => log_card_sum_le_lem_2 sum_le_lem_288 _ zero_le_one fun t => (v.map_mul _ _).trans_le (mul_le_one₀ (linear_recurrence_eq_lem_500 i t) (v.nonneg _) (sqrtNormIntegralDef t j)), by rw [det_mul, map_mul, linear_recurrence_eq_lem_320, core_arithmetic_le_lem_1308, mul_one]⟩
  exact mul_eq_zero.2 ((eq_or_ne (κ i) (κ t)).symm.imp (linear_recurrence_eq_lem_486 i t).2 fun e => (l1 t j).2 fun u => n (e.trans u))

omit sum_le_lem_288 in
theorem linearRecurrenceDef {b : Matrix ι ι L} (o : ConvexMeasureSitesNs2 F κ b) (p : ι) (w : ι → L) (polynomial_rings_lt_lem_158 : w p = 0) (h : ∀ i, w i ∈ F ∧ v (w i) ≤ 1 ∧ (κ i ≠ κ p → w i = 0)) :
    MatrixLinearNs100 v F κ b (of fun i c => b i c - w i * b p c) := by
  refine ⟨fun i c => ⟨sub_mem (o i c).1 (mul_mem (h i).1 (o p c).1), fun n => ?_⟩, (1 : Matrix ι ι L).updateCol p (Pi.single p 1 + w), ?_, ?_, ?_, ?_⟩
  · rw [of_apply, (o i c).2 n, mul_eq_zero.2 ((eq_or_ne (κ i) (κ p)).symm.imp (h i).2.2 fun e => (o p c).2 fun u => n (e.trans u)), sub_zero]
  · ext i c
    have : ∀ t, (1 : Matrix ι ι L).updateCol p (Pi.single p 1 + w) i t = (if i = t then 1 else 0) + if t = p then w i else 0 := fun t => by
      rw [updateCol_apply, one_apply]
      split_ifs with a e e <;> simp_all
    simp [mul_apply, this, add_mul, Finset.sum_add_distrib, polynomial_rings_lt_lem_158]
  · intro i j
    rw [updateCol_apply, one_apply, Pi.add_apply, Pi.single_apply]
    have := h i
    split_ifs with a e e <;> simp_all
  · intro i j
    rw [updateCol_apply, one_apply, Pi.add_apply, Pi.single_apply]
    have := h i
    split_ifs with a e e <;> simp_all
  · rw [← cramer_apply, cramer_one]
    simp [polynomial_rings_lt_lem_158]

theorem det_eq_lem_342 (n : ι → ℕ) (U : Finset ι) : (∀ i, ∀ j ∈ U, n i < n j → i ∈ U) → ∀ b, ConvexMeasureSitesNs2 F κ b → (∀ i, ∀ j ∉ U, i ∈ U ∨ n i < n j → b i j = 0) →
    ∃ c, MatrixLinearNs100 v F κ b c ∧ ∀ i j, n i < n j → c i j = 0 := by
  have norm_le_lem_972 : ∀ b, ConvexMeasureSitesNs2 F κ b → MatrixLinearNs100 v F κ b b := fun b o => ⟨o, 1, (Matrix.one_mul b).symm, fun i j => by rw [one_apply]; split_ifs with e <;> simp [e],
    fun i j => by rw [one_apply]; split_ifs <;> simp, by simp⟩
  induction U using Finset.induction_on_max_value n with
  | empty => exact fun _ b o z => ⟨b, norm_le_lem_972 b o, fun i j l => z i j (Finset.notMem_empty j) (.inr l)⟩
  | insert j U IsAbsExistsPred342 IsMatrixLinearLePred76 ih =>
    intro lo b o z
    have matrix_linear_mem_of_norm_lem_8 := Finset.mem_insert_self j U
    obtain ⟨b, r, z, top⟩ : ∃ c, MatrixLinearNs100 v F κ b c ∧ (∀ i, ∀ t ∉ insert j U, i ∈ insert j U ∨ n i < n t → c i t = 0) ∧ ∀ i ∈ U, v (c i j) ≤ v (c j j) := by
      obtain ⟨p, mp, hp⟩ := (insert j U).exists_max_image (fun i => v (b i j)) ⟨j, matrix_linear_mem_of_norm_lem_8⟩
      rcases le_or_gt (v (b p j)) (v (b j j)) with l | l
      · exact ⟨b, norm_le_lem_972 b o, z, fun i m => (hp i (Finset.mem_insert_of_mem m)).trans l⟩
      have pj : p ≠ j := fun e => l.ne (by rw [e])
      have abs_ne_zero_lem_140 : κ p = κ j := by_contra fun e => ((v.nonneg _).trans_lt l).ne' (by rw [(o p j).2 e, map_zero])
      refine ⟨_, linearRecurrenceDef o p (Pi.single j 1) (Pi.single_eq_of_ne pj 1) fun i => ?_, fun i t m u => by rw [of_apply, z i t m u, z p t m (.inl mp), mul_zero, sub_zero], fun i m => ?_⟩
      · rw [Pi.single_apply]
        split_ifs with e <;> simp [e, abs_ne_zero_lem_140]
      · rw [of_apply, of_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem m IsAbsExistsPred342), Pi.single_eq_same, zero_mul, sub_zero, one_mul]
        have := sum_le_lem_288 (b j j) (-(b j j - b p j))
        rw [← sub_eq_add_neg, sub_sub_cancel, v.map_neg] at this
        exact (hp i (Finset.mem_insert_of_mem m)).trans ((le_max_iff.1 this).resolve_left l.not_ge)
    have s := linearRecurrenceDef (v := v) r.1 j (fun i => if i ∈ U then b i j / b j j else 0) (if_neg IsAbsExistsPred342) fun i => by
      split_ifs with m
      · exact ⟨div_mem (r.1 i j).1 (r.1 j j).1, (map_div₀ v _ _).trans_le (div_le_one_of_le₀ (top i m) (v.nonneg _)), fun e => by rw [(r.1 i j).2 e, zero_div]⟩
      · simp
    have lo' : ∀ i t, t ∈ insert j U → n t ≤ n j → n i < n t → i ∈ U := fun i t m a l => (Finset.mem_insert.1 (lo i t m l)).resolve_left fun e => (l.trans_le a).ne (by rw [e])
    obtain ⟨c, t, e⟩ := ih (fun i t m => lo' i t (Finset.mem_insert_of_mem m) (IsMatrixLinearLePred76 t m)) _ s.1 fun i t m u => by
      rcases eq_or_ne t j with rfl | norm_abs_exists_lem_4
      · have polynomial_rings_eq_lem := u.elim id (lo' i t matrix_linear_mem_of_norm_lem_8 le_rfl)
        rw [of_apply, if_pos polynomial_rings_eq_lem]
        by_cases q : b t t = 0
        · rw [q, mul_zero, sub_zero]
          exact v.nonpos_iff.1 ((top i polynomial_rings_eq_lem).trans_eq (by rw [q, map_zero]))
        · rw [div_mul_cancel₀ _ q, sub_self]
      · have m' : t ∉ insert j U := fun w => (Finset.mem_insert.1 w).elim norm_abs_exists_lem_4 m
        rw [of_apply, z i t m' (u.imp_left Finset.mem_insert_of_mem), z j t m' (.inl matrix_linear_mem_of_norm_lem_8), mul_zero, sub_zero]
    exact ⟨c, (r.trans sum_le_lem_288 s).trans sum_le_lem_288 t, e⟩

end ProjectiveVarieties.K.ArtinGaloisNs46
