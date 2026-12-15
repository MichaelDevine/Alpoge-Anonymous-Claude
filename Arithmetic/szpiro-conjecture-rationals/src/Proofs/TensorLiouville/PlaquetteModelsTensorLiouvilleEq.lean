module

public import Proofs.TensorLiouville.PlaquetteModelsIndicator

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : WittSubspaceNs304 → Prop} {a b w : ConvexMeasureNs1494} {ι : Type}

private lemma tensor_liouville_eq_lem_920 (e e' : WittSubspaceNs304) : witt_subspace_eq_lem_40 (e + e') = witt_subspace_eq_lem_40 e + witt_subspace_eq_lem_40 e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma tensor_liouville_eq_zero_lem_22 (i : ℕ) (k : ℤ) : witt_subspace_eq_lem_40 (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma supp_sum_eq_zero_lem_8 : witt_subspace_eq_lem_40 0 = 0 := rfl
private lemma supp_sum_mem_lem_20 {e : WittSubspaceNs304} (h : ∀ j ∈ e.support, j < i) : witt_subspace_eq_lem_40 e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma supp_sum_le_lem_4 {e : WittSubspaceNs304} {s : Finset ℕ} (h : e.support ⊆ s) : mvpolyPolySuppDef e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma supp_le_lem_54 (e e' : WittSubspaceNs304) : mvpolyPolySuppDef (e + e') ≤ mvpolyPolySuppDef e + mvpolyPolySuppDef e' := by
  rw [supp_sum_le_lem_4 (Finsupp.support_add (g₁ := e) (g₂ := e')), supp_sum_le_lem_4 (e := e) subset_union_left,
    supp_sum_le_lem_4 (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma tensor_liouville_le_lem_216 (i : ℕ) (k : ℤ) : mvpolyPolySuppDef (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma supp_le_lem_12 (e : WittSubspaceNs304) (k : ℕ) : (e k).natAbs ≤ mvpolyPolySuppDef e := by
  rw [supp_sum_le_lem_4 (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma supp_coeff_sum_mem_lem_46 (z : ℤ) : (z : ConvexMeasureNs1494) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma submodule_sum_le_lem_10 (w : ConvexMeasureNs1494) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : WittSubspaceNs304) : ℝ := 2 ^ ((mvpolyPolySuppDef e : ℝ) / D)
private lemma tensor_liouville_le_lem_98 (D : ℕ) (e : WittSubspaceNs304) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma prime_spectrum_log_le_lem_2 (D : ℕ) (e : WittSubspaceNs304) : 0 ≤ wt D e := zero_le_one.trans (tensor_liouville_le_lem_98 D e)
private lemma supp_coeff_abs_le_lem_4 (D : ℕ) (e e' : WittSubspaceNs304) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast supp_le_lem_54 e e'
private lemma coeff_abs_mem_of_supp_lem_2 {s : Finset WittSubspaceNs304} (h : w.coeff.support ⊆ s) :
    norm_integral_eq_of_measurable_lem D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma coeff_abs_le_lem_64 (e : WittSubspaceNs304) (z : ℤ) : norm_integral_eq_of_measurable_lem D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [norm_integral_eq_of_measurable_lem, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma supp_coeff_abs_le_lem_14 (e : WittSubspaceNs304) : |(w.coeff e : ℝ)| * wt D e ≤ norm_integral_eq_of_measurable_lem D w := by
  rw [coeff_abs_mem_of_supp_lem_2 (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (prime_spectrum_log_le_lem_2 D e)) (mem_insert_self _ _)
private lemma supp_coeff_abs_le_lem_10 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ norm_integral_eq_of_measurable_lem D w := by
  rw [coeff_abs_mem_of_supp_lem_2 Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (tensor_liouville_le_lem_98 D e)

lemma convex_measure_eq_zero_lem_728 (D w) : 0 ≤ norm_integral_eq_of_measurable_lem D w :=
  (mul_nonneg (abs_nonneg _) (prime_spectrum_log_le_lem_2 D 0)).trans (supp_coeff_abs_le_lem_14 (w := w) 0)
@[simp] lemma convex_measure_iff_lem_362 : norm_integral_eq_of_measurable_lem D 0 = 0 := by simp [norm_integral_eq_of_measurable_lem]
@[simp] lemma tensor_liouville_eq_lem_924 : norm_integral_eq_of_measurable_lem D 1 = 1 := by simp [AddMonoidAlgebra.one_def, coeff_abs_le_lem_64, wt, mvpolyPolySuppDef]
@[simp] lemma tensor_liouville_eq_lem_696 : norm_integral_eq_of_measurable_lem D (-w) = norm_integral_eq_of_measurable_lem D w := by
  rw [coeff_abs_mem_of_supp_lem_2 (w := -w) (s := w.coeff.support) (by simp), coeff_abs_mem_of_supp_lem_2 (w := w) Subset.rfl]
  simp
lemma supp_coeff_le_of_mvpoly_poly_lem_110 : norm_integral_eq_of_measurable_lem D (a + b) ≤ norm_integral_eq_of_measurable_lem D a + norm_integral_eq_of_measurable_lem D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [coeff_abs_mem_of_supp_lem_2 h, coeff_abs_mem_of_supp_lem_2 (w := a) subset_union_left, coeff_abs_mem_of_supp_lem_2 (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (prime_spectrum_log_le_lem_2 D e)
private lemma sum_le_lem_702 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem D (f i) :=
  Finset.le_sum_of_subadditive (norm_integral_eq_of_measurable_lem D) convex_measure_iff_lem_362.le (fun _ _ => supp_coeff_le_of_mvpoly_poly_lem_110) s f
lemma card_le_of_matrix_lem_6 : norm_integral_eq_of_measurable_lem D (a * b) ≤ norm_integral_eq_of_measurable_lem D a * norm_integral_eq_of_measurable_lem D b := by
  conv_lhs => rw [submodule_sum_le_lem_10 a, submodule_sum_le_lem_10 b, sum_mul_sum]
  rw [coeff_abs_mem_of_supp_lem_2 (w := a) Subset.rfl, coeff_abs_mem_of_supp_lem_2 (w := b) Subset.rfl, sum_mul_sum]
  refine (sum_le_lem_702 _ _).trans (sum_le_sum fun e _ => (sum_le_lem_702 _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, coeff_abs_le_lem_64, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (supp_coeff_abs_le_lem_4 D e e') (by positivity)
lemma sum_prod_le_lem_34 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem D (f i) := sum_le_lem_702 s f
lemma abs_prod_le_lem_24 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm_integral_eq_of_measurable_lem D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact card_le_of_matrix_lem_6.trans (mul_le_mul_of_nonneg_left ih (convex_measure_eq_zero_lem_728 _ _))
lemma TensorLiouvilleNs178.abs_le_lem_2132 (h : TensorLiouvilleNs178 w) : norm_integral_eq_of_measurable_lem D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma convex_measure_le_lem_1518 (p : Prop) : norm_integral_eq_of_measurable_lem D (propIndicator p) ≤ 1 := (TensorLiouvilleNs178.propIndicator p).abs_le_lem_2132
lemma abs_le_lem_1234 {p : SignType × ℤ} (h : |p.2| ≤ D) : norm_integral_eq_of_measurable_lem D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [tensor_liouville_le_lem_216, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, coeff_abs_le_lem_64]
  exact (mul_le_of_le_one_left (prime_spectrum_log_le_lem_2 _ _) h1).trans h2
lemma coeff_abs_le_lem_26 (e : WittSubspaceNs304) : norm_integral_eq_of_measurable_lem D (tensorLiouvilleDef_130 e) = 2 ^ ((mvpolyPolySuppDef e : ℝ) / D) := by simp [tensorLiouvilleDef_130, coeff_abs_le_lem_64, wt]
lemma coeff_abs_le_of_finrank_lem {c : ℕ} (h : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c) (e : WittSubspaceNs304) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (tensor_liouville_le_lem_98 D e)).trans (supp_coeff_abs_le_lem_14 (w := w) e)).trans h
  exact_mod_cast this
lemma witt_subspace_le_lem_564 {c : ℕ} (hD : 0 < D) (h : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c) {e : WittSubspaceNs304} (he : e ∈ w.coeff.support) : mvpolyPolySuppDef e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (prime_spectrum_log_le_lem_2 D e) h1).trans (supp_coeff_abs_le_lem_14 e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma tensor_liouville_prop_of_supp_lem {e : WittSubspaceNs304} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    WittSubspaceNs1200 lo hi (AddMonoidAlgebra.single e z) := fun e' matrix_linear_eq_zero_lem_1192 => by
  rw [AddMonoidAlgebra.coeff_single] at matrix_linear_eq_zero_lem_1192
  rwa [mem_singleton.1 (Finsupp.support_single_subset matrix_linear_eq_zero_lem_1192)]
lemma WittSubspaceNs1200.mono (h : WittSubspaceNs1200 lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : WittSubspaceNs1200 lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma WittSubspaceNs1200.mvpoly_poly_eq_lem_20 : WittSubspaceNs1200 lo hi 0 := fun e he => by simp at he
lemma WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (z : ℤ) : WittSubspaceNs1200 lo hi (z : ConvexMeasureNs1494) := supp_coeff_sum_mem_lem_46 z ▸ tensor_liouville_prop_of_supp_lem z (by simp)
lemma TensorLiouvilleNs178.tensor_liouville_eq_lem (h : TensorLiouvilleNs178 w) : WittSubspaceNs1200 lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact WittSubspaceNs1200.combinatorics_graph_eq_lem_22 _
lemma WittSubspaceNs1200.add (h : WittSubspaceNs1200 lo hi a) (h' : WittSubspaceNs1200 lo hi b) : WittSubspaceNs1200 lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma WittSubspaceNs1200.mul (h : WittSubspaceNs1200 lo hi a) (h' : WittSubspaceNs1200 lo hi b) : WittSubspaceNs1200 lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma WittSubspaceNs1200.core_arithmetic_prop_lem_8 {s : Finset ι} {f : ι → ConvexMeasureNs1494} (h : ∀ i ∈ s, WittSubspaceNs1200 lo hi (f i)) : WittSubspaceNs1200 lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => WittSubspaceNs1200.add) WittSubspaceNs1200.mvpoly_poly_eq_lem_20 h
lemma WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem {s : Finset ι} {f : ι → ConvexMeasureNs1494} (h : ∀ i ∈ s, WittSubspaceNs1200 lo hi (f i)) : WittSubspaceNs1200 lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => WittSubspaceNs1200.mul) TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem h
lemma supp_le_lem_18 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : WittSubspaceNs1200 lo hi (mono i p) :=
  tensor_liouville_prop_of_supp_lem _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma tensor_liouville_eq_zero_of_supp_lem {e : WittSubspaceNs304} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : WittSubspaceNs1200 lo hi (tensorLiouvilleDef_130 e) := tensor_liouville_prop_of_supp_lem 1 h

private lemma supp_coeff_sum_eq_zero_lem : coeffDef_46 P 0 = 0 := by simp [coeffDef_46]
private lemma supp_coeff_sum_mem_lem_30 :
    coeffDef_46 P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-witt_subspace_eq_lem_40 e) else 0 := rfl
lemma coeff_sum_lt_lem_6 : coeffDef_46 P (a + b) = coeffDef_46 P a + coeffDef_46 P b := by
  unfold coeffDef_46
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma sum_mem_lem_56 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : coeffDef_46 P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffDef_46 P (f i) :=
  map_sum (⟨⟨coeffDef_46 P, supp_coeff_sum_eq_zero_lem⟩, fun _ _ => coeff_sum_lt_lem_6⟩ : ConvexMeasureNs1494 →+ ℚ) f s
lemma tensor_liouville_eq_lem_646 (z : ℤ) : coeffDef_46 P ((z : ConvexMeasureNs1494) * w) = z * coeffDef_46 P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨coeffDef_46 P, supp_coeff_sum_eq_zero_lem⟩, fun _ _ => coeff_sum_lt_lem_6⟩ : ConvexMeasureNs1494 →+ ℚ) z w
lemma tensor_liouville_eq_lem_390 (e : WittSubspaceNs304) (z : ℤ) :
    coeffDef_46 P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-witt_subspace_eq_lem_40 e) else 0 := by
  rw [coeffDef_46, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma tensor_liouville_eq_of_supp_coeff_lem (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    coeffDef_46 P (a * b) = coeffDef_46 P a * ev b := by
  conv_lhs => rw [submodule_sum_le_lem_10 a, submodule_sum_le_lem_10 b, sum_mul_sum]
  rw [supp_coeff_sum_mem_lem_30 (w := a), ev, supp_coeff_sum_mem_lem_30 (w := b), sum_mul_sum, sum_mem_lem_56]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_mem_lem_56]
  refine sum_congr rfl fun e' matrix_linear_eq_zero_lem_1192 => ?_
  rw [AddMonoidAlgebra.single_mul_single, tensor_liouville_eq_lem_390, ite_eq_left trivial, if_congr (hP e e' matrix_linear_eq_zero_lem_1192) rfl rfl]
  split_ifs
  · rw [tensor_liouville_eq_lem_920, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma matrix_linear_prop_lem_644 : ev (a * b) = ev a * ev b := tensor_liouville_eq_of_supp_coeff_lem fun _ _ _ => Iff.rfl
lemma coeff_eq_lem_284 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, tensor_liouville_eq_lem_390, ite_eq_left trivial, tensor_liouville_eq_zero_lem_22]
lemma tensor_liouville_iff_lem_74 (z : ℤ) : ev (z : ConvexMeasureNs1494) = z := by
  simp [ev, supp_coeff_sum_mem_lem_46, tensor_liouville_eq_lem_390, supp_sum_eq_zero_lem_8]
lemma tensor_liouville_eq_lem_392 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : WittSubspaceNs1200 i (i + 1) b) :
    coeffDef_46 P (a * b) = coeffDef_46 P a * ev b := by
  refine tensor_liouville_eq_of_supp_coeff_lem fun e e' matrix_linear_eq_zero_lem_1192 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' matrix_linear_eq_zero_lem_1192 j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma sum_iff_lem_58 (h : j ≤ i) (e : WittSubspaceNs304) (k : ℤ) : IsSumLePred60 H j (e + Finsupp.single i k) ↔ IsSumLePred60 H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma sum_iff_lem_10 {e : WittSubspaceNs304} :
    IsSumLePred60 H (i + 1) e ↔ IsSumLePred60 H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [IsSumLePred60, Nat.forall_lt_succ_right]
private lemma tensor_liouville_iff_of_supp_coeff_lem (h : WittSubspaceNs1200 0 (i + 1) w) {e : WittSubspaceNs304} (he : e ∈ w.coeff.support) :
    IsSumLePred60 H (i + 1) e ↔ IsSumLePred60 H i e ∧ 0 < witt_subspace_eq_lem_40 e ∧ witt_subspace_eq_lem_40 e ≤ H i := by
  rw [sum_iff_lem_10, supp_sum_mem_lem_20 fun j hj => (h e he j hj).2]
private lemma tensor_liouville_le_of_supp_coeff_lem (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) {e : WittSubspaceNs304} (he : e ∈ w.coeff.support)
    (hw : IsSumLePred60 H i e) : 0 < witt_subspace_eq_lem_40 e ∧ witt_subspace_eq_lem_40 e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((tensor_liouville_iff_of_supp_coeff_lem h he).1 hw).2

private lemma tensor_liouville_eq_of_supp_coeff_lem_2 {Q : WittSubspaceNs304 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : coeffDef_46 P w = coeffDef_46 Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma tensor_liouville_eq_lem_522 (Q : WittSubspaceNs304 → Prop) :
    coeffDef_46 P w = coeffDef_46 (fun e => P e ∧ Q e) w + coeffDef_46 (fun e => P e ∧ ¬ Q e) w := by
  simp only [supp_coeff_sum_mem_lem_30, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma supp_coeff_sum_mem_lem_10 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → witt_subspace_eq_lem_40 e ≤ k) : IsTensorLiouvilleExistsPred12 (-k) (coeffDef_46 P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - witt_subspace_eq_lem_40 e).toNat else 0, ?_⟩
  rw [supp_coeff_sum_mem_lem_30, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma abs_le_of_supp_coeff_lem {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ witt_subspace_eq_lem_40 e) :
    (|coeffDef_46 P w| : ℝ) ≤ norm_integral_eq_of_measurable_lem D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right supp_coeff_abs_le_lem_10 (by positivity))
  rw [supp_coeff_sum_mem_lem_30, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma abs_le_lem_2210 (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) : (|abs_le_lem_984 H i w| : ℝ) ≤ norm_integral_eq_of_measurable_lem D w := by
  simpa [abs_le_lem_984] using abs_le_of_supp_coeff_lem (D := D) (k := 0) fun e he hw => (tensor_liouville_le_of_supp_coeff_lem (H := H) hi h he hw).1.le
lemma tensor_liouville_le_lem_62 (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) : IsTensorLiouvilleExistsPred12 (-(H (i - 1) : ℤ)) (abs_le_lem_984 H i w) :=
  supp_coeff_sum_mem_lem_10 fun _ he hw => (tensor_liouville_le_of_supp_coeff_lem hi h he hw).2
lemma tensor_liouville_eq_lem_582 (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) (hH : H (i - 1) ≤ H i) : abs_le_lem_984 H (i + 1) w = abs_le_lem_984 H i w := by
  refine tensor_liouville_eq_of_supp_coeff_lem_2 fun e he => ?_
  rw [tensor_liouville_iff_of_supp_coeff_lem (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := tensor_liouville_le_of_supp_coeff_lem hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma tensor_liouville_eq_lem_246 (h : 0 < H 0) (z : ℤ) :
    abs_le_lem_984 H 1 (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) * (z : ConvexMeasureNs1494)) = z / 2 ^ H 0 := by
  have hw : IsSumLePred60 H 1 (Finsupp.single 0 (H 0)) := by simpa [IsSumLePred60] using h
  rw [abs_le_lem_984, mul_comm, tensor_liouville_eq_lem_646, tensorLiouvilleDef_130, tensor_liouville_eq_lem_390, ite_eq_left hw, tensor_liouville_eq_zero_lem_22]
  simp [div_eq_mul_inv]

lemma TensorLiouvilleNs68.core_arithmetic_eq_lem_114 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : TensorLiouvilleNs68 ε a a := ⟨0, by simpa using h⟩
lemma TensorLiouvilleNs68.trans {ε ε' a b c : ℚ} (h : TensorLiouvilleNs68 ε a b) (h' : TensorLiouvilleNs68 ε' b c) : TensorLiouvilleNs68 (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma TensorLiouvilleNs68.mono {ε ε' a b : ℚ} (h : TensorLiouvilleNs68 ε a b) (h' : ε ≤ ε') : TensorLiouvilleNs68 ε' a b := h.imp fun _ k => k.trans h'
lemma TensorLiouvilleNs68.core_arithmetic_eq_lem_238 {ε a b : ℚ} (h : TensorLiouvilleNs68 ε a b) (c : ℚ) : TensorLiouvilleNs68 ε (a + c) (b + c) := by
  simpa only [TensorLiouvilleNs68, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : WittSubspaceNs1200 0 (i + 1) w) (hn : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    TensorLiouvilleNs68 (1 / 2 ^ s) (abs_le_lem_984 H i w) (abs_le_lem_984 H (i + 1) w) := by
  obtain ⟨z, hz⟩ : IsTensorLiouvilleExistsPred12 (-0) (coeffDef_46 (fun e => IsSumLePred60 H i e ∧ witt_subspace_eq_lem_40 e ≤ 0) w) := supp_coeff_sum_mem_lem_10 fun _ _ h => h.2
  have h_step_hyp_47216 := abs_le_of_supp_coeff_lem (D := D) (w := w) (k := c + s)
    (P := fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ ¬ witt_subspace_eq_lem_40 e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : abs_le_lem_984 H (i + 1) w = coeffDef_46 (fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ witt_subspace_eq_lem_40 e ≤ H i) w :=
    tensor_liouville_eq_of_supp_coeff_lem_2 fun e he => by rw [tensor_liouville_iff_of_supp_coeff_lem h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, abs_le_lem_984, tensor_liouville_eq_lem_522 fun e => witt_subspace_eq_lem_40 e ≤ 0, hz,
    tensor_liouville_eq_lem_522 (P := fun e => IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) fun e => witt_subspace_eq_lem_40 e ≤ H i]
  have hle : norm_integral_eq_of_measurable_lem D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |coeffDef_46 (fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ ¬ witt_subspace_eq_lem_40 e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h_step_hyp_47216.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma TensorLiouvilleNs192.core_arithmetic_eq_lem_114 (w : ConvexMeasureNs1494) : TensorLiouvilleNs192 i w w := fun _ _ _ => rfl
lemma TensorLiouvilleNs192.mul {a' b' : ConvexMeasureNs1494} (h : TensorLiouvilleNs192 i a' a) (h' : TensorLiouvilleNs192 i b' b) : TensorLiouvilleNs192 i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma TensorLiouvilleNs192.core_arithmetic_prop_lem_8 {s : Finset ι} {f f' : ι → ConvexMeasureNs1494} (h : ∀ k ∈ s, TensorLiouvilleNs192 i (f' k) (f k)) :
    TensorLiouvilleNs192 i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, sum_mem_lem_56, sum_mem_lem_56]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma TensorLiouvilleNs192.sum_prod_mem_of_mvpoly_poly_lem {s : Finset ι} {f f' : ι → ConvexMeasureNs1494} (h : ∀ k ∈ s, TensorLiouvilleNs192 i (f' k) (f k)) :
    TensorLiouvilleNs192 i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact TensorLiouvilleNs192.core_arithmetic_eq_lem_114 _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma TensorLiouvilleNs192.abs_le_lem_984 {a' : ConvexMeasureNs1494} (h : TensorLiouvilleNs192 i a' a) (L : ConvexMeasureNs1494) : abs_le_lem_984 H i (L * a') = abs_le_lem_984 H i (L * a) :=
  h _ (fun e k => sum_iff_lem_58 le_rfl e k) L
private lemma tensor_liouville_lt_of_abs_sum_lem : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := tensor_liouville_lt_of_abs_sum_lem hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := tensor_liouville_lt_of_abs_sum_lem (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma convex_measure_eq_lem_3700 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := tensor_liouville_lt_of_abs_sum_lem hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def injSumDef_4 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : WittSubspaceNs304 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section injSumDef_4
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma tensor_liouville_eq_zero_of_inj_lem (core_arithmetic_eq_lem_15176 : v.Injective) (n : R → ℕ) (r : R) : injSumDef_4 v d n (v r) = (n r : ℤ) - d := by
  rw [injSumDef_4, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (core_arithmetic_eq_lem_15176.ne hr).symm,
    Finsupp.single_eq_same]
private lemma inj_eq_zero_lem_6 (n : R → ℕ) (hj : j ∉ Set.range v) : injSumDef_4 v d n j = 0 := by
  rw [injSumDef_4, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma tensor_liouville_eq_of_inj_lem_6 (core_arithmetic_eq_lem_15176 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => injSumDef_4 v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : WittSubspaceNs304 => e (v r)) h
  simp only [tensor_liouville_eq_zero_of_inj_lem core_arithmetic_eq_lem_15176] at this
  omega
private lemma tensor_liouville_eq_of_inj_supp_lem (core_arithmetic_eq_lem_15176 : v.Injective) {e : WittSubspaceNs304} (hl : mvpolyPolySuppDef e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (injSumDef_4 v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (supp_le_lem_12 e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [tensor_liouville_eq_zero_of_inj_lem core_arithmetic_eq_lem_15176]
    omega
  · rw [inj_eq_zero_lem_6 _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end injSumDef_4

private lemma inj_supp_coeff_exists_lem_2 (s : SignType) (k : ℕ) : TensorLiouvilleNs192 i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : ConvexMeasureNs1494) :=
  fun P hP L => by
    rw [tensor_liouville_eq_lem_392 hP (supp_le_lem_18 _ le_rfl (Nat.lt_succ_self i)), coeff_eq_lem_284, mul_comm L, tensor_liouville_eq_lem_646, mul_comm]
    simp

theorem zmod_eq_of_measurable_lem {R : Type} [Fintype R] {v : R → ℕ} (core_arithmetic_eq_lem_15176 : v.Injective) {c : ℕ} (hD : 0 < D) (h : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      TensorLiouvilleNs192 i (∑ n, ∑ k, tensorLiouvilleDef_130 (injSumDef_4 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → WittSubspaceNs304 := fun n => injSumDef_4 v (D * c) fun r => n r with hex
  choose b hb using fun n => convex_measure_eq_lem_3700 (coeff_abs_le_of_finrank_lem h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := tensor_liouville_eq_of_inj_supp_lem core_arithmetic_eq_lem_15176 (witt_subspace_le_lem_564 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, tensorLiouvilleDef_130 (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : ConvexMeasureNs1494) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (tensor_liouville_eq_of_inj_lem_6 core_arithmetic_eq_lem_15176).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, supp_coeff_sum_mem_lem_46, tensorLiouvilleDef_130, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun n _ => TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun k _ => (TensorLiouvilleNs192.core_arithmetic_eq_lem_114 _).mul (inj_supp_coeff_exists_lem_2 _ _)

end
end PlacedTensorLiouville.PlaquetteModels
