module
public import Proofs.TensorLiouville.PlaquetteModelsIndicator

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : WittSubspaceNs304 → Prop} {a b w : ConvexMeasureNs1494} {ι : Type}

private lemma tensor_liouville_eq_lem_920 (e e' : WittSubspaceNs304) : witt_subspace_eq_lem_40 (e + e') = witt_subspace_eq_lem_40 e + witt_subspace_eq_lem_40 e' := by
  unfold witt_subspace_eq_lem_40; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma tensor_liouville_eq_zero_lem_22 (i : ℕ) (k : ℤ) : witt_subspace_eq_lem_40 (Finsupp.single i k) = k := by
  unfold witt_subspace_eq_lem_40; exact Finsupp.sum_single_index rfl
private lemma supp_sum_mem_lem_20 {e : WittSubspaceNs304} (h : ∀ j ∈ e.support, j < i) : witt_subspace_eq_lem_40 e = ∑ k ∈ range i, e k := by
  unfold witt_subspace_eq_lem_40; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma supp_sum_le_lem_4 {e : WittSubspaceNs304} {s : Finset ℕ} (h : e.support ⊆ s) : mvpolyPolySuppDef e = ∑ k ∈ s, (e k).natAbs := by
  unfold mvpolyPolySuppDef; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma supp_le_lem_54 (e e' : WittSubspaceNs304) : mvpolyPolySuppDef (e + e') ≤ mvpolyPolySuppDef e + mvpolyPolySuppDef e' := by
  rw [supp_sum_le_lem_4 Finsupp.support_add, supp_sum_le_lem_4 (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    supp_sum_le_lem_4 (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma tensor_liouville_le_lem_216 (i : ℕ) (k : ℤ) : mvpolyPolySuppDef (Finsupp.single i k) = k.natAbs := by
  unfold mvpolyPolySuppDef; exact Finsupp.sum_single_index rfl
private lemma supp_le_lem_12 (e : WittSubspaceNs304) (k : ℕ) : (e k).natAbs ≤ mvpolyPolySuppDef e := by
  rw [supp_sum_le_lem_4 (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma supp_coeff_sum_mem_lem_46 (z : ℤ) : (z : ConvexMeasureNs1494) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : WittSubspaceNs304) : ℝ := 2 ^ ((mvpolyPolySuppDef e : ℝ) / D)
private lemma tensor_liouville_le_lem_98 (D : ℕ) (e : WittSubspaceNs304) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma supp_coeff_abs_le_lem_4 (D : ℕ) (e e' : WittSubspaceNs304) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast supp_le_lem_54 e e'
private lemma coeff_abs_mem_of_supp_lem_2 {s : Finset WittSubspaceNs304} (h : w.coeff.support ⊆ s) :
    norm_integral_eq_of_measurable_lem D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold norm_integral_eq_of_measurable_lem; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma coeff_abs_le_lem_64 (e : WittSubspaceNs304) (z : ℤ) : norm_integral_eq_of_measurable_lem D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold norm_integral_eq_of_measurable_lem; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma supp_coeff_abs_le_lem_14 (e : WittSubspaceNs304) : |(w.coeff e : ℝ)| * wt D e ≤ norm_integral_eq_of_measurable_lem D w := by
  rw [coeff_abs_mem_of_supp_lem_2 (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (tensor_liouville_le_lem_98 D e))) (mem_insert_self e _)
private lemma supp_coeff_abs_le_lem_10 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ norm_integral_eq_of_measurable_lem D w := by
  rw [coeff_abs_mem_of_supp_lem_2 subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (tensor_liouville_le_lem_98 D e)

lemma convex_measure_eq_zero_lem_728 (D w) : 0 ≤ norm_integral_eq_of_measurable_lem D w := by
  rw [coeff_abs_mem_of_supp_lem_2 subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (tensor_liouville_le_lem_98 D e))
@[simp] lemma convex_measure_iff_lem_362 : norm_integral_eq_of_measurable_lem D 0 = 0 := by simp [norm_integral_eq_of_measurable_lem]
@[simp] lemma tensor_liouville_eq_lem_924 : norm_integral_eq_of_measurable_lem D 1 = 1 := by rw [AddMonoidAlgebra.one_def, coeff_abs_le_lem_64]; simp [wt, mvpolyPolySuppDef]
@[simp] lemma tensor_liouville_eq_lem_696 : norm_integral_eq_of_measurable_lem D (-w) = norm_integral_eq_of_measurable_lem D w := by
  unfold norm_integral_eq_of_measurable_lem; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma supp_coeff_le_of_mvpoly_poly_lem_110 : norm_integral_eq_of_measurable_lem D (a + b) ≤ norm_integral_eq_of_measurable_lem D a + norm_integral_eq_of_measurable_lem D b := by
  rw [coeff_abs_mem_of_supp_lem_2 (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    coeff_abs_mem_of_supp_lem_2 (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    coeff_abs_mem_of_supp_lem_2 (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (tensor_liouville_le_lem_98 D e))
lemma sum_prod_le_lem_34 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem D (f i) := by
  exact Finset.le_sum_of_subadditive (norm_integral_eq_of_measurable_lem D) convex_measure_iff_lem_362.le (fun _ _ => supp_coeff_le_of_mvpoly_poly_lem_110) s f
lemma card_le_of_matrix_lem_6 : norm_integral_eq_of_measurable_lem D (a * b) ≤ norm_integral_eq_of_measurable_lem D a * norm_integral_eq_of_measurable_lem D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (sum_prod_le_lem_34 _ _).trans ?_
  rw [coeff_abs_mem_of_supp_lem_2 (w := a) subset_rfl, coeff_abs_mem_of_supp_lem_2 (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (sum_prod_le_lem_34 _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, coeff_abs_le_lem_64, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (supp_coeff_abs_le_lem_4 D e e') (by positivity)
    _ = _ := by ring
lemma abs_prod_le_lem_24 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm_integral_eq_of_measurable_lem D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => norm_integral_eq_of_measurable_lem D x ≤ y) tensor_liouville_eq_lem_924.le (fun k x y h => ?_)
  exact card_le_of_matrix_lem_6.trans (mul_le_mul_of_nonneg_left h (convex_measure_eq_zero_lem_728 _ _))
lemma TensorLiouvilleNs178.abs_le_lem_2132 (h : TensorLiouvilleNs178 w) : norm_integral_eq_of_measurable_lem D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma convex_measure_le_lem_1518 (p : Prop) : norm_integral_eq_of_measurable_lem D (propIndicator p) ≤ 1 := (TensorLiouvilleNs178.propIndicator p).abs_le_lem_2132
lemma abs_le_lem_1234 {p : SignType × ℤ} (h : |p.2| ≤ D) : norm_integral_eq_of_measurable_lem D (mono i p) ≤ 2 := by
  unfold mono
  rw [coeff_abs_le_lem_64]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [tensor_liouville_le_lem_216]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (tensor_liouville_le_lem_98 _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma coeff_abs_le_lem_26 (e : WittSubspaceNs304) : norm_integral_eq_of_measurable_lem D (tensorLiouvilleDef_130 e) = 2 ^ ((mvpolyPolySuppDef e : ℝ) / D) := by unfold tensorLiouvilleDef_130; rw [coeff_abs_le_lem_64]; simp [wt]
lemma coeff_abs_le_of_finrank_lem {c : ℕ} (h : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c) (e : WittSubspaceNs304) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (tensor_liouville_le_lem_98 D e)).trans ((supp_coeff_abs_le_lem_14 e).trans h)
  exact_mod_cast h2
lemma witt_subspace_le_lem_564 {c : ℕ} (hD : 0 < D) (h : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c) {e : WittSubspaceNs304} (he : e ∈ w.coeff.support) : mvpolyPolySuppDef e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (tensor_liouville_le_lem_98 D e)) h1).trans ((supp_coeff_abs_le_lem_14 e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (mvpolyPolySuppDef e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma tensor_liouville_prop_of_supp_lem {e : WittSubspaceNs304} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    WittSubspaceNs1200 lo hi (AddMonoidAlgebra.single e z) := by
  intro e' matrix_linear_eq_zero_lem_1192
  rw [AddMonoidAlgebra.coeff_single] at matrix_linear_eq_zero_lem_1192
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset matrix_linear_eq_zero_lem_1192)]
  exact h
lemma WittSubspaceNs1200.mono (h : WittSubspaceNs1200 lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : WittSubspaceNs1200 lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma WittSubspaceNs1200.mvpoly_poly_eq_lem_20 : WittSubspaceNs1200 lo hi 0 := by intro e he; simp at he
lemma WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (z : ℤ) : WittSubspaceNs1200 lo hi (z : ConvexMeasureNs1494) := by rw [supp_coeff_sum_mem_lem_46]; exact tensor_liouville_prop_of_supp_lem z (by simp)
lemma TensorLiouvilleNs178.tensor_liouville_eq_lem (h : TensorLiouvilleNs178 w) : WittSubspaceNs1200 lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact WittSubspaceNs1200.combinatorics_graph_eq_lem_22 _
lemma WittSubspaceNs1200.add (h : WittSubspaceNs1200 lo hi a) (h' : WittSubspaceNs1200 lo hi b) : WittSubspaceNs1200 lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma WittSubspaceNs1200.mul (h : WittSubspaceNs1200 lo hi a) (h' : WittSubspaceNs1200 lo hi b) : WittSubspaceNs1200 lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma WittSubspaceNs1200.core_arithmetic_prop_lem_8 {s : Finset ι} {f : ι → ConvexMeasureNs1494} (h : ∀ i ∈ s, WittSubspaceNs1200 lo hi (f i)) : WittSubspaceNs1200 lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (WittSubspaceNs1200 lo hi) (fun _ _ => WittSubspaceNs1200.add) WittSubspaceNs1200.mvpoly_poly_eq_lem_20 h
lemma WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem {s : Finset ι} {f : ι → ConvexMeasureNs1494} (h : ∀ i ∈ s, WittSubspaceNs1200 lo hi (f i)) : WittSubspaceNs1200 lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (WittSubspaceNs1200 lo hi) (fun _ _ => WittSubspaceNs1200.mul) (by simpa using WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (lo := lo) (hi := hi) 1) h
lemma supp_le_lem_18 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : WittSubspaceNs1200 lo hi (mono i p) := by
  unfold mono; exact tensor_liouville_prop_of_supp_lem _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma tensor_liouville_eq_zero_of_supp_lem {e : WittSubspaceNs304} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : WittSubspaceNs1200 lo hi (tensorLiouvilleDef_130 e) := tensor_liouville_prop_of_supp_lem 1 h

private lemma supp_coeff_sum_mem_lem_30 :
    coeffDef_46 P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-witt_subspace_eq_lem_40 e) else 0 := rfl
lemma coeff_sum_lt_lem_6 : coeffDef_46 P (a + b) = coeffDef_46 P a + coeffDef_46 P b := by
  unfold coeffDef_46; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma sum_mem_lem_56 (s : Finset ι) (f : ι → ConvexMeasureNs1494) : coeffDef_46 P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffDef_46 P (f i) := by
  exact map_sum (AddMonoidHom.mk' (coeffDef_46 P) fun _ _ => coeff_sum_lt_lem_6) f s
lemma tensor_liouville_eq_lem_646 (z : ℤ) : coeffDef_46 P ((z : ConvexMeasureNs1494) * w) = z * coeffDef_46 P w := by
  have := map_zsmul (AddMonoidHom.mk' (coeffDef_46 P) fun _ _ => coeff_sum_lt_lem_6) z w
  simpa [zsmul_eq_mul] using this
lemma tensor_liouville_eq_lem_390 (e : WittSubspaceNs304) (z : ℤ) :
    coeffDef_46 P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-witt_subspace_eq_lem_40 e) else 0 := by
  unfold coeffDef_46; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma tensor_liouville_eq_of_supp_coeff_lem (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    coeffDef_46 P (a * b) = coeffDef_46 P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, sum_mem_lem_56, tensor_liouville_eq_lem_390, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' matrix_linear_eq_zero_lem_1192 => ?_
  rw [hP e e' matrix_linear_eq_zero_lem_1192, tensor_liouville_eq_lem_920, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma matrix_linear_prop_lem_644 : ev (a * b) = ev a * ev b := tensor_liouville_eq_of_supp_coeff_lem (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma coeff_eq_lem_284 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [tensor_liouville_eq_lem_390, tensor_liouville_eq_zero_lem_22, ite_eq_left trivial]
lemma tensor_liouville_iff_lem_74 (z : ℤ) : ev (z : ConvexMeasureNs1494) = z := by rw [supp_coeff_sum_mem_lem_46]; unfold ev; rw [tensor_liouville_eq_lem_390]; simp [witt_subspace_eq_lem_40]
lemma tensor_liouville_eq_lem_392 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : WittSubspaceNs1200 i (i + 1) b) :
    coeffDef_46 P (a * b) = coeffDef_46 P a * ev b := by
  refine tensor_liouville_eq_of_supp_coeff_lem fun e e' matrix_linear_eq_zero_lem_1192 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' matrix_linear_eq_zero_lem_1192 j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma sum_iff_lem_58 (h : j ≤ i) (e : WittSubspaceNs304) (k : ℤ) : IsSumLePred60 H j (e + Finsupp.single i k) ↔ IsSumLePred60 H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold IsSumLePred60
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma tensor_liouville_iff_of_supp_coeff_lem (h : WittSubspaceNs1200 0 (i + 1) w) {e : WittSubspaceNs304} (he : e ∈ w.coeff.support) :
    IsSumLePred60 H (i + 1) e ↔ IsSumLePred60 H i e ∧ 0 < witt_subspace_eq_lem_40 e ∧ witt_subspace_eq_lem_40 e ≤ H i := by
  have ht := supp_sum_mem_lem_20 (i := i + 1) fun j hj => (h e he j hj).2
  unfold IsSumLePred60
  rw [Nat.forall_lt_succ_right, ht]
private lemma tensor_liouville_le_of_supp_coeff_lem (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) {e : WittSubspaceNs304} (he : e ∈ w.coeff.support)
    (hw : IsSumLePred60 H i e) : 0 < witt_subspace_eq_lem_40 e ∧ witt_subspace_eq_lem_40 e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((tensor_liouville_iff_of_supp_coeff_lem (H := H) h he).1 hw).2

private lemma tensor_liouville_eq_of_supp_coeff_lem_2 {Q : WittSubspaceNs304 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : coeffDef_46 P w = coeffDef_46 Q w := by
  rw [supp_coeff_sum_mem_lem_30, supp_coeff_sum_mem_lem_30]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma tensor_liouville_eq_lem_522 (Q : WittSubspaceNs304 → Prop) :
    coeffDef_46 P w = coeffDef_46 (fun e => P e ∧ Q e) w + coeffDef_46 (fun e => P e ∧ ¬ Q e) w := by
  simp only [supp_coeff_sum_mem_lem_30, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma supp_coeff_sum_mem_lem_10 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → witt_subspace_eq_lem_40 e ≤ k) : IsTensorLiouvilleExistsPred12 (-k) (coeffDef_46 P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - witt_subspace_eq_lem_40 e).toNat else 0, ?_⟩
  rw [supp_coeff_sum_mem_lem_30, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - witt_subspace_eq_lem_40 e).toNat) = (2 : ℚ) ^ (k - witt_subspace_eq_lem_40 e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - witt_subspace_eq_lem_40 e) = -witt_subspace_eq_lem_40 e by ring]
  · simp
private lemma abs_le_of_supp_coeff_lem {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ witt_subspace_eq_lem_40 e) :
    (|coeffDef_46 P w| : ℝ) ≤ norm_integral_eq_of_measurable_lem D w / 2 ^ k := by
  have h1 : |coeffDef_46 P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [supp_coeff_sum_mem_lem_30, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-witt_subspace_eq_lem_40 e) : (0 : ℚ) < 2 ^ (-witt_subspace_eq_lem_40 e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right supp_coeff_abs_le_lem_10 (by positivity))

lemma abs_le_lem_2210 (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) : (|abs_le_lem_984 H i w| : ℝ) ≤ norm_integral_eq_of_measurable_lem D w := by
  have := abs_le_of_supp_coeff_lem (D := D) (P := IsSumLePred60 H i) (w := w) (k := 0) fun e he hw => (tensor_liouville_le_of_supp_coeff_lem hi h he hw).1.le
  unfold abs_le_lem_984
  simpa using this
lemma tensor_liouville_le_lem_62 (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) : IsTensorLiouvilleExistsPred12 (-(H (i - 1) : ℤ)) (abs_le_lem_984 H i w) := by
  exact supp_coeff_sum_mem_lem_10 fun e he hw => (tensor_liouville_le_of_supp_coeff_lem hi h he hw).2
lemma tensor_liouville_eq_lem_582 (hi : 1 ≤ i) (h : WittSubspaceNs1200 0 i w) (hH : H (i - 1) ≤ H i) : abs_le_lem_984 H (i + 1) w = abs_le_lem_984 H i w := by
  unfold abs_le_lem_984
  refine tensor_liouville_eq_of_supp_coeff_lem_2 fun e he => ?_
  rw [tensor_liouville_iff_of_supp_coeff_lem (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := tensor_liouville_le_of_supp_coeff_lem hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma tensor_liouville_eq_lem_246 (h : 0 < H 0) (z : ℤ) :
    abs_le_lem_984 H 1 (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) * (z : ConvexMeasureNs1494)) = z / 2 ^ H 0 := by
  unfold abs_le_lem_984 tensorLiouvilleDef_130
  rw [mul_comm, tensor_liouville_eq_lem_646, tensor_liouville_eq_lem_390, tensor_liouville_eq_zero_lem_22, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma TensorLiouvilleNs68.core_arithmetic_eq_lem_114 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : TensorLiouvilleNs68 ε a a := ⟨0, by simpa using h⟩
lemma TensorLiouvilleNs68.trans {ε ε' a b c : ℚ} (h : TensorLiouvilleNs68 ε a b) (h' : TensorLiouvilleNs68 ε' b c) : TensorLiouvilleNs68 (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma TensorLiouvilleNs68.mono {ε ε' a b : ℚ} (h : TensorLiouvilleNs68 ε a b) (h' : ε ≤ ε') : TensorLiouvilleNs68 ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma TensorLiouvilleNs68.core_arithmetic_eq_lem_238 {ε a b : ℚ} (h : TensorLiouvilleNs68 ε a b) (c : ℚ) : TensorLiouvilleNs68 ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : WittSubspaceNs1200 0 (i + 1) w) (hn : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    TensorLiouvilleNs68 (1 / 2 ^ s) (abs_le_lem_984 H i w) (abs_le_lem_984 H (i + 1) w) := by
  have e1 := tensor_liouville_eq_lem_522 (P := IsSumLePred60 H i) (w := w) (fun e => witt_subspace_eq_lem_40 e ≤ 0)
  have e2 := tensor_liouville_eq_lem_522 (P := fun e => IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) (w := w) (fun e => witt_subspace_eq_lem_40 e ≤ H i)
  have matrix_linear_eq_lem_9940 : coeffDef_46 (fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ witt_subspace_eq_lem_40 e ≤ H i) w = abs_le_lem_984 H (i + 1) w := by
    unfold abs_le_lem_984
    refine tensor_liouville_eq_of_supp_coeff_lem_2 fun e he => ?_
    rw [tensor_liouville_iff_of_supp_coeff_lem h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := supp_coeff_sum_mem_lem_10 (P := fun e => IsSumLePred60 H i e ∧ witt_subspace_eq_lem_40 e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := abs_le_of_supp_coeff_lem (D := D) (P := fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ ¬ witt_subspace_eq_lem_40 e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : abs_le_lem_984 H i w - abs_le_lem_984 H (i + 1) w - z =
      coeffDef_46 (fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ ¬ witt_subspace_eq_lem_40 e ≤ H i) w := by
    rw [show abs_le_lem_984 H i w = coeffDef_46 (IsSumLePred60 H i) w from rfl, e1, e2, matrix_linear_eq_lem_9940, hz]; ring
  rw [key]
  have h3 : (|coeffDef_46 (fun e => (IsSumLePred60 H i e ∧ ¬ witt_subspace_eq_lem_40 e ≤ 0) ∧ ¬ witt_subspace_eq_lem_40 e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma TensorLiouvilleNs192.core_arithmetic_eq_lem_114 (w : ConvexMeasureNs1494) : TensorLiouvilleNs192 i w w := fun _ _ _ => rfl
lemma TensorLiouvilleNs192.mul {a' b' : ConvexMeasureNs1494} (h : TensorLiouvilleNs192 i a' a) (h' : TensorLiouvilleNs192 i b' b) : TensorLiouvilleNs192 i (a' * b') (a * b) := by
  intro P hP L
  calc coeffDef_46 P (L * (a' * b')) = coeffDef_46 P ((L * b') * a') := by congr 1; ring
    _ = coeffDef_46 P ((L * b') * a) := h P hP _
    _ = coeffDef_46 P ((L * a) * b') := by congr 1; ring
    _ = coeffDef_46 P ((L * a) * b) := h' P hP _
    _ = coeffDef_46 P (L * (a * b)) := by congr 1; ring
lemma TensorLiouvilleNs192.core_arithmetic_prop_lem_8 {s : Finset ι} {f f' : ι → ConvexMeasureNs1494} (h : ∀ k ∈ s, TensorLiouvilleNs192 i (f' k) (f k)) :
    TensorLiouvilleNs192 i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, sum_mem_lem_56, sum_mem_lem_56]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma TensorLiouvilleNs192.sum_prod_mem_of_mvpoly_poly_lem {s : Finset ι} {f f' : ι → ConvexMeasureNs1494} (h : ∀ k ∈ s, TensorLiouvilleNs192 i (f' k) (f k)) :
    TensorLiouvilleNs192 i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact TensorLiouvilleNs192.core_arithmetic_eq_lem_114 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma TensorLiouvilleNs192.abs_le_lem_984 {a' : ConvexMeasureNs1494} (h : TensorLiouvilleNs192 i a' a) (L : ConvexMeasureNs1494) : abs_le_lem_984 H i (L * a') = abs_le_lem_984 H i (L * a) := by
  exact h (IsSumLePred60 H i) (fun e k => sum_iff_lem_58 le_rfl e k) L
private lemma tensor_liouville_lt_of_abs_sum_lem : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  intro c
  induction c with
  | zero => intro n hn; exact ⟨Fin.elim0, by simp at hn; simp [hn]⟩
  | succ c ih =>
    intro n hn
    obtain ⟨b, hb⟩ := ih (n := n / 2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cons (α := fun _ => SignType) (if n % 2 = 1 then 1 else 0) b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
    have : ∑ k : Fin c, (b k : ℤ) * (2 ^ k.1 * 2) = 2 * ∑ k : Fin c, (b k : ℤ) * 2 ^ k.1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, ← hb]
    split_ifs with h2 <;> simp only [SignType.coe_one, SignType.coe_zero] <;> omega
lemma convex_measure_eq_lem_3700 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := tensor_liouville_lt_of_abs_sum_lem (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def injSumDef_4 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : WittSubspaceNs304 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section injSumDef_4
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma tensor_liouville_eq_zero_of_inj_lem (core_arithmetic_eq_lem_15176 : v.Injective) (n : R → ℕ) (r : R) : injSumDef_4 v d n (v r) = (n r : ℤ) - d := by
  simp [injSumDef_4, Finsupp.single_apply, core_arithmetic_eq_lem_15176.eq_iff]
private lemma inj_eq_zero_lem_6 (n : R → ℕ) (hj : j ∉ Set.range v) : injSumDef_4 v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [injSumDef_4, hj]
private lemma tensor_liouville_eq_of_inj_lem_6 (core_arithmetic_eq_lem_15176 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => injSumDef_4 v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : WittSubspaceNs304 => e (v r)) hnn
  simp only [tensor_liouville_eq_zero_of_inj_lem core_arithmetic_eq_lem_15176] at this
  exact Fin.ext (by omega)
private lemma tensor_liouville_eq_of_inj_supp_lem (core_arithmetic_eq_lem_15176 : v.Injective) {e : WittSubspaceNs304} (hl : mvpolyPolySuppDef e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (injSumDef_4 v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := supp_le_lem_12 e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [tensor_liouville_eq_zero_of_inj_lem core_arithmetic_eq_lem_15176]
      have := supp_le_lem_12 e (v r)
      dsimp only
      omega
    · rw [inj_eq_zero_lem_6 _ hj]
      by_contra coeff_ne_zero_of_val_lem
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm coeff_ne_zero_of_val_lem)))
end injSumDef_4

private lemma inj_supp_coeff_exists_lem_2 (s : SignType) (k : ℕ) : TensorLiouvilleNs192 i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : ConvexMeasureNs1494) := by
  intro P hP L
  rw [tensor_liouville_eq_lem_392 hP (supp_le_lem_18 _ le_rfl (Nat.lt_succ_self i)), tensor_liouville_eq_lem_392 hP (WittSubspaceNs1200.combinatorics_graph_eq_lem_22 _), coeff_eq_lem_284,
    tensor_liouville_iff_lem_74]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem zmod_eq_of_measurable_lem {R : Type} [Fintype R] {v : R → ℕ} (core_arithmetic_eq_lem_15176 : v.Injective) {c : ℕ} (hD : 0 < D) (h : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      TensorLiouvilleNs192 i (∑ n, ∑ k, tensorLiouvilleDef_130 (injSumDef_4 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (injSumDef_4 v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => convex_measure_eq_lem_3700 (coeff_abs_le_of_finrank_lem h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (injSumDef_4 v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := tensor_liouville_eq_of_inj_supp_lem core_arithmetic_eq_lem_15176 (d := D * c) (witt_subspace_le_lem_564 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, tensorLiouvilleDef_130 (injSumDef_4 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : ConvexMeasureNs1494)
      = AddMonoidAlgebra.single (injSumDef_4 v (D * c) fun r => n r) (w.coeff (injSumDef_4 v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, supp_coeff_sum_mem_lem_46, tensorLiouvilleDef_130, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, tensorLiouvilleDef_130 (injSumDef_4 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : ConvexMeasureNs1494) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (injSumDef_4 v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => tensor_liouville_eq_of_inj_lem_6 core_arithmetic_eq_lem_15176 hnn
  conv_rhs => rw [hw']
  exact TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun n _ => TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun k _ => (TensorLiouvilleNs192.core_arithmetic_eq_lem_114 _).mul (inj_supp_coeff_exists_lem_2 _ _)

end
end PlacedTensorLiouville.PlaquetteModels
