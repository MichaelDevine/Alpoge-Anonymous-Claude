module

public import Proofs.Finset.FinsetSumProd6

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : aux_sym_2678 → Prop} {a b w : aux_sym_7418} {ι : Type}

private lemma aux_eq_lem_15906 (e e' : aux_sym_2678) : aux_decl_350 (e + e') = aux_decl_350 e + aux_decl_350 e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma finsupp_eq_lem_39 (i : ℕ) (k : ℤ) : aux_decl_350 (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma aux_eq_zero_lem_1874 : aux_decl_350 0 = 0 := rfl
private lemma sum_eq_lem_227 {e : aux_sym_2678} (h : ∀ j ∈ e.support, j < i) : aux_decl_350 e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma sum_eq_of_finset_lem_89 {e : aux_sym_2678} {s : Finset ℕ} (h : e.support ⊆ s) : aux_sym_272 e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma aux_le_lem_10067 (e e' : aux_sym_2678) : aux_sym_272 (e + e') ≤ aux_sym_272 e + aux_sym_272 e' := by
  rw [sum_eq_of_finset_lem_89 (Finsupp.support_add (g₁ := e) (g₂ := e')), sum_eq_of_finset_lem_89 (e := e) subset_union_left,
    sum_eq_of_finset_lem_89 (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma finsupp_eq_lem_133 (i : ℕ) (k : ℤ) : aux_sym_272 (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma aux_le_lem_2996 (e : aux_sym_2678) (k : ℕ) : (e k).natAbs ≤ aux_sym_272 e := by
  rw [sum_eq_of_finset_lem_89 (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma aux_eq_lem_13147 (z : ℤ) : (z : aux_sym_7418) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma sum_eq_lem_846 (w : aux_sym_7418) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : aux_sym_2678) : ℝ := 2 ^ ((aux_sym_272 e : ℝ) / D)
private lemma aux_le_lem_3235 (D : ℕ) (e : aux_sym_2678) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma aux_le_lem_7761 (D : ℕ) (e : aux_sym_2678) : 0 ≤ wt D e := zero_le_one.trans (aux_le_lem_3235 D e)
private lemma aux_le_lem_3022 (D : ℕ) (e e' : aux_sym_2678) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast aux_le_lem_10067 e e'
private lemma coeff_sum_eq_of_finset_lem_7 {s : Finset aux_sym_2678} (h : w.coeff.support ⊆ s) :
    aux_sym_2804 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma aux_eq_lem_15233 (e : aux_sym_2678) (z : ℤ) : aux_sym_2804 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [aux_sym_2804, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma coeff_le_lem_48 (e : aux_sym_2678) : |(w.coeff e : ℝ)| * wt D e ≤ aux_sym_2804 D w := by
  rw [coeff_sum_eq_of_finset_lem_7 (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (aux_le_lem_7761 D e)) (mem_insert_self _ _)
private lemma coeff_sum_le_lem_10 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ aux_sym_2804 D w := by
  rw [coeff_sum_eq_of_finset_lem_7 Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (aux_le_lem_3235 D e)

lemma aux_sym_6881 (D w) : 0 ≤ aux_sym_2804 D w :=
  (mul_nonneg (abs_nonneg _) (aux_le_lem_7761 D 0)).trans (coeff_le_lem_48 (w := w) 0)
@[simp] lemma aux_eq_zero_lem_2150 : aux_sym_2804 D 0 = 0 := by simp [aux_sym_2804]
@[simp] lemma aux_eq_lem_15970 : aux_sym_2804 D 1 = 1 := by simp [AddMonoidAlgebra.one_def, aux_eq_lem_15233, wt, aux_sym_272]
@[simp] lemma aux_eq_lem_11778 : aux_sym_2804 D (-w) = aux_sym_2804 D w := by
  rw [coeff_sum_eq_of_finset_lem_7 (w := -w) (s := w.coeff.support) (by simp), coeff_sum_eq_of_finset_lem_7 (w := w) Subset.rfl]
  simp
lemma aux_le_lem_10537 : aux_sym_2804 D (a + b) ≤ aux_sym_2804 D a + aux_sym_2804 D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [coeff_sum_eq_of_finset_lem_7 h, coeff_sum_eq_of_finset_lem_7 (w := a) subset_union_left, coeff_sum_eq_of_finset_lem_7 (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (aux_le_lem_7761 D e)
private lemma sum_le_of_finset_lem_54 (s : Finset ι) (f : ι → aux_sym_7418) : aux_sym_2804 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_2804 D (f i) :=
  Finset.le_sum_of_subadditive (aux_sym_2804 D) aux_eq_zero_lem_2150.le (fun _ _ => aux_le_lem_10537) s f
lemma aux_le_lem_1846 : aux_sym_2804 D (a * b) ≤ aux_sym_2804 D a * aux_sym_2804 D b := by
  conv_lhs => rw [sum_eq_lem_846 a, sum_eq_lem_846 b, sum_mul_sum]
  rw [coeff_sum_eq_of_finset_lem_7 (w := a) Subset.rfl, coeff_sum_eq_of_finset_lem_7 (w := b) Subset.rfl, sum_mul_sum]
  refine (sum_le_of_finset_lem_54 _ _).trans (sum_le_sum fun e _ => (sum_le_of_finset_lem_54 _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, aux_eq_lem_15233, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (aux_le_lem_3022 D e e') (by positivity)
lemma sum_le_of_finset_lem_74 (s : Finset ι) (f : ι → aux_sym_7418) : aux_sym_2804 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_2804 D (f i) := sum_le_of_finset_lem_54 s f
lemma prod_le_of_finset_lem_17 (s : Finset ι) (f : ι → aux_sym_7418) : aux_sym_2804 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_sym_2804 D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact aux_le_lem_1846.trans (mul_le_mul_of_nonneg_left ih (aux_sym_6881 _ _))
lemma AuxNs5954.aux_sym_9458 (h : AuxNs5954 w) : aux_sym_2804 D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma aux_le_lem_3759 (p : Prop) : aux_sym_2804 D (aux_sym_294 p) ≤ 1 := (AuxNs5954.aux_sym_294 p).aux_sym_9458
lemma aux_lem_17029 {p : SignType × ℤ} (h : |p.2| ≤ D) : aux_sym_2804 D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [finsupp_eq_lem_133, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, aux_eq_lem_15233]
  exact (mul_le_of_le_one_left (aux_le_lem_7761 _ _) h1).trans h2
lemma aux_eq_lem_7503 (e : aux_sym_2678) : aux_sym_2804 D (aux_sym_6377 e) = 2 ^ ((aux_sym_272 e : ℝ) / D) := by simp [aux_sym_6377, aux_eq_lem_15233, wt]
lemma aux_le_lem_10105 {c : ℕ} (h : aux_sym_2804 D w ≤ 2 ^ c) (e : aux_sym_2678) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (aux_le_lem_3235 D e)).trans (coeff_le_lem_48 (w := w) e)).trans h
  exact_mod_cast this
lemma aux_sym_4947 {c : ℕ} (hD : 0 < D) (h : aux_sym_2804 D w ≤ 2 ^ c) {e : aux_sym_2678} (he : e ∈ w.coeff.support) : aux_sym_272 e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (aux_le_lem_7761 D e) h1).trans (coeff_le_lem_48 e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma aux_lem_19368 {e : aux_sym_2678} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    AuxNs6840 lo hi (AddMonoidAlgebra.single e z) := fun e' aux_sym_7719 => by
  rw [AddMonoidAlgebra.coeff_single] at aux_sym_7719
  rwa [mem_singleton.1 (Finsupp.support_single_subset aux_sym_7719)]
lemma AuxNs6840.mono (h : AuxNs6840 lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : AuxNs6840 lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma AuxNs6840.aux_sym_256 : AuxNs6840 lo hi 0 := fun e he => by simp at he
lemma AuxNs6840.aux_lem_279 (z : ℤ) : AuxNs6840 lo hi (z : aux_sym_7418) := aux_eq_lem_13147 z ▸ aux_lem_19368 z (by simp)
lemma AuxNs5954.aux_sym_2 (h : AuxNs5954 w) : AuxNs6840 lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact AuxNs6840.aux_lem_279 _
lemma AuxNs6840.add (h : AuxNs6840 lo hi a) (h' : AuxNs6840 lo hi b) : AuxNs6840 lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma AuxNs6840.mul (h : AuxNs6840 lo hi a) (h' : AuxNs6840 lo hi b) : AuxNs6840 lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma AuxNs6840.aux_sym_39 {s : Finset ι} {f : ι → aux_sym_7418} (h : ∀ i ∈ s, AuxNs6840 lo hi (f i)) : AuxNs6840 lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => AuxNs6840.add) AuxNs6840.aux_sym_256 h
lemma AuxNs6840.aux_decl_100 {s : Finset ι} {f : ι → aux_sym_7418} (h : ∀ i ∈ s, AuxNs6840 lo hi (f i)) : AuxNs6840 lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => AuxNs6840.mul) AuxNs5954.aux_sym_62.aux_sym_2 h
lemma aux_lem_16100 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : AuxNs6840 lo hi (mono i p) :=
  aux_lem_19368 _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma aux_lem_16470 {e : aux_sym_2678} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : AuxNs6840 lo hi (aux_sym_6377 e) := aux_lem_19368 1 h

private lemma aux_eq_zero_lem_493 : coeffSumDef_4 P 0 = 0 := by simp [coeffSumDef_4]
private lemma coeff_sum_eq_lem_23 :
    coeffSumDef_4 P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-aux_decl_350 e) else 0 := rfl
lemma aux_eq_lem_3702 : coeffSumDef_4 P (a + b) = coeffSumDef_4 P a + coeffSumDef_4 P b := by
  unfold coeffSumDef_4
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma sum_eq_of_finset_lem_5 (s : Finset ι) (f : ι → aux_sym_7418) : coeffSumDef_4 P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffSumDef_4 P (f i) :=
  map_sum (⟨⟨coeffSumDef_4 P, aux_eq_zero_lem_493⟩, fun _ _ => aux_eq_lem_3702⟩ : aux_sym_7418 →+ ℚ) f s
lemma aux_eq_lem_10957 (z : ℤ) : coeffSumDef_4 P ((z : aux_sym_7418) * w) = z * coeffSumDef_4 P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨coeffSumDef_4 P, aux_eq_zero_lem_493⟩, fun _ _ => aux_eq_lem_3702⟩ : aux_sym_7418 →+ ℚ) z w
lemma aux_eq_lem_6769 (e : aux_sym_2678) (z : ℤ) :
    coeffSumDef_4 P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-aux_decl_350 e) else 0 := by
  rw [coeffSumDef_4, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma eq_of_coeff_lem_7 (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    coeffSumDef_4 P (a * b) = coeffSumDef_4 P a * ev b := by
  conv_lhs => rw [sum_eq_lem_846 a, sum_eq_lem_846 b, sum_mul_sum]
  rw [coeff_sum_eq_lem_23 (w := a), ev, coeff_sum_eq_lem_23 (w := b), sum_mul_sum, sum_eq_of_finset_lem_5]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_of_finset_lem_5]
  refine sum_congr rfl fun e' aux_sym_7719 => ?_
  rw [AddMonoidAlgebra.single_mul_single, aux_eq_lem_6769, ite_eq_left trivial, if_congr (hP e e' aux_sym_7719) rfl rfl]
  split_ifs
  · rw [aux_eq_lem_15906, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma aux_sym_3137 : ev (a * b) = ev a * ev b := eq_of_coeff_lem_7 fun _ _ _ => Iff.rfl
lemma aux_lem_9123 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, aux_eq_lem_6769, ite_eq_left trivial, finsupp_eq_lem_39]
lemma aux_eq_lem_15197 (z : ℤ) : ev (z : aux_sym_7418) = z := by
  simp [ev, aux_eq_lem_13147, aux_eq_lem_6769, aux_eq_zero_lem_1874]
lemma eq_of_finsupp_lem_3 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : AuxNs6840 i (i + 1) b) :
    coeffSumDef_4 P (a * b) = coeffSumDef_4 P a * ev b := by
  refine eq_of_coeff_lem_7 fun e e' aux_sym_7719 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' aux_sym_7719 j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma finsupp_iff_lem_9 (h : j ≤ i) (e : aux_sym_2678) (k : ℤ) : auxDef_7234 H j (e + Finsupp.single i k) ↔ auxDef_7234 H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma sum_iff_lem_3 {e : aux_sym_2678} :
    auxDef_7234 H (i + 1) e ↔ auxDef_7234 H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [auxDef_7234, Nat.forall_lt_succ_right]
private lemma iff_of_coeff_lem (h : AuxNs6840 0 (i + 1) w) {e : aux_sym_2678} (he : e ∈ w.coeff.support) :
    auxDef_7234 H (i + 1) e ↔ auxDef_7234 H i e ∧ 0 < aux_decl_350 e ∧ aux_decl_350 e ≤ H i := by
  rw [sum_iff_lem_3, sum_eq_lem_227 fun j hj => (h e he j hj).2]
private lemma le_of_coeff_lem_4 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) {e : aux_sym_2678} (he : e ∈ w.coeff.support)
    (hw : auxDef_7234 H i e) : 0 < aux_decl_350 e ∧ aux_decl_350 e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((iff_of_coeff_lem h he).1 hw).2

private lemma eq_of_coeff_lem_17 {Q : aux_sym_2678 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : coeffSumDef_4 P w = coeffSumDef_4 Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma aux_eq_lem_8928 (Q : aux_sym_2678 → Prop) :
    coeffSumDef_4 P w = coeffSumDef_4 (fun e => P e ∧ Q e) w + coeffSumDef_4 (fun e => P e ∧ ¬ Q e) w := by
  simp only [coeff_sum_eq_lem_23, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma of_coeff_lem_5 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → aux_decl_350 e ≤ k) : auxDef_2583 (-k) (coeffSumDef_4 P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - aux_decl_350 e).toNat else 0, ?_⟩
  rw [coeff_sum_eq_lem_23, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma le_of_coeff_lem_12 {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ aux_decl_350 e) :
    (|coeffSumDef_4 P w| : ℝ) ≤ aux_sym_2804 D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right coeff_sum_le_lem_10 (by positivity))
  rw [coeff_sum_eq_lem_23, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma aux_le_lem_9603 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) : (|aux_sym_4773 H i w| : ℝ) ≤ aux_sym_2804 D w := by
  simpa [aux_sym_4773] using le_of_coeff_lem_12 (D := D) (k := 0) fun e he hw => (le_of_coeff_lem_4 (H := H) hi h he hw).1.le
lemma aux_lem_5633 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) : auxDef_2583 (-(H (i - 1) : ℤ)) (aux_sym_4773 H i w) :=
  of_coeff_lem_5 fun _ he hw => (le_of_coeff_lem_4 hi h he hw).2
lemma aux_eq_lem_9889 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) (hH : H (i - 1) ≤ H i) : aux_sym_4773 H (i + 1) w = aux_sym_4773 H i w := by
  refine eq_of_coeff_lem_17 fun e he => ?_
  rw [iff_of_coeff_lem (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := le_of_coeff_lem_4 hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma finsupp_eq_lem_41 (h : 0 < H 0) (z : ℤ) :
    aux_sym_4773 H 1 (aux_sym_6377 (Finsupp.single 0 (H 0)) * (z : aux_sym_7418)) = z / 2 ^ H 0 := by
  have hw : auxDef_7234 H 1 (Finsupp.single 0 (H 0)) := by simpa [auxDef_7234] using h
  rw [aux_sym_4773, mul_comm, aux_eq_lem_10957, aux_sym_6377, aux_eq_lem_6769, ite_eq_left hw, finsupp_eq_lem_39]
  simp [div_eq_mul_inv]

lemma AuxNs1940.aux_sym_169 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : AuxNs1940 ε a a := ⟨0, by simpa using h⟩
lemma AuxNs1940.trans {ε ε' a b c : ℚ} (h : AuxNs1940 ε a b) (h' : AuxNs1940 ε' b c) : AuxNs1940 (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma AuxNs1940.mono {ε ε' a b : ℚ} (h : AuxNs1940 ε a b) (h' : ε ≤ ε') : AuxNs1940 ε' a b := h.imp fun _ k => k.trans h'
lemma AuxNs1940.aux_lem_506 {ε a b : ℚ} (h : AuxNs1940 ε a b) (c : ℚ) : AuxNs1940 ε (a + c) (b + c) := by
  simpa only [AuxNs1940, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : AuxNs6840 0 (i + 1) w) (hn : aux_sym_2804 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    AuxNs1940 (1 / 2 ^ s) (aux_sym_4773 H i w) (aux_sym_4773 H (i + 1) w) := by
  obtain ⟨z, hz⟩ : auxDef_2583 (-0) (coeffSumDef_4 (fun e => auxDef_7234 H i e ∧ aux_decl_350 e ≤ 0) w) := of_coeff_lem_5 fun _ _ h => h.2
  have h_step_41736 := le_of_coeff_lem_12 (D := D) (w := w) (k := c + s)
    (P := fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ ¬ aux_decl_350 e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : aux_sym_4773 H (i + 1) w = coeffSumDef_4 (fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ aux_decl_350 e ≤ H i) w :=
    eq_of_coeff_lem_17 fun e he => by rw [iff_of_coeff_lem h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, aux_sym_4773, aux_eq_lem_8928 fun e => aux_decl_350 e ≤ 0, hz,
    aux_eq_lem_8928 (P := fun e => auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) fun e => aux_decl_350 e ≤ H i]
  have hle : aux_sym_2804 D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |coeffSumDef_4 (fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ ¬ aux_decl_350 e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h_step_41736.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma AuxNs6329.aux_sym_169 (w : aux_sym_7418) : AuxNs6329 i w w := fun _ _ _ => rfl
lemma AuxNs6329.mul {a' b' : aux_sym_7418} (h : AuxNs6329 i a' a) (h' : AuxNs6329 i b' b) : AuxNs6329 i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma AuxNs6329.aux_sym_39 {s : Finset ι} {f f' : ι → aux_sym_7418} (h : ∀ k ∈ s, AuxNs6329 i (f' k) (f k)) :
    AuxNs6329 i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, sum_eq_of_finset_lem_5, sum_eq_of_finset_lem_5]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma AuxNs6329.aux_decl_100 {s : Finset ι} {f f' : ι → aux_sym_7418} (h : ∀ k ∈ s, AuxNs6329 i (f' k) (f k)) :
    AuxNs6329 i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact AuxNs6329.aux_sym_169 _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma AuxNs6329.aux_sym_4773 {a' : aux_sym_7418} (h : AuxNs6329 i a' a) (L : aux_sym_7418) : aux_sym_4773 H i (L * a') = aux_sym_4773 H i (L * a) :=
  h _ (fun e k => finsupp_iff_lem_9 le_rfl e k) L
private lemma sum_lt_lem_29 : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := sum_lt_lem_29 hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := sum_lt_lem_29 (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma aux_lem_16472 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := sum_lt_lem_29 hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def finsuppSumDef_9 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : aux_sym_2678 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section finsuppSumDef_9
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma aux_eq_lem_10706 (aux_sym_6589 : v.Injective) (n : R → ℕ) (r : R) : finsuppSumDef_9 v d n (v r) = (n r : ℤ) - d := by
  rw [finsuppSumDef_9, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (aux_sym_6589.ne hr).symm,
    Finsupp.single_eq_same]
private lemma aux_eq_zero_lem_416 (n : R → ℕ) (hj : j ∉ Set.range v) : finsuppSumDef_9 v d n j = 0 := by
  rw [finsuppSumDef_9, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma aux_injective_lem_400 (aux_sym_6589 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => finsuppSumDef_9 v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : aux_sym_2678 => e (v r)) h
  simp only [aux_eq_lem_10706 aux_sym_6589] at this
  omega
private lemma aux_eq_lem_14819 (aux_sym_6589 : v.Injective) {e : aux_sym_2678} (hl : aux_sym_272 e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (finsuppSumDef_9 v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (aux_le_lem_2996 e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [aux_eq_lem_10706 aux_sym_6589]
    omega
  · rw [aux_eq_zero_lem_416 _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end finsuppSumDef_9

private lemma aux_lem_31834 (s : SignType) (k : ℕ) : AuxNs6329 i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : aux_sym_7418) :=
  fun P hP L => by
    rw [eq_of_finsupp_lem_3 hP (aux_lem_16100 _ le_rfl (Nat.lt_succ_self i)), aux_lem_9123, mul_comm L, aux_eq_lem_10957, mul_comm]
    simp

theorem aux_decl_193 {R : Type} [Fintype R] {v : R → ℕ} (aux_sym_6589 : v.Injective) {c : ℕ} (hD : 0 < D) (h : aux_sym_2804 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      AuxNs6329 i (∑ n, ∑ k, aux_sym_6377 (finsuppSumDef_9 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → aux_sym_2678 := fun n => finsuppSumDef_9 v (D * c) fun r => n r with hex
  choose b hb using fun n => aux_lem_16472 (aux_le_lem_10105 h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := aux_eq_lem_14819 aux_sym_6589 (aux_sym_4947 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, aux_sym_6377 (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : aux_sym_7418) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (aux_injective_lem_400 aux_sym_6589).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, aux_eq_lem_13147, aux_sym_6377, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact AuxNs6329.aux_sym_39 fun n _ => AuxNs6329.aux_sym_39 fun k _ => (AuxNs6329.aux_sym_169 _).mul (aux_lem_31834 _ _)

end
end aux_sym_4249.AuxNs385
