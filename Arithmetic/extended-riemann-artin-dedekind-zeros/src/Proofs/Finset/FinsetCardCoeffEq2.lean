module
public import Proofs.Finset.FinsetSumProd6

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : aux_sym_2678 → Prop} {a b w : aux_sym_7418} {ι : Type}

private lemma aux_eq_lem_15906 (e e' : aux_sym_2678) : aux_decl_350 (e + e') = aux_decl_350 e + aux_decl_350 e' := by
  unfold aux_decl_350; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma finsupp_eq_lem_39 (i : ℕ) (k : ℤ) : aux_decl_350 (Finsupp.single i k) = k := by
  unfold aux_decl_350; exact Finsupp.sum_single_index rfl
private lemma sum_eq_lem_227 {e : aux_sym_2678} (h : ∀ j ∈ e.support, j < i) : aux_decl_350 e = ∑ k ∈ range i, e k := by
  unfold aux_decl_350; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma sum_eq_of_finset_lem_89 {e : aux_sym_2678} {s : Finset ℕ} (h : e.support ⊆ s) : aux_sym_272 e = ∑ k ∈ s, (e k).natAbs := by
  unfold aux_sym_272; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma aux_le_lem_10067 (e e' : aux_sym_2678) : aux_sym_272 (e + e') ≤ aux_sym_272 e + aux_sym_272 e' := by
  rw [sum_eq_of_finset_lem_89 Finsupp.support_add, sum_eq_of_finset_lem_89 (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    sum_eq_of_finset_lem_89 (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma finsupp_eq_lem_133 (i : ℕ) (k : ℤ) : aux_sym_272 (Finsupp.single i k) = k.natAbs := by
  unfold aux_sym_272; exact Finsupp.sum_single_index rfl
private lemma aux_le_lem_2996 (e : aux_sym_2678) (k : ℕ) : (e k).natAbs ≤ aux_sym_272 e := by
  rw [sum_eq_of_finset_lem_89 (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma aux_eq_lem_13147 (z : ℤ) : (z : aux_sym_7418) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : aux_sym_2678) : ℝ := 2 ^ ((aux_sym_272 e : ℝ) / D)
private lemma aux_le_lem_3235 (D : ℕ) (e : aux_sym_2678) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma aux_le_lem_3022 (D : ℕ) (e e' : aux_sym_2678) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast aux_le_lem_10067 e e'
private lemma coeff_sum_eq_of_finset_lem_7 {s : Finset aux_sym_2678} (h : w.coeff.support ⊆ s) :
    aux_sym_2804 D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold aux_sym_2804; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma aux_eq_lem_15233 (e : aux_sym_2678) (z : ℤ) : aux_sym_2804 D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold aux_sym_2804; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma coeff_le_lem_48 (e : aux_sym_2678) : |(w.coeff e : ℝ)| * wt D e ≤ aux_sym_2804 D w := by
  rw [coeff_sum_eq_of_finset_lem_7 (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (aux_le_lem_3235 D e))) (mem_insert_self e _)
private lemma coeff_sum_le_lem_10 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ aux_sym_2804 D w := by
  rw [coeff_sum_eq_of_finset_lem_7 subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (aux_le_lem_3235 D e)

lemma aux_sym_6881 (D w) : 0 ≤ aux_sym_2804 D w := by
  rw [coeff_sum_eq_of_finset_lem_7 subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (aux_le_lem_3235 D e))
@[simp] lemma aux_eq_zero_lem_2150 : aux_sym_2804 D 0 = 0 := by simp [aux_sym_2804]
@[simp] lemma aux_eq_lem_15970 : aux_sym_2804 D 1 = 1 := by rw [AddMonoidAlgebra.one_def, aux_eq_lem_15233]; simp [wt, aux_sym_272]
@[simp] lemma aux_eq_lem_11778 : aux_sym_2804 D (-w) = aux_sym_2804 D w := by
  unfold aux_sym_2804; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma aux_le_lem_10537 : aux_sym_2804 D (a + b) ≤ aux_sym_2804 D a + aux_sym_2804 D b := by
  rw [coeff_sum_eq_of_finset_lem_7 (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    coeff_sum_eq_of_finset_lem_7 (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    coeff_sum_eq_of_finset_lem_7 (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (aux_le_lem_3235 D e))
lemma sum_le_of_finset_lem_74 (s : Finset ι) (f : ι → aux_sym_7418) : aux_sym_2804 D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_2804 D (f i) := by
  exact Finset.le_sum_of_subadditive (aux_sym_2804 D) aux_eq_zero_lem_2150.le (fun _ _ => aux_le_lem_10537) s f
lemma aux_le_lem_1846 : aux_sym_2804 D (a * b) ≤ aux_sym_2804 D a * aux_sym_2804 D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (sum_le_of_finset_lem_74 _ _).trans ?_
  rw [coeff_sum_eq_of_finset_lem_7 (w := a) subset_rfl, coeff_sum_eq_of_finset_lem_7 (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (sum_le_of_finset_lem_74 _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, aux_eq_lem_15233, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (aux_le_lem_3022 D e e') (by positivity)
    _ = _ := by ring
lemma prod_le_of_finset_lem_17 (s : Finset ι) (f : ι → aux_sym_7418) : aux_sym_2804 D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_sym_2804 D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => aux_sym_2804 D x ≤ y) aux_eq_lem_15970.le (fun k x y h => ?_)
  exact aux_le_lem_1846.trans (mul_le_mul_of_nonneg_left h (aux_sym_6881 _ _))
lemma AuxNs5954.aux_sym_9458 (h : AuxNs5954 w) : aux_sym_2804 D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma aux_le_lem_3759 (p : Prop) : aux_sym_2804 D (aux_sym_294 p) ≤ 1 := (AuxNs5954.aux_sym_294 p).aux_sym_9458
lemma aux_lem_17029 {p : SignType × ℤ} (h : |p.2| ≤ D) : aux_sym_2804 D (mono i p) ≤ 2 := by
  unfold mono
  rw [aux_eq_lem_15233]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [finsupp_eq_lem_133]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (aux_le_lem_3235 _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma aux_eq_lem_7503 (e : aux_sym_2678) : aux_sym_2804 D (aux_sym_6377 e) = 2 ^ ((aux_sym_272 e : ℝ) / D) := by unfold aux_sym_6377; rw [aux_eq_lem_15233]; simp [wt]
lemma aux_le_lem_10105 {c : ℕ} (h : aux_sym_2804 D w ≤ 2 ^ c) (e : aux_sym_2678) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (aux_le_lem_3235 D e)).trans ((coeff_le_lem_48 e).trans h)
  exact_mod_cast h2
lemma aux_sym_4947 {c : ℕ} (hD : 0 < D) (h : aux_sym_2804 D w ≤ 2 ^ c) {e : aux_sym_2678} (he : e ∈ w.coeff.support) : aux_sym_272 e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (aux_le_lem_3235 D e)) h1).trans ((coeff_le_lem_48 e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (aux_sym_272 e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma aux_lem_19368 {e : aux_sym_2678} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    AuxNs6840 lo hi (AddMonoidAlgebra.single e z) := by
  intro e' aux_sym_7719
  rw [AddMonoidAlgebra.coeff_single] at aux_sym_7719
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset aux_sym_7719)]
  exact h
lemma AuxNs6840.mono (h : AuxNs6840 lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : AuxNs6840 lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma AuxNs6840.aux_sym_256 : AuxNs6840 lo hi 0 := by intro e he; simp at he
lemma AuxNs6840.aux_lem_279 (z : ℤ) : AuxNs6840 lo hi (z : aux_sym_7418) := by rw [aux_eq_lem_13147]; exact aux_lem_19368 z (by simp)
lemma AuxNs5954.aux_sym_2 (h : AuxNs5954 w) : AuxNs6840 lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact AuxNs6840.aux_lem_279 _
lemma AuxNs6840.add (h : AuxNs6840 lo hi a) (h' : AuxNs6840 lo hi b) : AuxNs6840 lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma AuxNs6840.mul (h : AuxNs6840 lo hi a) (h' : AuxNs6840 lo hi b) : AuxNs6840 lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma AuxNs6840.aux_sym_39 {s : Finset ι} {f : ι → aux_sym_7418} (h : ∀ i ∈ s, AuxNs6840 lo hi (f i)) : AuxNs6840 lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (AuxNs6840 lo hi) (fun _ _ => AuxNs6840.add) AuxNs6840.aux_sym_256 h
lemma AuxNs6840.aux_decl_100 {s : Finset ι} {f : ι → aux_sym_7418} (h : ∀ i ∈ s, AuxNs6840 lo hi (f i)) : AuxNs6840 lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (AuxNs6840 lo hi) (fun _ _ => AuxNs6840.mul) (by simpa using AuxNs6840.aux_lem_279 (lo := lo) (hi := hi) 1) h
lemma aux_lem_16100 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : AuxNs6840 lo hi (mono i p) := by
  unfold mono; exact aux_lem_19368 _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma aux_lem_16470 {e : aux_sym_2678} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : AuxNs6840 lo hi (aux_sym_6377 e) := aux_lem_19368 1 h

private lemma coeff_sum_eq_lem_23 :
    coeffSumDef_4 P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-aux_decl_350 e) else 0 := rfl
lemma aux_eq_lem_3702 : coeffSumDef_4 P (a + b) = coeffSumDef_4 P a + coeffSumDef_4 P b := by
  unfold coeffSumDef_4; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma sum_eq_of_finset_lem_5 (s : Finset ι) (f : ι → aux_sym_7418) : coeffSumDef_4 P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffSumDef_4 P (f i) := by
  exact map_sum (AddMonoidHom.mk' (coeffSumDef_4 P) fun _ _ => aux_eq_lem_3702) f s
lemma aux_eq_lem_10957 (z : ℤ) : coeffSumDef_4 P ((z : aux_sym_7418) * w) = z * coeffSumDef_4 P w := by
  have := map_zsmul (AddMonoidHom.mk' (coeffSumDef_4 P) fun _ _ => aux_eq_lem_3702) z w
  simpa [zsmul_eq_mul] using this
lemma aux_eq_lem_6769 (e : aux_sym_2678) (z : ℤ) :
    coeffSumDef_4 P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-aux_decl_350 e) else 0 := by
  unfold coeffSumDef_4; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma eq_of_coeff_lem_7 (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    coeffSumDef_4 P (a * b) = coeffSumDef_4 P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, sum_eq_of_finset_lem_5, aux_eq_lem_6769, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' aux_sym_7719 => ?_
  rw [hP e e' aux_sym_7719, aux_eq_lem_15906, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma aux_sym_3137 : ev (a * b) = ev a * ev b := eq_of_coeff_lem_7 (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma aux_lem_9123 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [aux_eq_lem_6769, finsupp_eq_lem_39, ite_eq_left trivial]
lemma aux_eq_lem_15197 (z : ℤ) : ev (z : aux_sym_7418) = z := by rw [aux_eq_lem_13147]; unfold ev; rw [aux_eq_lem_6769]; simp [aux_decl_350]
lemma eq_of_finsupp_lem_3 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : AuxNs6840 i (i + 1) b) :
    coeffSumDef_4 P (a * b) = coeffSumDef_4 P a * ev b := by
  refine eq_of_coeff_lem_7 fun e e' aux_sym_7719 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' aux_sym_7719 j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma finsupp_iff_lem_9 (h : j ≤ i) (e : aux_sym_2678) (k : ℤ) : auxDef_7234 H j (e + Finsupp.single i k) ↔ auxDef_7234 H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold auxDef_7234
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma iff_of_coeff_lem (h : AuxNs6840 0 (i + 1) w) {e : aux_sym_2678} (he : e ∈ w.coeff.support) :
    auxDef_7234 H (i + 1) e ↔ auxDef_7234 H i e ∧ 0 < aux_decl_350 e ∧ aux_decl_350 e ≤ H i := by
  have ht := sum_eq_lem_227 (i := i + 1) fun j hj => (h e he j hj).2
  unfold auxDef_7234
  rw [Nat.forall_lt_succ_right, ht]
private lemma le_of_coeff_lem_4 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) {e : aux_sym_2678} (he : e ∈ w.coeff.support)
    (hw : auxDef_7234 H i e) : 0 < aux_decl_350 e ∧ aux_decl_350 e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((iff_of_coeff_lem (H := H) h he).1 hw).2

private lemma eq_of_coeff_lem_17 {Q : aux_sym_2678 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : coeffSumDef_4 P w = coeffSumDef_4 Q w := by
  rw [coeff_sum_eq_lem_23, coeff_sum_eq_lem_23]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma aux_eq_lem_8928 (Q : aux_sym_2678 → Prop) :
    coeffSumDef_4 P w = coeffSumDef_4 (fun e => P e ∧ Q e) w + coeffSumDef_4 (fun e => P e ∧ ¬ Q e) w := by
  simp only [coeff_sum_eq_lem_23, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma of_coeff_lem_5 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → aux_decl_350 e ≤ k) : auxDef_2583 (-k) (coeffSumDef_4 P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - aux_decl_350 e).toNat else 0, ?_⟩
  rw [coeff_sum_eq_lem_23, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - aux_decl_350 e).toNat) = (2 : ℚ) ^ (k - aux_decl_350 e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - aux_decl_350 e) = -aux_decl_350 e by ring]
  · simp
private lemma le_of_coeff_lem_12 {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ aux_decl_350 e) :
    (|coeffSumDef_4 P w| : ℝ) ≤ aux_sym_2804 D w / 2 ^ k := by
  have h1 : |coeffSumDef_4 P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [coeff_sum_eq_lem_23, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-aux_decl_350 e) : (0 : ℚ) < 2 ^ (-aux_decl_350 e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right coeff_sum_le_lem_10 (by positivity))

lemma aux_le_lem_9603 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) : (|aux_sym_4773 H i w| : ℝ) ≤ aux_sym_2804 D w := by
  have := le_of_coeff_lem_12 (D := D) (P := auxDef_7234 H i) (w := w) (k := 0) fun e he hw => (le_of_coeff_lem_4 hi h he hw).1.le
  unfold aux_sym_4773
  simpa using this
lemma aux_lem_5633 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) : auxDef_2583 (-(H (i - 1) : ℤ)) (aux_sym_4773 H i w) := by
  exact of_coeff_lem_5 fun e he hw => (le_of_coeff_lem_4 hi h he hw).2
lemma aux_eq_lem_9889 (hi : 1 ≤ i) (h : AuxNs6840 0 i w) (hH : H (i - 1) ≤ H i) : aux_sym_4773 H (i + 1) w = aux_sym_4773 H i w := by
  unfold aux_sym_4773
  refine eq_of_coeff_lem_17 fun e he => ?_
  rw [iff_of_coeff_lem (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := le_of_coeff_lem_4 hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma finsupp_eq_lem_41 (h : 0 < H 0) (z : ℤ) :
    aux_sym_4773 H 1 (aux_sym_6377 (Finsupp.single 0 (H 0)) * (z : aux_sym_7418)) = z / 2 ^ H 0 := by
  unfold aux_sym_4773 aux_sym_6377
  rw [mul_comm, aux_eq_lem_10957, aux_eq_lem_6769, finsupp_eq_lem_39, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma AuxNs1940.aux_sym_169 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : AuxNs1940 ε a a := ⟨0, by simpa using h⟩
lemma AuxNs1940.trans {ε ε' a b c : ℚ} (h : AuxNs1940 ε a b) (h' : AuxNs1940 ε' b c) : AuxNs1940 (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma AuxNs1940.mono {ε ε' a b : ℚ} (h : AuxNs1940 ε a b) (h' : ε ≤ ε') : AuxNs1940 ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma AuxNs1940.aux_lem_506 {ε a b : ℚ} (h : AuxNs1940 ε a b) (c : ℚ) : AuxNs1940 ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : AuxNs6840 0 (i + 1) w) (hn : aux_sym_2804 D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    AuxNs1940 (1 / 2 ^ s) (aux_sym_4773 H i w) (aux_sym_4773 H (i + 1) w) := by
  have e1 := aux_eq_lem_8928 (P := auxDef_7234 H i) (w := w) (fun e => aux_decl_350 e ≤ 0)
  have e2 := aux_eq_lem_8928 (P := fun e => auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) (w := w) (fun e => aux_decl_350 e ≤ H i)
  have aux_sym_7858 : coeffSumDef_4 (fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ aux_decl_350 e ≤ H i) w = aux_sym_4773 H (i + 1) w := by
    unfold aux_sym_4773
    refine eq_of_coeff_lem_17 fun e he => ?_
    rw [iff_of_coeff_lem h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := of_coeff_lem_5 (P := fun e => auxDef_7234 H i e ∧ aux_decl_350 e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := le_of_coeff_lem_12 (D := D) (P := fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ ¬ aux_decl_350 e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : aux_sym_4773 H i w - aux_sym_4773 H (i + 1) w - z =
      coeffSumDef_4 (fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ ¬ aux_decl_350 e ≤ H i) w := by
    rw [show aux_sym_4773 H i w = coeffSumDef_4 (auxDef_7234 H i) w from rfl, e1, e2, aux_sym_7858, hz]; ring
  rw [key]
  have h3 : (|coeffSumDef_4 (fun e => (auxDef_7234 H i e ∧ ¬ aux_decl_350 e ≤ 0) ∧ ¬ aux_decl_350 e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc aux_sym_2804 D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma AuxNs6329.aux_sym_169 (w : aux_sym_7418) : AuxNs6329 i w w := fun _ _ _ => rfl
lemma AuxNs6329.mul {a' b' : aux_sym_7418} (h : AuxNs6329 i a' a) (h' : AuxNs6329 i b' b) : AuxNs6329 i (a' * b') (a * b) := by
  intro P hP L
  calc coeffSumDef_4 P (L * (a' * b')) = coeffSumDef_4 P ((L * b') * a') := by congr 1; ring
    _ = coeffSumDef_4 P ((L * b') * a) := h P hP _
    _ = coeffSumDef_4 P ((L * a) * b') := by congr 1; ring
    _ = coeffSumDef_4 P ((L * a) * b) := h' P hP _
    _ = coeffSumDef_4 P (L * (a * b)) := by congr 1; ring
lemma AuxNs6329.aux_sym_39 {s : Finset ι} {f f' : ι → aux_sym_7418} (h : ∀ k ∈ s, AuxNs6329 i (f' k) (f k)) :
    AuxNs6329 i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, sum_eq_of_finset_lem_5, sum_eq_of_finset_lem_5]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma AuxNs6329.aux_decl_100 {s : Finset ι} {f f' : ι → aux_sym_7418} (h : ∀ k ∈ s, AuxNs6329 i (f' k) (f k)) :
    AuxNs6329 i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact AuxNs6329.aux_sym_169 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma AuxNs6329.aux_sym_4773 {a' : aux_sym_7418} (h : AuxNs6329 i a' a) (L : aux_sym_7418) : aux_sym_4773 H i (L * a') = aux_sym_4773 H i (L * a) := by
  exact h (auxDef_7234 H i) (fun e k => finsupp_iff_lem_9 le_rfl e k) L
private lemma sum_lt_lem_29 : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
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
lemma aux_lem_16472 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := sum_lt_lem_29 (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def finsuppSumDef_9 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : aux_sym_2678 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section finsuppSumDef_9
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma aux_eq_lem_10706 (aux_sym_6589 : v.Injective) (n : R → ℕ) (r : R) : finsuppSumDef_9 v d n (v r) = (n r : ℤ) - d := by
  simp [finsuppSumDef_9, Finsupp.single_apply, aux_sym_6589.eq_iff]
private lemma aux_eq_zero_lem_416 (n : R → ℕ) (hj : j ∉ Set.range v) : finsuppSumDef_9 v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [finsuppSumDef_9, hj]
private lemma aux_injective_lem_400 (aux_sym_6589 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => finsuppSumDef_9 v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : aux_sym_2678 => e (v r)) hnn
  simp only [aux_eq_lem_10706 aux_sym_6589] at this
  exact Fin.ext (by omega)
private lemma aux_eq_lem_14819 (aux_sym_6589 : v.Injective) {e : aux_sym_2678} (hl : aux_sym_272 e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (finsuppSumDef_9 v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := aux_le_lem_2996 e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [aux_eq_lem_10706 aux_sym_6589]
      have := aux_le_lem_2996 e (v r)
      dsimp only
      omega
    · rw [aux_eq_zero_lem_416 _ hj]
      by_contra aux_sym_8036
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm aux_sym_8036)))
end finsuppSumDef_9

private lemma aux_lem_31834 (s : SignType) (k : ℕ) : AuxNs6329 i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : aux_sym_7418) := by
  intro P hP L
  rw [eq_of_finsupp_lem_3 hP (aux_lem_16100 _ le_rfl (Nat.lt_succ_self i)), eq_of_finsupp_lem_3 hP (AuxNs6840.aux_lem_279 _), aux_lem_9123,
    aux_eq_lem_15197]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem aux_decl_193 {R : Type} [Fintype R] {v : R → ℕ} (aux_sym_6589 : v.Injective) {c : ℕ} (hD : 0 < D) (h : aux_sym_2804 D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      AuxNs6329 i (∑ n, ∑ k, aux_sym_6377 (finsuppSumDef_9 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (finsuppSumDef_9 v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => aux_lem_16472 (aux_le_lem_10105 h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (finsuppSumDef_9 v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := aux_eq_lem_14819 aux_sym_6589 (d := D * c) (aux_sym_4947 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, aux_sym_6377 (finsuppSumDef_9 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : aux_sym_7418)
      = AddMonoidAlgebra.single (finsuppSumDef_9 v (D * c) fun r => n r) (w.coeff (finsuppSumDef_9 v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, aux_eq_lem_13147, aux_sym_6377, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, aux_sym_6377 (finsuppSumDef_9 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : aux_sym_7418) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (finsuppSumDef_9 v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => aux_injective_lem_400 aux_sym_6589 hnn
  conv_rhs => rw [hw']
  exact AuxNs6329.aux_sym_39 fun n _ => AuxNs6329.aux_sym_39 fun k _ => (AuxNs6329.aux_sym_169 _).mul (aux_lem_31834 _ _)

end
end aux_sym_4249.AuxNs385
