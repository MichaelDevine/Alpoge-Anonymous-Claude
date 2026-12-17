import Proofs.WittVector.WittMvpolySubmodule66

open scoped BigOperators
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial

namespace AuxNs4990

section h_step_1182
variable {σ : Type}

def coeffSumDef_11 (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem aux_le_lem_2965 (f : MvPolynomial σ ℤ) : 0 ≤ coeffSumDef_11 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_sum_eq_of_finset_lem_12 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    coeffSumDef_11 f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem coeff_le_lem_30 (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ coeffSumDef_11 f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact aux_le_lem_2965 f

theorem aux_eq_zero_lem_1709 : coeffSumDef_11 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffSumDef_11]

theorem aux_le_lem_4107 (f g : MvPolynomial σ ℤ) : coeffSumDef_11 (f + g) ≤ coeffSumDef_11 f + coeffSumDef_11 g := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 (f + g) support_add, coeff_sum_eq_of_finset_lem_12 f Finset.subset_union_left,
    coeff_sum_eq_of_finset_lem_12 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem eq_of_mvpoly_lem_291 (f : MvPolynomial σ ℤ) : coeffSumDef_11 (-f) = coeffSumDef_11 f := by
  simp [coeffSumDef_11, support_neg]

theorem le_of_mvpoly_lem_160 (f g : MvPolynomial σ ℤ) : coeffSumDef_11 (f - g) ≤ coeffSumDef_11 f + coeffSumDef_11 g := by
  rw [sub_eq_add_neg, ← eq_of_mvpoly_lem_291 g]
  exact aux_le_lem_4107 f (-g)

theorem aux_le_lem_7255 (s : σ →₀ ℕ) (c : ℤ) : coeffSumDef_11 (monomial s c) ≤ |c| := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mvpoly_le_lem_49 : coeffSumDef_11 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := aux_le_lem_7255 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem sum_le_of_finset_lem_17 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSumDef_11 (g i) :=
  Finset.le_sum_of_subadditive coeffSumDef_11 aux_eq_zero_lem_1709.le aux_le_lem_4107 s g

theorem aux_le_lem_8748 (f g : MvPolynomial σ ℤ) : coeffSumDef_11 (f * g) ≤ coeffSumDef_11 f * coeffSumDef_11 g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, coeffSumDef_11, coeffSumDef_11, Finset.sum_mul]
  refine (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show coeffSumDef_11 g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (aux_le_lem_7255 _ _).trans (abs_mul _ _).le

theorem le_of_mvpoly_lem_14 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : coeffSumDef_11 f ≤ a) (hg : coeffSumDef_11 g ≤ b) :
    coeffSumDef_11 (f * g) ≤ a * b :=
  (aux_le_lem_8748 f g).trans (mul_le_mul hf hg (aux_le_lem_2965 g) ((aux_le_lem_2965 f).trans hf))

theorem le_of_mvpoly_lem_64 (f : MvPolynomial σ ℤ) (n : ℕ) : coeffSumDef_11 (f ^ n) ≤ coeffSumDef_11 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact mvpoly_le_lem_49
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_8748 _ _).trans (mul_le_mul_of_nonneg_right ih (aux_le_lem_2965 f))

theorem le_of_mvpoly_lem_56 {f : MvPolynomial σ ℤ} {a : ℤ} (hf : coeffSumDef_11 f ≤ a) (n : ℕ) :
    coeffSumDef_11 (f ^ n) ≤ a ^ n :=
  (le_of_mvpoly_lem_64 f n).trans (pow_le_pow_left₀ (aux_le_lem_2965 f) hf n)

theorem prod_le_of_mvpoly_finset_lem_5 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∏ i ∈ s, g i) ≤ ∏ i ∈ s, coeffSumDef_11 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact mvpoly_le_lem_49
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_of_mvpoly_lem_14 le_rfl ih

theorem mvpoly_le_lem_206 {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem mvpoly_le_lem_296 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem aux_le_lem_6996 {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem aux_le_lem_6622 {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := aux_le_lem_6996 (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end h_step_1182

section AuxNs4832
variable {r : ℕ}

theorem mvpoly_le_lem_26 (l : AuxNs4792 r) : (X l : MvPolynomial (AuxNs4792 r) ℤ).totalDegree ≤ 1 ∧
    coeffSumDef_11 (X l : MvPolynomial (AuxNs4792 r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (AuxNs4792 r) ℤ).IsWeightedHomogeneous (aux_sym_257 r) (aux_sym_257 r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (aux_sym_257 r) l⟩
  have h := aux_le_lem_7255 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem aux_sym_9811 {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem mvpoly_le_lem_340 (f : aux_sym_371 r) : f.aux_decl_90.totalDegree ≤ 1 ∧ coeffSumDef_11 f.aux_decl_90 ≤ 2 ∧
    f.aux_decl_90.IsWeightedHomogeneous (aux_sym_257 r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvpoly_le_lem_26 (r := r) (.inl 0)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := mvpoly_le_lem_26 (r := r) (.inl 1)
  have h_step_34020 : (X (.inl 0) : MvPolynomial (AuxNs4792 r) ℤ).IsWeightedHomogeneous (aux_sym_257 r) 1 := a3
  have h_step_37139 : (X (.inl 1) : MvPolynomial (AuxNs4792 r) ℤ).IsWeightedHomogeneous (aux_sym_257 r) 1 := aux_sym_5404
  exact aux_sym_9811 (fun g => g.totalDegree ≤ 1 ∧ coeffSumDef_11 g ≤ 2 ∧ g.IsWeightedHomogeneous (aux_sym_257 r) 1)
    ⟨a1, by linarith, h_step_34020⟩ ⟨aux_sym_8407, by linarith, h_step_37139⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 aux_sym_8407), (aux_le_lem_4107 _ _).trans (by linarith), h_step_34020.add h_step_37139⟩ f.aux_sym_288

theorem mvpoly_le_lem_310 (f : aux_sym_371 r) : f.snd.totalDegree ≤ 1 ∧ coeffSumDef_11 f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (aux_sym_257 r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvpoly_le_lem_26 (r := r) (.inl 0)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := mvpoly_le_lem_26 (r := r) (.inl 1)
  have h_step_34020 : (X (.inl 0) : MvPolynomial (AuxNs4792 r) ℤ).IsWeightedHomogeneous (aux_sym_257 r) 1 := a3
  have h_step_37139 : (X (.inl 1) : MvPolynomial (AuxNs4792 r) ℤ).IsWeightedHomogeneous (aux_sym_257 r) 1 := aux_sym_5404
  exact aux_sym_9811 (fun g => g.totalDegree ≤ 1 ∧ coeffSumDef_11 g ≤ 1 ∧ g.IsWeightedHomogeneous (aux_sym_257 r) 1)
    ⟨aux_sym_8407, aux_sym_6691, h_step_37139⟩ ⟨a1, a2, h_step_34020⟩ ⟨a1, a2, h_step_34020⟩ f.aux_sym_288

theorem mvpoly_le_lem_208 (f : aux_sym_371 r) (i : Fin 5) : (f.aux_sym_2394 i).totalDegree ≤ 1 ∧ coeffSumDef_11 (f.aux_sym_2394 i) ≤ 1 ∧
    (f.aux_sym_2394 i).IsWeightedHomogeneous (aux_sym_257 r) (f.aux_sym_257 i) :=
  mvpoly_le_lem_26 (.inr (f, i))

theorem aux_eq_lem_1761 (f : aux_sym_371 r) : f.aux_sym_257 3 = 7 := by
  cases f <;> rfl

theorem aux_eq_lem_5744 (f : aux_sym_371 r) : f.aux_sym_257 4 = 7 := by
  cases f <;> rfl

theorem aux_lem_12170 (f : aux_sym_371 r) : f.aux_sym_303.totalDegree ≤ 1 ∧ coeffSumDef_11 f.aux_sym_303 ≤ 1 ∧
    f.aux_sym_303.IsWeightedHomogeneous (aux_sym_257 r) (if f.shift then 7 else 0) := by
  unfold aux_sym_371.aux_sym_303
  split_ifs
  · have h := mvpoly_le_lem_208 f 3
    rw [aux_eq_lem_1761] at h
    exact h
  · exact ⟨by simp, mvpoly_le_lem_49, isWeightedHomogeneous_one ℤ _⟩

theorem mvpoly_le_lem_81 (f : aux_sym_371 r) : f.top.totalDegree ≤ 2 ∧ coeffSumDef_11 f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (aux_sym_257 r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := mvpoly_le_lem_340 f
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := mvpoly_le_lem_310 f
  unfold aux_sym_371.top
  split_ifs
  · obtain ⟨c1, c2, aux_sym_10146⟩ := mvpoly_le_lem_208 f 3
    obtain ⟨d1, d2, d3⟩ := mvpoly_le_lem_208 f 4
    rw [aux_eq_lem_1761] at aux_sym_10146
    rw [aux_eq_lem_5744] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (aux_sym_10146.mul a3).sub (d3.mul aux_sym_5404)⟩
    · exact mvpoly_le_lem_206 c1 a1
    · exact mvpoly_le_lem_206 d1 aux_sym_8407
    · have h1 := le_of_mvpoly_lem_14 c2 a2
      have h2 := le_of_mvpoly_lem_14 d2 aux_sym_6691
      exact (le_of_mvpoly_lem_160 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem mvpoly_le_lem_307 (f : aux_sym_371 r) (s : Fin 6) : (f.aux_sym_198 s).totalDegree ≤ 2 ∧ coeffSumDef_11 (f.aux_sym_198 s) ≤ 3 ∧
    (f.aux_sym_198 s).IsWeightedHomogeneous (aux_sym_257 r) (f.auxDef_5871 s) := by
  have aux_sym_8840 : ∀ {g : MvPolynomial (AuxNs4792 r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ coeffSumDef_11 g ≤ b ∧ g.IsWeightedHomogeneous (aux_sym_257 r) m →
      g.totalDegree ≤ 2 ∧ coeffSumDef_11 g ≤ 3 ∧ g.IsWeightedHomogeneous (aux_sym_257 r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [aux_sym_8840 (by norm_num) (by norm_num) (mvpoly_le_lem_340 f), aux_sym_8840 (by norm_num) (by norm_num) (mvpoly_le_lem_310 f),
    aux_sym_8840 (by norm_num) (by norm_num) (mvpoly_le_lem_81 f), aux_sym_8840 (by norm_num) (by norm_num) (mvpoly_le_lem_208 f 0),
    aux_sym_8840 (by norm_num) (by norm_num) (mvpoly_le_lem_208 f 1), aux_sym_8840 (by norm_num) (by norm_num) (mvpoly_le_lem_208 f 2)]

theorem aux_le_lem_5699 (f : aux_sym_371 r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem aux_le_lem_806 (f : aux_sym_371 r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem aux_le_lem_5391 (f : aux_sym_371 r) (i : Fin 5) : 0 < f.aux_sym_257 i ∧ f.aux_sym_257 i ≤ 41 * (r + 1) ^ 3 := by
  have he := aux_le_lem_5699 f
  have hk := aux_le_lem_806 f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [aux_sym_371.aux_sym_257] at he hk ⊢ <;> omega

theorem aux_le_lem_5338 (f : aux_sym_371 r) (s : Fin 6) : f.auxDef_5871 s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := aux_le_lem_5391 f 0
  have h1 := aux_le_lem_5391 f 1
  have h2 := aux_le_lem_5391 f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [aux_sym_371.auxDef_5871] <;> (try split_ifs) <;> omega

theorem aux_lem_12836 (f : aux_sym_371 r) :
    f.k * f.aux_sym_257 0 + f.e * (f.aux_sym_257 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.aux_sym_257 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [aux_sym_371.aux_sym_257, aux_sym_371.e, aux_sym_371.k, aux_sym_371.shift] <;> ring
  · simp [aux_sym_371.aux_sym_257, aux_sym_371.e, aux_sym_371.k, aux_sym_371.shift]

theorem aux_lem_27546 (f : aux_sym_371 r) : f.lead.IsWeightedHomogeneous (aux_sym_257 r) f.auxDef_488 := by
  obtain ⟨_, _, aux_sym_10939⟩ := aux_lem_12170 f
  obtain ⟨_, _, aux_sym_1186⟩ := mvpoly_le_lem_208 f 2
  obtain ⟨_, _, aux_sym_9222⟩ := mvpoly_le_lem_81 f
  have h := ((aux_sym_10939.pow 2).mul (aux_sym_1186.pow f.e)).mul (aux_sym_9222.pow (f.e - 1))
  have hfw : f.auxDef_5871 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.aux_sym_257 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.auxDef_488 := by
    unfold aux_sym_371.auxDef_488
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end AuxNs4832

end AuxNs4990

end aux_sym_5167.Flat.AuxNs21
