import Proofs.General.AuxLemmas707

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

variable {L : Type} [Field L]

private def AuxNs5840 (a b : ℤ) (y : LaurentSeries L) : Prop :=
  ∀ n, y.coeff n ≠ 0 → a ≤ n ∧ n ≤ b

private theorem laurent_lem_6 (a b : ℤ) : AuxNs5840 a b (0 : LaurentSeries L) := fun n hn => by
  simp at hn

private theorem AuxNs5840.add {a b : ℤ} {x y : LaurentSeries L} (hx : AuxNs5840 a b x)
    (hy : AuxNs5840 a b y) : AuxNs5840 a b (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h : x.coeff n = 0
  · rw [h, zero_add] at hn
    exact hy n hn
  · exact hx n h

private theorem AuxNs5840.aux_sym_191 {a b : ℤ} {x : LaurentSeries L} (hx : AuxNs5840 a b x) :
    AuxNs5840 a b (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact hx n hn

private theorem AuxNs5840.mul {a b c d : ℤ} {x y : LaurentSeries L} (hx : AuxNs5840 a b x)
    (hy : AuxNs5840 c d y) : AuxNs5840 (a + c) (b + d) (x * y) := by
  intro n hn
  obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hn)
  have h1 := hx p hp
  have h2 := hy q hq
  constructor <;> omega

private theorem sum_mem_of_laurent_finset_lem {α : Type} (s : Finset α) (f : α → LaurentSeries L) {a b : ℤ}
    (h : ∀ i ∈ s, AuxNs5840 a b (f i)) : AuxNs5840 a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laurent_lem_6 a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem sum_prod_mem_of_laurent_lem {α : Type} (s : Finset α) (f : α → LaurentSeries L) (a b : α → ℤ)
    (h : ∀ i ∈ s, AuxNs5840 (a i) (b i) (f i)) :
    AuxNs5840 (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    rw [Finset.prod_empty, HahnSeries.coeff_one] at hn
    rw [Finset.sum_empty, Finset.sum_empty]
    split_ifs at hn with h0
    · omega
    · exact absurd rfl hn
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem det_card_of_laurent_lem {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, AuxNs5840 ((w j : ℤ) - w i - e) 0 (A i j)) (s : Finset ι) :
    AuxNs5840 (-((s.card : ℤ) * e)) 0 (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_laurent_finset_lem _ _ fun σ _ => ?_
  have hp := sum_prod_mem_of_laurent_lem Finset.univ
    (fun i : s => A.submatrix (Subtype.val : s → ι) Subtype.val (σ i) i)
    (fun i : s => (w (i : ι) : ℤ) - w (σ i : ι) - e) (fun _ => 0) fun i _ => hA _ _
  have hsum : ∑ i : s, ((w (i : ι) : ℤ) - w (σ i : ι) - e) = -((s.card : ℤ) * e) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun i : s => (w (i : ι) : ℤ))]
    simp
  rw [hsum, Finset.sum_const_zero] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> rw [hσ]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hp.aux_sym_191

private theorem card_coeff_of_laurent_lem {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, AuxNs5840 ((w j : ℤ) - w i - e) 0 (A i j)) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    AuxNs5840 (-((k : ℤ) * e)) 0 (A.charpoly.coeff (Fintype.card ι - k)) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors A k hk]
  have hs : AuxNs5840 (-((k : ℤ) * e)) 0 (∑ s ∈ Finset.univ.powersetCard k,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det) := by
    refine sum_mem_of_laurent_finset_lem _ _ fun s hs => ?_
    have := det_card_of_laurent_lem A w e hA s
    rwa [(Finset.mem_powersetCard.mp hs).2] at this
  rcases neg_one_pow_eq_or (LaurentSeries L) k with h | h <;> rw [h]
  · rwa [one_mul]
  · rw [neg_one_mul]
    exact hs.aux_sym_191

private theorem AuxNs5840.le_of_laurent_lem_5 {a b : ℤ} {x : LaurentSeries L} (hx : AuxNs5840 a b x) (h0 : x ≠ 0) :
    a ≤ x.order ∧ x.order ≤ b :=
  hx _ (mt HahnSeries.coeff_order_eq_zero.mp h0)

theorem aux_lem_8065 : AuxNs282 := by
  intro L ι _ _ m w h e A hm hrel hA
  classical
  have h_step_48638 : ∀ i j, AuxNs5840 ((w j : ℤ) - w i - e) 0 (A i j) := fun i j n hn => hA i j n hn
  have aux_sym_6395 : (Matrix.scalar ι h - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨m, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hm
      exact hi (congrFun h0 i)
    · funext i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, hrel i]
      rfl
  have heval : A.charpoly.eval h = 0 := by
    rw [Matrix.eval_charpoly]
    exact aux_sym_6395
  by_cases hh : h = 0
  · rw [hh, HahnSeries.order_zero]
    positivity
  by_contra hlt
  push Not at hlt
  set N := Fintype.card ι
  set v := h.order with aux_sym_6589
  set c := fun k => A.charpoly.coeff k
  have aux_sym_8921 : A.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim A
  have h_step_7475 : c N = 1 := by
    have := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [aux_sym_8921] at this
  have hbound : ∀ k ≤ N, c k ≠ 0 → -(((N - k : ℕ) : ℤ) * e) ≤ (c k).order ∧ (c k).order ≤ 0 :=
    fun k hk h_step_54076 => by
      have := card_coeff_of_laurent_lem A w e h_step_48638 (N - k) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hk] at this
      exact this.le_of_laurent_lem_5 h_step_54076
  have hex : ∃ k, c k ≠ 0 := ⟨N, by rw [h_step_7475]; exact one_ne_zero⟩
  set j := Nat.find hex with hj
  have hcj : c j ≠ 0 := Nat.find_spec hex
  have h_step_29609 : j ≤ N := Nat.find_min' hex (by rw [h_step_7475]; exact one_ne_zero)
  have h_step_12338 : c j * h ^ j ≠ 0 := mul_ne_zero hcj (pow_ne_zero _ hh)
  have h_step_8445 : (c j * h ^ j).order = (c j).order + j * v := by
    rw [HahnSeries.order_mul hcj (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * h ^ k = 0 := by
    rw [← aux_sym_8921, ← Polynomial.eval_eq_sum_range]
    exact heval
  have hcoeff := congrArg (fun y : LaurentSeries L => y.coeff (c j * h ^ j).order) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · exact h_step_12338 (HahnSeries.coeff_order_eq_zero.mp hcoeff)
  · intro k hk hkj
    have h_step_47642 : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hkj with hlt' | hgt
    · have : c k = 0 := by
        by_contra aux_sym_8036
        exact Nat.find_min hex hlt' aux_sym_8036
      rw [this, zero_mul, HahnSeries.coeff_zero]
    · by_cases h_step_54076 : c k = 0
      · rw [h_step_54076, zero_mul, HahnSeries.coeff_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul h_step_54076 (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul, h_step_8445]
      have h1 := (hbound k h_step_47642 h_step_54076).1
      have h2 := (hbound j h_step_29609 hcj).2
      have aux_sym_10642 : (N : ℤ) * e < v := by exact_mod_cast hlt
      have he : (0 : ℤ) ≤ e := by positivity
      have hkj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hgt
      have h_step_35146 : ((N - k : ℕ) : ℤ) = N - k := by push_cast [h_step_47642]; ring
      rw [h_step_35146] at h1
      have hv1 : ((j : ℤ) + 1) * v ≤ k * v :=
        mul_le_mul_of_nonneg_right hkj' (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) N) he])
      have aux_sym_8524 : (0 : ℤ) ≤ k * e := by positivity
      rw [← aux_sym_6589]
      linarith
  · intro hj'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h_step_29609)) hj'

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
