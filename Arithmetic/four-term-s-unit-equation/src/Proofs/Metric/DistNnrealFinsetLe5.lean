module

public import Proofs.Measure.MeasureFilterContinuousDefs2

@[expose] public section

open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.DistNnrealNs5

theorem dist_nnreal_le_lem_26 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [AuxNs355 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (AuxNs355.dist_le_lem_92 _ _ _ _ (by norm_num)).trans ?_
    linarith

theorem dist_nnreal_le_lem_11 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [AuxNs355 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := dist_nnreal_le_lem_26 hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main

variable {X : Type*} [AuxNs4291 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : AuxNs3236 X ι Γ)

theorem sum_eq_of_nnreal_lem_2 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (aux_sym_8686 : Pairwise fun k l => aux_sym_6129 (c.comb (b k)) (c.comb (b l)) = 0) :
    aux_sym_2804 (c.comb (∑ k, b k)) ^ 2 = ∑ k, aux_sym_2804 (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, aux_sym_6129 (c.comb (∑ k, b k)) (c.comb a) = ∑ k, aux_sym_6129 (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.sum_eq_of_nnreal_lem_6 1 b a
  rw [AuxNs4291.aux_sym_9005, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AuxNs4291.aux_sym_876, lin, AuxNs4291.aux_sym_9005]
  exact Finset.sum_eq_single k (fun l _ hl => aux_sym_8686 hl) fun hk => absurd (Finset.mem_univ k) hk

theorem dist_nnreal_le_lem_27 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, aux_sym_2804 (c.comb (b l)) ≤ N) (aux_sym_8686 : Pairwise fun k l => aux_sym_6129 (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : aux_sym_2804 (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [sum_eq_of_nnreal_lem_2 c b aux_sym_8686]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.aux_sym_10549, c.aux_sym_9718]
  refine (AuxNs4291.dist_le_lem_356 _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [AuxNs4291.aux_eq_lem_14871, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp

end aux_sym_4249.AuxNs1028.DistNnrealNs5
