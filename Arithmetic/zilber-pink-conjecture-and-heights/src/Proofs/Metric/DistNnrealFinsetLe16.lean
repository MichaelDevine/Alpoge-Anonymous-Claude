module

public import Proofs.Measure.MeasureTendstoNhdsDefs3

@[expose] public section

open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.DistNnrealNs5

theorem dist_nnreal_le_lem_26 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [AuxNs355 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : ℕ → E) (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 (by norm_num)
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h ⊢
    rw [pow_succ', Finset.sum_range_add, Finset.sum_range_add, mul_smul, mul_smul, smul_add, hf,
      smul_add, hf']
    refine (AuxNs355.dist_le_lem_92 _ _ _ _ ⟨by norm_num, by norm_num⟩).trans ?_
    linarith [ih w w' fun l _ => h l (by omega), ih (w <| 2 ^ j + ·) (w' <| 2 ^ j + ·) fun l _ =>
      h _ (by omega)]

theorem dist_nnreal_le_lem_11 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [AuxNs355 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = AuxNs355.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : Fin (2 ^ j) → E) (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have := dist_nnreal_le_lem_26 hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa [hl] using h ⟨l, hl⟩
  simpa [Finset.sum_range] using this

variable {X : Type*} [AuxNs4291 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : AuxNs3236 X ι Γ)

theorem sum_eq_of_nnreal_lem_2 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (aux_sym_8686 : Pairwise fun k l => aux_sym_6129 (c.comb (b k)) (c.comb (b l)) = 0) :
    aux_sym_2804 (c.comb (∑ k, b k)) ^ 2 = ∑ k, aux_sym_2804 (c.comb (b k)) ^ 2 := by
  have hs : ∑ k, b k = ∑ k, (1 : ℝ≥0) • b k := by simp
  rw [AuxNs4291.aux_sym_9005, hs, c.sum_eq_of_nnreal_lem_6]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AuxNs4291.aux_sym_876, c.sum_eq_of_nnreal_lem_6, Fintype.sum_eq_single k fun l hl => by rw [aux_sym_8686 hl, mul_zero],
    AuxNs4291.aux_sym_9005]
  simp

theorem dist_nnreal_le_lem_27 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, aux_sym_2804 (c.comb (b l)) ≤ N)
    (aux_sym_8686 : Pairwise fun k l => aux_sym_6129 (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have hsum : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    ext
    simp [Finset.sum_add_distrib, mul_add]
  rw [hsum, c.aux_sym_10549]
  refine (AuxNs4291.dist_le_lem_356 _ _).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  rw [c.aux_sym_9718, AuxNs4291.aux_eq_lem_14871, mul_pow, sum_eq_of_nnreal_lem_2 c b aux_sym_8686]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    pow_le_pow_left₀ dist_nonneg (hN l) 2) (by positivity)).trans_eq ?_
  simp
  field_simp

end aux_sym_4249.AuxNs1028.DistNnrealNs5
