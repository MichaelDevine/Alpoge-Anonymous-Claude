import Proofs.NumberField.NumberFieldIdealNorm
import Proofs.NumberField.NumberFieldPlaceFinrankLe77
import Proofs.NumberField.NumberFieldMvpolyFinrank128

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_5167.aux_sym_349.aux_sym_2211 (x * y) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x + aux_sym_5167.aux_sym_349.aux_sym_2211 y := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_349.aux_sym_2211, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem aux_le_lem_6634 (x y : 𝓞 F) : aux_sym_5167.aux_sym_349.aux_sym_2211 (x + y) ≤ max (aux_sym_5167.aux_sym_349.aux_sym_2211 x) (aux_sym_5167.aux_sym_349.aux_sym_2211 y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc aux_sym_5167.aux_sym_349.aux_sym_2211 (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + aux_sym_5167.aux_sym_349.aux_sym_2211 y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (aux_sym_5167.aux_sym_349.aux_sym_2211 x) (aux_sym_5167.aux_sym_349.aux_sym_2211 y) + 1 :=
        by linarith [le_max_right (aux_sym_5167.aux_sym_349.aux_sym_2211 x) (aux_sym_5167.aux_sym_349.aux_sym_2211 y), Real.log_two_lt_d9]

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_5167.aux_sym_349.aux_sym_2211 (-x) = aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  simp [aux_sym_5167.aux_sym_349.aux_sym_2211, house]

theorem finrank_le_lem_19 (x y : 𝓞 F) (hy : y ≠ 0) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_5167.aux_sym_349.aux_sym_2211 y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using AuxNs6657.norm_le_lem_86 hy
  have hM : house (x : F) ≤ M := by
    refine AuxNs6657.le_of_ring_hom_complex_lem_2 _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_349.aux_sym_2211, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem aux_lem_30658 : aux_sym_5167.aux_sym_349.aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [aux_sym_5167.aux_sym_349.aux_sym_2211, h]

theorem aux_le_lem_2234 (x : 𝓞 F) (k : ℕ) : aux_sym_5167.aux_sym_349.aux_sym_2211 (x ^ k) ≤ k * aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_349.aux_sym_2211, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem sum_prod_le_of_finset_lem_7 {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, aux_lem_30658]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [aux_le_lem_1580 (u a ^ k a) (∏ j ∈ s, u j ^ k j), aux_le_lem_2234 (u a) (k a)]

theorem le_of_place_exp_lem_3 (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ s := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (AuxNs6657.le_of_place_lem_77 _ _ (Real.exp_pos s).le h)

theorem log_le_of_place_lem_21 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((AuxNs6657.le_of_place_lem_76 w _).trans (le_max_right _ _))

theorem place_log_eq_lem_3 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = aux_sym_4393 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [aux_sym_4393, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem finrank_le_lem_39 (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  refine ⟨Real.log_nonneg (AuxNs6657.norm_le_lem_86 hx), ?_⟩
  rw [← place_log_eq_lem_3 x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (log_le_of_place_lem_21 x hx w) (Nat.cast_nonneg _)

theorem ideal_log_eq_lem_3 (x : 𝓞 F) :
    aux_sym_4393 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [aux_sym_4393, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem aux_eq_lem_8673 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_4393 (x * y) = aux_sym_4393 x + aux_sym_4393 y := by
  have h1 := AuxNs6657.norm_le_lem_86 hx
  have h2 := AuxNs6657.norm_le_lem_86 hy
  rw [aux_sym_4393, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    aux_sym_4393, aux_sym_4393]

theorem sum_prod_eq_lem_3 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    aux_sym_4393 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * aux_sym_4393 (u j) := by
  have h j := AuxNs6657.norm_le_lem_86 (hu j)
  simp only [aux_sym_4393, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem aux_sym_3995 (n : ℤ) : aux_sym_5167.aux_sym_349.aux_sym_2211 (n : 𝓞 F) = aux_sym_5167.aux_sym_17 n := by
  simp [aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_17, house_intCast]

theorem finrank_log_eq_lem_3 (n : ℤ) : aux_sym_4393 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [aux_sym_4393, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem log_eq_lem_35 (n : ℤ) (hn : n ≠ 0) : aux_sym_5167.aux_sym_17 n = Real.log |(n : ℝ)| := by
  rw [aux_sym_5167.aux_sym_17, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem log_le_lem_803 (n : ℤ) : Real.log |(n : ℝ)| ≤ aux_sym_5167.aux_sym_17 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aux_sym_5167.aux_sym_17]
  · rw [log_eq_lem_35 n hn]

theorem aux_le_lem_3017 (x : ℤ) (k : ℕ) : aux_sym_5167.aux_sym_17 (x ^ k) ≤ k * aux_sym_5167.aux_sym_17 x := by
  rw [aux_sym_5167.aux_sym_17, aux_sym_5167.aux_sym_17, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end aux_sym_4781.AuxNs3872
