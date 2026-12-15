import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.WittSubspace.WittSubspaceNs1164WittSubspaceLe
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x * y) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem witt_subspace_le_lem_850 (x y : 𝓞 F) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x + y) ≤ max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y) + 1 :=
        by linarith [le_max_right (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y), Real.log_two_lt_d9]

theorem combinatorics_graph_eq_lem_1380 (x : 𝓞 F) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (-x) = Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, house]

theorem finrank_le_lem_80 (x y : 𝓞 F) (hy : y ≠ 0) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using WittSubspaceNs1164.abs_ne_zero_lem_86 hy
  have hM : house (x : F) ≤ M := by
    refine WittSubspaceNs1164.witt_subspace_le_of_norm_lem_2 _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem witt_subspace_eq_zero_lem_246 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, h]

theorem abs_le_lem_486 (x : 𝓞 F) (k : ℕ) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (x ^ k) ≤ k * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem sum_prod_le_lem_24 {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, witt_subspace_eq_zero_lem_246]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [polynomial_rings_le_lem_316 (u a ^ k a) (∏ j ∈ s, u j ^ k j), abs_le_lem_486 (u a) (k a)]

theorem witt_subspace_le_of_inf_place_exp_lem_4 (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ s := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (WittSubspaceNs1164.artin_galois_le_of_inf_place_lem_4 _ _ (Real.exp_pos s).le h)

theorem log_le_of_inf_place_lem_22 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((WittSubspaceNs1164.artin_galois_le_of_inf_place_lem_2 w _).trans (le_max_right _ _))

theorem inf_place_log_eq_of_sum_lem (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logNorm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [logNorm, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem finrank_le_lem_138 (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
  refine ⟨Real.log_nonneg (WittSubspaceNs1164.abs_ne_zero_lem_86 hx), ?_⟩
  rw [← inf_place_log_eq_of_sum_lem x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (log_le_of_inf_place_lem_22 x hx w) (Nat.cast_nonneg _)

theorem ideal_norm_ideal_log_eq_lem (x : 𝓞 F) :
    logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [logNorm, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem witt_subspace_eq_lem_1854 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logNorm (x * y) = logNorm x + logNorm y := by
  have h1 := WittSubspaceNs1164.abs_ne_zero_lem_86 hx
  have h2 := WittSubspaceNs1164.abs_ne_zero_lem_86 hy
  rw [logNorm, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    logNorm, logNorm]

theorem sum_prod_eq_lem_28 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have h j := WittSubspaceNs1164.abs_ne_zero_lem_86 (hu j)
  simp only [logNorm, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem combinatorics_graph_eq_lem_2140 (n : ℤ) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (n : 𝓞 F) = Arithmetic2.artinGaloisDef n := by
  simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.artinGaloisDef, house_intCast]

theorem finrank_log_abs_ne_zero_lem_2 (n : ℤ) : logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [logNorm, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem log_abs_le_lem_58 (n : ℤ) (hn : n ≠ 0) : Arithmetic2.artinGaloisDef n = Real.log |(n : ℝ)| := by
  rw [Arithmetic2.artinGaloisDef, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem log_abs_ne_zero_lem_10 (n : ℤ) : Real.log |(n : ℝ)| ≤ Arithmetic2.artinGaloisDef n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Arithmetic2.artinGaloisDef]
  · rw [log_abs_le_lem_58 n hn]

theorem abs_le_lem_678 (x : ℤ) (k : ℕ) : Arithmetic2.artinGaloisDef (x ^ k) ≤ k * Arithmetic2.artinGaloisDef x := by
  rw [Arithmetic2.artinGaloisDef, Arithmetic2.artinGaloisDef, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end ExplicitBounds.WittSubspaceComplexNs
