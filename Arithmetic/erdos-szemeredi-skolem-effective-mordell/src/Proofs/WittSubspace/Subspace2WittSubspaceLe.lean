module
public import Proofs.WittSubspace.Subspace2Poly118
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart7

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

private theorem witt_subspace_le_lem_1222 {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem witt_subspace_prop_lem_42 {A R : ℕ → ℕ → ℕ → ℕ} {artinGaloisDef_1328 : ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (hR : IsWittSubspaceEqPred1536 R) (hL : FinrankStruct6 artinGaloisDef_1328) (hP : InfPlaceFinPlaceSumStruct) (hSub : IsPolyDiscrFinrankExistsPred)
    (hH : IsPolyFinrankInjNeZeroPred) (hC : IsLogLePred58) : IsWittSubspaceLePred78 (wittSubspaceDef_844 A R artinGaloisDef_1328) := by
  intro n e d t hn K _ _ hd α P hnd IsPolyCoeffNatDegLePred6 k hk w i hi
  obtain ⟨h_ne_zero_hyp_1368, hAD⟩ := witt_subspace_eq_lem_3308.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [discrLogAbsDef_12] at hAD; linarith
  have h_le_hyp_902 : 0 ≤ coeffSumPolyDef e α P := by
    simp only [coeffSumPolyDef]; exact add_nonneg h_ne_zero_hyp_1368 (Finset.sum_nonneg fun l _ => (witt_subspace_eq_lem_3308.1 K _ _).1)
  set X : ℝ := 1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_mem_hyp_4110 : ((wittSubspaceDef_826 R n e d : ℝ) + 1) * X ≤ k := by
    have h := witt_subspace_le_lem_1222 (b := wittSubspaceDef_826 R n e d + 1) (by simp only [wittSubspaceDef_844]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, h_step_hyp_63158, hsupp, hsum, hy0, hu0, h_eq_hyp_8556⟩ := hSub R hR K n e d hd α P hnd IsPolyCoeffNatDegLePred6 k h_mem_hyp_4110 ⟨i, hi⟩
  obtain ⟨convexMeasureDef_642, rfl⟩ := hsupp i hi
  obtain ⟨h_lt_hyp_1910, hhy, h_mvpoly_poly_hyp_4, ⟨T, hT, h_step_hyp_44056⟩, h_le_hyp_10040, -, h_step_hyp_4904, h_step_hyp_42726⟩ :=
    hH artinGaloisDef_1328 hL K n e d hd hn α P hnd IsPolyCoeffNatDegLePred6 k m ι hinj h_step_hyp_63158
  set y := polyDef_118 α P ι k with hy
  set E := polyDef_74 e α P k with hE
  have hm1 : 1 ≤ m := convexMeasureDef_642.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ affineHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ artinGaloisDef_1328 d from Nat.cast_nonneg _]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_norm_lt_hyp_26 : wittSubspaceDef_436 (wittSubspaceDef_530 A n d t) (artinGaloisDef_1328 d) n e d t ≤ wittSubspaceDef_844 A R artinGaloisDef_1328 n e d t := by
    simp only [wittSubspaceDef_844]; omega
  have h_finrank_lt_hyp_2 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    have h := (hC _ _ (artinGaloisDef_1328 d) n e d t 1 k X E 0 (affineHeight α) 0 0 h_norm_lt_hyp_26 hk core_arithmetic_eq_lem_3242 le_rfl (by omega) hX1 h_step_hyp_4904 le_rfl
      (by linarith) h_lt_hyp_1910 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have artin_galois_eq_lem_3756 : 0 < w (y convexMeasureDef_642) := InfinitePlace.pos_iff.mpr (hy0 convexMeasureDef_642)
  have h_eq_hyp_2344 : w (y convexMeasureDef_642) ≤ infiniteNorm w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove convexMeasureDef_642
  have h_le_hyp_1950 : 0 < infiniteNorm w y := lt_of_lt_of_le artin_galois_eq_lem_3756 h_eq_hyp_2344
  set Λ := Real.log (infiniteNorm w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    rcases le_or_gt Λ 0 with h_le_hyp_6862 | h_le_hyp_6862
    · linarith
    have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : infiniteNorm w y = w (∑ l, y l) := by
        simp only [infiniteNorm, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_le_hyp_6862
      exact lt_irrefl _ h_le_hyp_6862
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have h_step_hyp_57016 := hC _ _ (artinGaloisDef_1328 d) n e d t m k X E 0 (affineHeight α) (affineHeight y) (Real.log (finPlaceIdealNormIdealDef_4 T)) h_norm_lt_hyp_26 hk core_arithmetic_eq_lem_3242 hm1 hmn
      hX1 h_step_hyp_4904 le_rfl (by linarith) h_lt_hyp_1910 hhy h_mvpoly_poly_hyp_4 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * infPlaceFinPlaceDiscrDef (wittSubspaceDef_928 (K := K) m) <
        affineHeight (fun j : Fin m => x j.succ) := by
      rw [hxs, witt_subspace_eq_lem_2378 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ wittSubspaceDef_530 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ wittSubspaceDef_530 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (wittSubspaceDef_530 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < affineHeight y := h_step_hyp_57016.1 matrix_linear_eq_zero_lem_508
    obtain ⟨h_eq_hyp_2504, IsArtinGaloisExistsPred252, h_step_hyp_39358, h_eventually_hyp_130⟩ := hP K m matrix_linear_eq_zero_lem_508 y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) matrix_linear_eq_zero_lem_508 K hd x hx0 h_eq_hyp_8556 hAs T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358
    rw [hxs] at hs1
    have h_det_mem_hyp : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_det_mem_hyp] at h_eventually_hyp_130 hs1
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by exact_mod_cast core_arithmetic_eq_lem_3242
    have h_le_hyp_5720 : (d : ℝ) ≠ 0 := core_arithmetic_exists_lem_828.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * affineHeight y = m * affineHeight y + affineHeight y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_828.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have matrix_linear_eq_lem_9940 : (d : ℝ) * (affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / d)) =
          d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left h_le_hyp_6862.le InfinitePlace.one_le_mult
    linarith [h_step_hyp_57016.2]
  have key : w (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(d * E)) ≤ infiniteNorm w y := by
    have h1 : w (y convexMeasureDef_642) = w ((P (ι convexMeasureDef_642)).eval (k : K)) * w (α (ι convexMeasureDef_642)) ^ k := by
      simp only [hy, polyDef_118, map_mul, map_pow]
    calc w (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι convexMeasureDef_642)) ^ k * w ((P (ι convexMeasureDef_642)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_le_hyp_10040 w convexMeasureDef_642) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y convexMeasureDef_642) := by rw [h1]; ring
      _ ≤ infiniteNorm w y := h_eq_hyp_2344
  have hwu : w (∑ l, y l) = infiniteNorm w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_le_hyp_1950 hu)]; field_simp
  rw [hwu]
  calc w (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α)
      ≤ w (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι convexMeasureDef_642)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ infiniteNorm w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem witt_subspace_prop_lem_308 {A R : ℕ → ℕ → ℕ → ℕ} {artinGaloisDef_1328 : ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (hR : IsWittSubspaceEqPred1536 R) (hL : FinrankStruct6 artinGaloisDef_1328) (hP : InfPlaceFinPlaceSumStruct2) (hSub : IsPolyDiscrFinrankExistsPred)
    (hH : IsPolyFinrankInjNeZeroPred) (hC : IsLogLePred58) : IsWittSubspaceLePred36 (wittSubspaceDef_844 A R artinGaloisDef_1328) := by
  intro n e d t hn K _ _ hd α P hnd IsPolyCoeffNatDegLePred6 v k hk i hi
  obtain ⟨h_ne_zero_hyp_1368, hAD⟩ := witt_subspace_eq_lem_3308.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [discrLogAbsDef_12] at hAD; linarith
  have h_le_hyp_902 : 0 ≤ coeffSumPolyDef e α P := by
    simp only [coeffSumPolyDef]; exact add_nonneg h_ne_zero_hyp_1368 (Finset.sum_nonneg fun l _ => (witt_subspace_eq_lem_3308.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with h_tot_deg_le_hyp_96
  have h_mem_hyp_2608 : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_mem_hyp_4110 : ((wittSubspaceDef_826 R n e d : ℝ) + 1) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := witt_subspace_le_lem_1222 (b := wittSubspaceDef_826 R n e d + 1) (by simp only [wittSubspaceDef_844]; omega) (by linarith) hk
    push_cast at h
    have h' : ((wittSubspaceDef_826 R n e d : ℝ) + 1) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) ≤
        ((wittSubspaceDef_826 R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, h_step_hyp_63158, hsupp, hsum, hy0, hu0, h_eq_hyp_8556⟩ := hSub R hR K n e d hd α P hnd IsPolyCoeffNatDegLePred6 k h_mem_hyp_4110 ⟨i, hi⟩
  obtain ⟨convexMeasureDef_642, rfl⟩ := hsupp i hi
  obtain ⟨h_lt_hyp_1910, hhy, h_mvpoly_poly_hyp_4, ⟨T, hT, h_step_hyp_44056⟩, -, h_step_hyp_62280, h_step_hyp_4904, h_step_hyp_42726⟩ :=
    hH artinGaloisDef_1328 hL K n e d hd hn α P hnd IsPolyCoeffNatDegLePred6 k m ι hinj h_step_hyp_63158
  set y := polyDef_118 α P ι k with hy
  set E := polyDef_74 e α P k with hE
  have hm1 : 1 ≤ m := convexMeasureDef_642.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ affineHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ artinGaloisDef_1328 d from Nat.cast_nonneg _]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_le_hyp_11712 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 h_mem_hyp_2608]
  have h_step_hyp_43178 : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 h_mem_hyp_2608]
  have h_norm_lt_hyp_26 : wittSubspaceDef_436 (wittSubspaceDef_530 A n d t) (artinGaloisDef_1328 d) n e d t ≤ wittSubspaceDef_844 A R artinGaloisDef_1328 n e d t := by
    simp only [wittSubspaceDef_844]; omega
  have h_finrank_lt_hyp_2 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    have h := (hC _ _ (artinGaloisDef_1328 d) n e d t 1 k X E 0 (affineHeight α) 0 0 h_norm_lt_hyp_26 hk core_arithmetic_eq_lem_3242 le_rfl (by omega) hX1 h_step_hyp_4904 le_rfl
      (by linarith) h_lt_hyp_1910 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have artin_galois_eq_lem_3756 : 0 < v (y convexMeasureDef_642) := FinitePlace.pos_iff.mpr (hy0 convexMeasureDef_642)
  have h_eq_hyp_2344 : v (y convexMeasureDef_642) ≤ finiteNorm v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove convexMeasureDef_642
  have h_le_hyp_1950 : 0 < finiteNorm v y := lt_of_lt_of_le artin_galois_eq_lem_3756 h_eq_hyp_2344
  set Λ := Real.log (finiteNorm v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    rcases le_or_gt Λ 0 with h_le_hyp_6862 | h_le_hyp_6862
    · linarith
    have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : finiteNorm v y = v (∑ l, y l) := by
        simp only [finiteNorm, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_le_hyp_6862
      exact lt_irrefl _ h_le_hyp_6862
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨h_eq_hyp_2504, IsArtinGaloisExistsPred252, h_step_hyp_39358, h_eventually_hyp_130, hnorm⟩ := hP K m matrix_linear_eq_zero_lem_508 y hy0 hu0 T hT v
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by exact_mod_cast core_arithmetic_eq_lem_3242
    have h_le_hyp_5720 : (d : ℝ) ≠ 0 := core_arithmetic_exists_lem_828.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h_step_hyp_41574 : Y ≤ 4 * d * m * Y := by
      have h_le_hyp_13298 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
      have h_le_hyp_6364 : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left h_mem_hyp_2608 h_le_hyp_6364
    have h_step_hyp_57016 := hC _ _ (artinGaloisDef_1328 d) n e d t m k X E Y (affineHeight α) (affineHeight y) (Real.log (finPlaceIdealNormIdealDef_4 (insert v T))) h_norm_lt_hyp_26 hk
      core_arithmetic_eq_lem_3242 hm1 hmn hX1 h_step_hyp_4904 h_mem_hyp_2608 h_step_hyp_43178 h_lt_hyp_1910 hhy h_mvpoly_poly_hyp_4 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * infPlaceFinPlaceDiscrDef (wittSubspaceDef_928 (K := K) m) <
        affineHeight (fun j : Fin m => x j.succ) := by
      rw [hxs, witt_subspace_eq_lem_2378 K m]
      have hle : A m d (4 * d * (t + 1)) ≤ wittSubspaceDef_530 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ wittSubspaceDef_530 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (wittSubspaceDef_530 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < affineHeight y := h_step_hyp_57016.1 matrix_linear_eq_zero_lem_508
    have hs1 := hS m d (4 * d * (t + 1)) matrix_linear_eq_zero_lem_508 K hd x hx0 h_eq_hyp_8556 hAs _ h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358
    rw [hxs] at hs1
    have h_det_mem_hyp : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_det_mem_hyp] at h_eventually_hyp_130 hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * affineHeight y = m * affineHeight y + affineHeight y / q := by ring
      linarith
    have h2 : Λ ≤ d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_828.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have matrix_linear_eq_lem_9940 : (d : ℝ) * (affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 (insert v T)) / d)) =
          d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 (insert v T)) := by field_simp
      linarith
    linarith [h_step_hyp_57016.2]
  have key : v (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(d * E)) ≤ finiteNorm v y := by
    have h1 : v (y convexMeasureDef_642) = v ((P (ι convexMeasureDef_642)).eval (k : K)) * v (α (ι convexMeasureDef_642)) ^ k := by
      simp only [hy, polyDef_118, map_mul, map_pow]
    calc v (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι convexMeasureDef_642)) ^ k * v ((P (ι convexMeasureDef_642)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_step_hyp_62280 v convexMeasureDef_642) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y convexMeasureDef_642) := by rw [h1]; ring
      _ ≤ finiteNorm v y := h_eq_hyp_2344
  have hvu : v (∑ l, y l) = finiteNorm v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_le_hyp_1950 hu)]; field_simp
  rw [hvu]
  calc v (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α)
      ≤ v (α (ι convexMeasureDef_642)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι convexMeasureDef_642)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ finiteNorm v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem witt_subspace_prop_lem_16 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) (hP : InfPlaceFinPlaceSumStruct)
    (hSub : IsPolyDiscrFinrankExistsPred) (hH : IsPolyFinrankInjNeZeroPred) (hC : IsLogLePred58) : IsWittSubspaceExistsPred26 :=
  fun n e d t hn => ⟨_, witt_subspace_prop_lem_42 hS (core_arithmetic_prop_lem_3758 hS)
    finrank_lt_lem_6 hP hSub hH hC n e d t hn⟩

theorem witt_subspace_prop_lem_388 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) (hP : InfPlaceFinPlaceSumStruct2)
    (hSub : IsPolyDiscrFinrankExistsPred) (hH : IsPolyFinrankInjNeZeroPred) (hC : IsLogLePred58) : IsWittSubspaceExistsPred308 :=
  fun n e d t hn => ⟨_, witt_subspace_prop_lem_308 hS (core_arithmetic_prop_lem_3758 hS)
    finrank_lt_lem_6 hP hSub hH hC n e d t hn⟩

private theorem witt_subspace_eq_of_computable_lem_4 {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have core_arithmetic_exists_lem_630 : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (computable_eq_lem_58 0) core_arithmetic_exists_lem_630.to₂).of_eq fun a =>
    (core_arithmetic_eq_lem_23534 (fun m => F (a, m)) (g a + 1)).symm

theorem witt_subspace_eq_of_computable_lem_2 {A R : ℕ × ℕ × ℕ → ℕ} {artinGaloisDef_1328 : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable artinGaloisDef_1328) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      wittSubspaceDef_844 (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) artinGaloisDef_1328 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_mem_hyp_3848 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (hd.comp Computable.fst)) (mvpoly_poly_deriv_exists_lem_52 (ht.comp Computable.fst) (computable_eq_lem_58 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => wittSubspaceDef_530 (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (witt_subspace_eq_of_computable_lem_4 h_mem_hyp_3848 hn).of_eq fun p => rfl
  have h_step_hyp_46990 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => wittSubspaceDef_826 (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (witt_subspace_eq_of_computable_lem_4 h_step_hyp_46990 hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => artinGaloisDef_1328 p.2.2.1 := hc.comp hd
  have core_arithmetic_eq_lem_23628 : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * artinGaloisDef_1328 p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 6) hc') (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))) hd) (computable_eq_lem hn (computable_eq_lem_58 3))
  have hB1 := matrix_det_eq_zero_lem_2 core_arithmetic_eq_lem_23628 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) he)
  have val_fld_2436 := matrix_det_eq_zero_lem_2 core_arithmetic_eq_lem_23628 he
  have hp1 := mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hB1) (computable_eq_lem val_fld_2436 (computable_eq_lem_58 2))) (computable_eq_lem_58 1)
  have h_eq_hyp_8044 := mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hc' hS) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hc') (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) he))
  have h_step_hyp_57020 := matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hc') he
  have hp2 := mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) h_eq_hyp_8044) (computable_eq_lem h_step_hyp_57020 (computable_eq_lem_58 2))) (computable_eq_lem_58 1)
  exact (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hp1 hp2) hM) (computable_eq_lem_58 1)).of_eq fun p => rfl

theorem witt_subspace_prop_lem_776 (hS : IsComputableExistsPred38) (hP : InfPlaceFinPlaceSumStruct) (hSub : IsPolyDiscrFinrankExistsPred)
    (hH : IsPolyFinrankInjNeZeroPred) (hC : IsLogLePred58) : IsComputableExistsPred182 := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_le_hyp_12520 := computable_eq_lem_144 _ IsFinPlaceLePred2 (computable_eq_lem_748 A hA) computable_eq_lem_558
  exact ⟨_, witt_subspace_eq_of_computable_lem_2 hA h_le_hyp_12520 computable_eq_lem_558,
    witt_subspace_prop_lem_42 hW (core_arithmetic_prop_lem_3758 hW) finrank_lt_lem_6 hP hSub hH hC⟩

theorem witt_subspace_prop_lem_708 (hS : IsComputableExistsPred38) (hP : InfPlaceFinPlaceSumStruct2) (hSub : IsPolyDiscrFinrankExistsPred)
    (hH : IsPolyFinrankInjNeZeroPred) (hC : IsLogLePred58) : IsComputableExistsPred96 := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_le_hyp_12520 := computable_eq_lem_144 _ IsFinPlaceLePred2 (computable_eq_lem_748 A hA) computable_eq_lem_558
  exact ⟨_, witt_subspace_eq_of_computable_lem_2 hA h_le_hyp_12520 computable_eq_lem_558,
    witt_subspace_prop_lem_308 hW (core_arithmetic_prop_lem_3758 hW) finrank_lt_lem_6 hP hSub
      hH hC⟩

end Arithmetic2.Roth.Subspace2
