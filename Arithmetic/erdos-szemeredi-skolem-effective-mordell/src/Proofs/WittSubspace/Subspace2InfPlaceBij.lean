module
public import Proofs.WittSubspace.Subspace2NormExistsPred8
import Proofs.AbelianHeights.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2FinrankLt16
import Proofs.AbelianHeights.Subspace2LogHeightEq
import Proofs.WittSubspace.Subspace2WittSubspaceEqPart6

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

private theorem inf_place_bij_eq_lem {K : Type} [Field K] [NumberField K] (τ : K →+* K) :
    Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

private theorem inf_place_prop_of_prod_lem_18 {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (x : K) :
    ∏ w : InfinitePlace K, max (w (e x)) 1 ^ w.mult =
      ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
  let E : InfinitePlace K ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K)
      invFun := fun w => w.comap (e.symm : K →+* K)
      left_inv := fun w => InfinitePlace.ext _ _ fun y => by simp
      right_inv := fun w => InfinitePlace.ext _ _ fun y => by simp }
  refine Fintype.prod_equiv E _ _ fun w => ?_
  have hm : (w.comap (e : K →+* K)).mult = w.mult := by
    unfold InfinitePlace.mult
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mp h1) h2
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mpr h2) h1
    · rfl
  change _ = max ((w.comap (e : K →+* K)) x) 1 ^ (w.comap (e : K →+* K)).mult
  rw [hm, InfinitePlace.comap_apply]
  rfl

private theorem witt_subspace_eq_lem_1176 (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

private theorem fin_place_finite_of_ideal_lem {K : Type} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 =
      ((Ideal.span (Set.range ![(n : 𝓞 K), a])).absNorm : ℝ)⁻¹ /
        ∏ᶠ v : FinitePlace K, v (n : K) := by
  have h_ne_zero_hyp_1976 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have haK : (a : K) ≠ 0 := by rw [← ha]; exact mul_ne_zero h_ne_zero_hyp_1976 hx
  have core_arithmetic_eq_lem_15176 : ∀ i, ((![(n : 𝓞 K), a] i : 𝓞 K) : K) ≠ 0 := fun i => by
    fin_cases i
    · simpa using h_ne_zero_hyp_1976
    · simpa using haK
  have coeff_ne_zero_of_val_lem : ![(n : 𝓞 K), a] ≠ 0 := fun h => core_arithmetic_eq_lem_15176 0 (by rw [h]; simp)
  have mvpoly_poly_tot_deg_le_lem_206 := absNorm_mul_finprod_finitePlace_eq_one coeff_ne_zero_of_val_lem
  have matrix_linear_exists_lem_288 : ∀ v : FinitePlace K, max (v x) 1 =
      (⨆ i, v ((![(n : 𝓞 K), a] i : 𝓞 K) : K)) / v (n : K) := fun v => by
    have hpos : 0 < v (n : K) := FinitePlace.pos_iff.mpr h_ne_zero_hyp_1976
    rw [witt_subspace_eq_lem_1176, eq_div_iff hpos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ha, map_mul]
    push_cast
    rw [mul_comm, mul_max_of_nonneg _ _ hpos.le, mul_one, max_comm]
  simp_rw [matrix_linear_exists_lem_288]
  rw [finprod_div_distrib (.iSup fun i => FinitePlace.hasFiniteMulSupport (core_arithmetic_eq_lem_15176 i))
    (FinitePlace.hasFiniteMulSupport h_ne_zero_hyp_1976), eq_inv_of_mul_eq_one_right mvpoly_poly_tot_deg_le_lem_206]

private theorem ideal_eq_lem_426 {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (s : Set (𝓞 K)) :
    (Ideal.span (RingOfIntegers.mapRingEquiv e '' s)).absNorm = (Ideal.span s).absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (by rw [Ideal.map_span]; rfl)).toEquiv.symm

private theorem witt_subspace_eq_lem_328 {K : Type} [Field K] [NumberField K] (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set a' : 𝓞 K := RingOfIntegers.mapRingEquiv e a
  have h_step_hyp_52752 : (n : K) * e x = a' := by
    rw [← map_natCast e n, ← map_mul, hna]
    rfl
  have hex : e x ≠ 0 := (map_ne_zero e).mpr hx
  have hrange : Set.range ![(n : 𝓞 K), a'] =
      RingOfIntegers.mapRingEquiv e '' Set.range ![(n : 𝓞 K), a] := by
    rw [← Set.range_comp]
    congr 1
    funext i
    fin_cases i
    · simp
    · rfl
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, inf_place_prop_of_prod_lem_18,
    fin_place_finite_of_ideal_lem hex hn h_step_hyp_52752, fin_place_finite_of_ideal_lem hx hn hna, hrange, ideal_eq_lem_426]

private theorem witt_subspace_eq_lem_2740 (hB : LogHeightFinrankStruct26) {K : Type} [Field K] [NumberField K]
    (τ : K →+* K) (y : K) : wittSubspaceDef_416 (τ y) = wittSubspaceDef_416 y := by
  rw [hB.1, hB.1, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  have := witt_subspace_eq_lem_328 (RingEquiv.ofBijective τ (inf_place_bij_eq_lem τ)) y
  rw [← this]
  rfl

private theorem log_lt_lem_20 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem witt_subspace_eq_lem_3232 : FinrankNormStruct := by
  intro K _ _ σ τ hστ a b h ha hb h_mem_hyp_2864 h_tendsto_hyp_68 hlt
  have hB := abelian_heights_eq_lem_248
  have h_mem_hyp_444 := abelian_heights_eq_lem_3038 hB K
  have IsConvexMeasureExistsPred82 := log_height_eq_lem_18 hB K
  have hτ : ∀ y : K, wittSubspaceDef_416 (τ y) = wittSubspaceDef_416 y := witt_subspace_eq_lem_2740 hB τ
  have hinv : ∀ y : K, wittSubspaceDef_416 y⁻¹ = wittSubspaceDef_416 y := fun y => by
    have := IsConvexMeasureExistsPred82 y (-1)
    simpa using this
  have matrix_linear_le_lem_796 : wittSubspaceDef_416 (1 : K) = 0 := by
    have := IsConvexMeasureExistsPred82 (1 : K) 0
    simpa using this
  have h_step_hyp_23276 : wittSubspaceDef_416 (-1 : K) = 0 := by
    have := IsConvexMeasureExistsPred82 (-1 : K) 2
    norm_num [matrix_linear_le_lem_796] at this
    linarith
  set d : ℕ := Module.finrank ℚ K
  set x : K := a * τ a * (b * τ b)⁻¹ with h_step_hyp_6264
  set β : K := x + -1 with h_step_hyp_31898
  have h_step_hyp_57952 : wittSubspaceDef_416 β ≤ 4 * h + Real.log 2 := by
    have h1 := (h_mem_hyp_444 x (-1)).2
    have h2 := (h_mem_hyp_444 (a * τ a) (b * τ b)⁻¹).1
    have h3 := (h_mem_hyp_444 a (τ a)).1
    have h4 := (h_mem_hyp_444 b (τ b)).1
    rw [hinv] at h2
    rw [hτ] at h3 h4
    rw [h_step_hyp_23276] at h1
    linarith
  set A : ℝ := ‖σ a‖
  set B : ℝ := ‖σ b‖
  have hA : 0 ≤ A := norm_nonneg _
  have h_lt_hyp_1470 : 0 < B := lt_of_le_of_lt hA hlt
  have hsq : ∀ y : K, σ (y * τ y) = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [map_mul, hστ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_step_hyp_20204 : σ β = ((A ^ 2 / B ^ 2 - 1 : ℝ) : ℂ) := by
    rw [h_step_hyp_31898, h_step_hyp_6264, map_add, map_mul, map_inv₀, hsq, hsq, map_neg, map_one]
    push_cast
    ring
  have hr : A ^ 2 / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hlt hA two_ne_zero
  have h_norm_hyp_104 : ‖σ β‖ = 1 - A ^ 2 / B ^ 2 := by
    rw [h_step_hyp_20204, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    intro h0
    have : ‖σ β‖ = 0 := by rw [h0, map_zero, norm_zero]
    linarith
  have hL := witt_subspace_eq_lem_2784 K σ β h_ne_zero_hyp_1696
  change Real.exp (-((d : ℝ) * wittSubspaceDef_416 β)) ≤ ‖σ β‖ at hL
  set N : ℕ := d * (4 * h + 1) with h_step_hyp_57466
  have h_step_hyp_5782 : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h_step_hyp_50158 : (d : ℝ) * wittSubspaceDef_416 β ≤ N * Real.log 3 := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
    have h_log_le_hyp_540 := log_lt_lem_20
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN : (N : ℝ) = d * (4 * h + 1) := by rw [h_step_hyp_57466]; push_cast; ring
    rw [hN]
    have : wittSubspaceDef_416 β ≤ (4 * h + 1) * Real.log 3 := by nlinarith
    calc (d : ℝ) * wittSubspaceDef_416 β ≤ d * ((4 * h + 1) * Real.log 3) :=
          mul_le_mul_of_nonneg_left this hd
      _ = d * (4 * h + 1) * Real.log 3 := by ring
  have hε : 1 / (3 : ℝ) ^ N ≤ 1 - A ^ 2 / B ^ 2 := by
    rw [← h_norm_hyp_104, h_step_hyp_5782, one_div, ← Real.exp_neg]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg h_step_hyp_50158)) hL
  set t : ℝ := 1 / (3 : ℝ) ^ N with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by
    rw [h_step_hyp_45322, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA2 : A ^ 2 ≤ (1 - t) * B ^ 2 := by
    have h' : t * B ^ 2 ≤ (1 - A ^ 2 / B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg B)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
    rw [sub_mul, one_mul]
    linarith
  have hgoal : (1 - 1 / (linearRecurrenceDef_52 d h : ℝ)) = 1 - t / 2 := by
    rw [h_step_hyp_45322, linearRecurrenceDef_52]
    push_cast
    ring
  change A ≤ (1 - 1 / (linearRecurrenceDef_52 d h : ℝ)) * B
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  have hc : 0 ≤ (1 - t / 2) * B := by nlinarith
  nlinarith [mul_self_lt_mul_self hc hcon]

end Arithmetic2.Roth.Subspace2
