module

public import Proofs.CoreArithmetic.PairAbsZmodZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Pair

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem combinatorics_graph_eq_lem_1920 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (matrixDef_820 r s) := by
  have hU : (matrixDef_820 r s).IsUpperTriangular := by
    intro i l hli
    simp only [matrixDef_820]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [matrixDef_820]

theorem zmod_eq_lem_1144 {m : ℕ} [NeZero m] (s : ZMod m) {Z : towerBound → Fin (r + 1) → ZMod m} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 fun o => sumDef_528 s (Z o) := by
  have hs : Function.Surjective (matrixDef_820 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (combinatorics_graph_eq_lem_1920 r s)
  exact IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (Matrix.mulVecLin (matrixDef_820 r s)).toAddMonoidHom hs)


theorem lin_indep_zmod_eq_lem_10 {m : ℕ} [NeZero m] {E : towerBound → Φ × Fin (r + 1) → ZMod m} (hE : MatrixLinearNs1134 E) (φ : Φ) :
    MatrixLinearNs1134 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (convex_measure_prop_of_surj_lem_8 f hf)

theorem combinatorics_graph_eq_of_zmod_lem_72 {m : ℕ} [NeZero m] {E : towerBound → Φ × Fin (r + 1) → ZMod m} (hE : MatrixLinearNs1134 E) (φ : Φ) :
    MatrixLinearNs1134 fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (lin_indep_zmod_eq_lem_10 hE φ).comp (convex_measure_prop_of_surj_lem_8 f hf)

theorem zmod_eq_of_prime_lem_80 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : AbsAbsStruct r)
    (Z : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).convexMeasureDef_4 (IsAbsZmodPropPred8 (w.sys P h) n b Z (some u)) =
      w.ideal_mem_of_mvpoly_poly_lem P n b (fun i o => sumDef_528 (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [IsAbsZmodPropPred8, zmodZmodDef_46, Cone.ideal_mem_of_mvpoly_poly_lem, CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, CombinatoricsGraphNs232.cone_2, h, ↓reduceDIte]
  exact AnalyticZeroFree.convex_measure_eq_lem_4208 (w.core P) _ _

theorem combinatorics_graph_eq_of_prime_zmod_lem_10 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : AbsAbsStruct r)
    (Z : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).convexMeasureDef_4 (IsAbsZmodPropPred8 (w.sys P h) n b Z none) = w.ideal_mem_of_mvpoly_poly_lem P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [IsAbsZmodPropPred8, zmodDef_228, Cone.ideal_mem_of_mvpoly_poly_lem, CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, CombinatoricsGraphNs232.cone_2, h, ↓reduceDIte]
  exact AnalyticZeroFree.convex_measure_eq_lem_4208 (w.core P) _ _

theorem combinatorics_graph_prop_of_prime_zmod_lem_6 (P : Nat.Primes) (n : ℕ) (v : Node2) (a : Φ → AbsAbsStruct r)
    (ha : ∀ φ i, ConvexMeasureNs1910 n (a φ i)) {ϱ : ℝ} (h_lt_hyp_82 : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') {t : ℝ} (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (core_arithmetic_eq_lem_1284 : (r + 1) * t ≤ 1) (ht : ∀ α, card_abs_prod_le_lem (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).convexMeasureDef_4 (primeZmodDef_22 (w := w) P n a E v)) ((w.core P).convexMeasureDef_4 (primeZmodDef_22 (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * artinGaloisDef_72 ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ artinGaloisDef_72 s h := fun _ _ => Real.sqrt_nonneg _
  have h_step_hyp_35156 : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * artinGaloisDef_72 ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (h_lt_hyp_82 φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * artinGaloisDef_72 ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * artinGaloisDef_72 ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [primeZmodDef_22, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => h_step_hyp_35156 φ
  simp only [primeZmodDef_22, h, ↓reduceDIte, AnalyticZeroFree.convex_measure_eq_lem_4208 (w.core P)]
  refine (sum_le_lem_206 _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), card_abs_prod_le_lem (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have core_arithmetic_eq_lem_7230 : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      card_abs_prod_le_lem (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((sum_exists_lem_126 _ _).trans ?_)
    · by_contra coeff_ne_zero_of_val_lem
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact coeff_ne_zero_of_val_lem ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), card_abs_prod_le_lem (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have h_ne_zero_hyp_1770 : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [combinatorics_graph_eq_of_prime_zmod_lem_10 P h, combinatorics_graph_eq_of_prime_zmod_lem_10 P h]
    have := w.log_card_le_of_prime_zmod_lem P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => h_lt_hyp_82 φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (lin_indep_zmod_eq_lem_10 hE φ) (lin_indep_zmod_eq_lem_10 h_exp_le_hyp_114 φ) h_ne_zero_hyp_1770 core_arithmetic_eq_lem_1284
      (fun i => core_arithmetic_eq_lem_7230 (fun z => z) i)
    simpa using this
  | some u =>
    rw [zmod_eq_of_prime_lem_80 P h, zmod_eq_of_prime_lem_80 P h]
    have := w.log_card_le_of_prime_zmod_lem P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => h_lt_hyp_82 φ i m μ)
      (E := fun i o => sumDef_528 (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => sumDef_528 (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (zmod_eq_lem_1144 _ (lin_indep_zmod_eq_lem_10 hE φ)) (zmod_eq_lem_1144 _ (lin_indep_zmod_eq_lem_10 h_exp_le_hyp_114 φ)) h_ne_zero_hyp_1770 core_arithmetic_eq_lem_1284
      (fun i => core_arithmetic_eq_lem_7230 (fun z => sumDef_528 (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem combinatorics_graph_le_lem_840 {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le val_fld_5822 hx
  linarith

theorem schemes_curves_mem_lem_232 {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := combinatorics_graph_le_lem_840 hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add val_fld_2864]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg val_fld_2864.le _)

theorem combinatorics_graph_le_lem_2408 {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg val_fld_2864.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ val_fld_2864, ← Real.rpow_add_one val_fld_2864.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le val_fld_2864.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul val_fld_2864.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add val_fld_2864]; norm_num
    rw [e2] at hs
    have matrix_linear_eq_lem_9940 : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub val_fld_2864, Real.rpow_add val_fld_2864, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [matrix_linear_eq_lem_9940]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add val_fld_2864, ← ha]; exact hW
  have mvpoly_poly_eq_lem_1986 := schemes_curves_mem_lem_232 (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have polynomial_rings_eq_lem_4406 := schemes_curves_mem_lem_232 (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg val_fld_2864.le (-(4 : ℝ))
  linarith

theorem norm_le_of_poly_log_height_lem {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ val_fld_2864, ← Real.rpow_add_one val_fld_2864.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le val_fld_2864.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul val_fld_2864.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem combinatorics_graph_le_lem_1028 {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (h_le_hyp_8702 : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := norm_le_of_poly_log_height_lem hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub val_fld_2864, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add val_fld_2864]
    field_simp
    ring
  have b := schemes_curves_mem_lem_232 (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 h_le_hyp_8702.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem combinatorics_graph_le_lem_238 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have matrix_linear_eq_lem_8308 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [matrix_linear_eq_lem_8308]
  have mvpoly_poly_eq_lem_1986 := schemes_curves_mem_lem_232 (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem combinatorics_graph_le_lem_1036 {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hh : h ≤ a) : artinGaloisDef_72 t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold artinGaloisDef_72
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul val_fld_2864.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow matrix_linear_exists_lem_1318 ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul val_fld_2864.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh infPlaceFinPlaceDiscrDef (Real.rpow_nonneg val_fld_2864.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add val_fld_2864]
  have mvpoly_poly_eq_lem_1986 := schemes_curves_mem_lem_232 (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have polynomial_rings_eq_lem_4406 := schemes_curves_mem_lem_232 (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg val_fld_2864.le (-(42 : ℝ))
  linarith

theorem combinatorics_graph_le_lem_2548 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have matrix_linear_eq_lem_8308 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [matrix_linear_eq_lem_8308]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add val_fld_2864, Real.rpow_sub val_fld_2864, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le, mul_assoc, ← Real.rpow_add val_fld_2864]
    norm_num
  have mvpoly_poly_eq_lem_1986 := schemes_curves_mem_lem_232 (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have polynomial_rings_eq_lem_4406 := schemes_curves_mem_lem_232 (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have polynomial_rings_eq_lem_3516 := schemes_curves_mem_lem_232 (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end ArtinDedekindLSeries.Pair
