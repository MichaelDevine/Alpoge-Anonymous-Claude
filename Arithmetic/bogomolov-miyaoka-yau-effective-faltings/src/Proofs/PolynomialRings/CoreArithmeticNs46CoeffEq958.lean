import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1790CoreArithmeticNs3636
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs860CombinatoricsGraphSum

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
open Arithmetic2.MilnorWood.Genus HahnSeries CoreArithmeticNs1790 CoreArithmeticNs3922 CombinatoricsGraphNs860

variable {R : Type} [CommRing R]

private theorem coeff_eq_lem_958 (x : R⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem coeff_eq_lem_848 (k : ℤ) (Q : PowerSeries R) (n : ℕ) :
    (single k 1 * ofPowerSeries ℤ R Q).coeff ((n : ℤ) + k) = PowerSeries.coeff n Q := by
  rw [coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]

private theorem coeff_eq_zero_lem_286 (k : ℤ) (Q : PowerSeries R) {n : ℤ} (hn : n < k) :
    (single k 1 * ofPowerSeries ℤ R Q).coeff n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul, ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨j, hj⟩
  simp at hj
  omega

private theorem polynomial_rings_eq_lem_872 (a : ℕ) :
    (single (1 : ℤ) (1 : R)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem mvpoly_poly_supp_mem_lem_36 {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} {Y Z : PowerSeries R}
    (h_eq_hyp_3080 : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ R Y) (h_eq_hyp_194 : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Z)
    (hF : IsMvpolyPolySuppLtPred4 a b F) :
    ofPowerSeries ℤ R (Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      single (1 : ℤ) 1 ^ (a * b) * MvPolynomial.aeval ![y, z] F := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : R) with hs
  have hY : ofPowerSeries ℤ R Y = s ^ a * y := by
    rw [h_eq_hyp_3080, ← mul_assoc, polynomial_rings_eq_lem_872, one_mul]
  have IsConvexMeasureExistsPred82 : ofPowerSeries ℤ R Z = s ^ b * z := by
    rw [h_eq_hyp_194, ← mul_assoc, polynomial_rings_eq_lem_872, one_mul]
  have hX : ofPowerSeries ℤ R PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have h_poly_hyp_84 : MvPolynomial.aeval ![y, z] F =
      z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap R R⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) := by
    conv_lhs => rw [hFH]
    rw [map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  rw [map_add, map_sub, map_sum, map_pow, map_pow, hY, IsConvexMeasureExistsPred82]
  have h_abs_hyp_36 : ∀ m ∈ H.support, ofPowerSeries ℤ R (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap R R⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, IsConvexMeasureExistsPred82, ofPowerSeries_C, matrix_linear_le_lem_1900,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum, h_poly_hyp_84, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
  ring

private theorem polynomial_rings_iff_lem_186 {a b : ℕ} {t : R} (hat : a * t = 1) {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) (hF : IsMvpolyPolySuppLtPred4 a b F) :
    MvPolynomial.aeval ![y, z] F = 0 ↔
      coreArithmeticDef_2644 a b t (PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)))
        (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff
        (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0) (fun m => m 1)
        (PowerSeries.mk (fun n : ℕ => z.coeff (n + -(b : ℤ))) - 1) =
        PowerSeries.mk (fun n : ℕ => z.coeff (n + -(b : ℤ))) - 1 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with h_step_hyp_54166
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with h_step_hyp_32496
  have h_eq_hyp_3080 := coeff_eq_lem_958 y (-(a : ℤ)) hy.2
  have h_eq_hyp_194 := coeff_eq_lem_958 z (-(b : ℤ)) hz.2
  have hrel := mvpoly_poly_supp_mem_lem_36 h_eq_hyp_3080 h_eq_hyp_194 hF
  set S := ∑ m ∈ H.support, PowerSeries.C (H.coeff m) * PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) *
    Y ^ m 0 * Z ^ m 1 with hS
  have hunit : single (-((a * b : ℕ) : ℤ)) (1 : R) * single (1 : ℤ) 1 ^ (a * b) = 1 := by
    rw [mul_comm, polynomial_rings_eq_lem_872]
  have witt_subspace_eq_zero_lem_174 : MvPolynomial.aeval ![y, z] F = 0 ↔ Z ^ a - Y ^ b + S = 0 := by
    constructor
    · intro h
      apply ofPowerSeries_injective (Γ := ℤ)
      rw [hrel, h, mul_zero, map_zero]
    · intro h
      rw [h, map_zero] at hrel
      calc MvPolynomial.aeval ![y, z] F
          = single (-((a * b : ℕ) : ℤ)) (1 : R) * (single (1 : ℤ) 1 ^ (a * b) * MvPolynomial.aeval ![y, z] F) := by
            rw [← mul_assoc, hunit, one_mul]
        _ = 0 := by rw [← hrel, mul_zero]
  rw [witt_subspace_eq_zero_lem_174]
  unfold coreArithmeticDef_2644
  rw [add_sub_cancel]
  set P := Z - 1 with hP
  set T := ∑ j ∈ Finset.range a, (Z ^ j - 1) with hT
  set Q := (Y ^ b - 1) - P * T - S with hQ
  have h_eq_hyp_9550 : Z ^ a - 1 = P * ((a : PowerSeries R) + T) := by
    rw [hT, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hP,
      add_sub_cancel, mul_comm]
    exact (geom_sum_mul Z a).symm
  have hE : Z ^ a - Y ^ b + S = (a : PowerSeries R) * P - Q := by
    rw [hQ]
    linear_combination h_eq_hyp_9550
  have core_arithmetic_prop_lem_2528 : PowerSeries.C t * (a : PowerSeries R) = 1 := by
    rw [← map_natCast PowerSeries.C, ← map_mul, mul_comm, hat, map_one]
  rw [hE]
  constructor
  · intro h
    have hQa : Q = (a : PowerSeries R) * P := (sub_eq_zero.mp h).symm
    rw [hQa, ← mul_assoc, core_arithmetic_prop_lem_2528, one_mul]
  · intro h
    rw [sub_eq_zero]
    calc (a : PowerSeries R) * P = (a : PowerSeries R) * (PowerSeries.C t * Q) := by rw [h]
      _ = (PowerSeries.C t * (a : PowerSeries R)) * Q := by ring
      _ = Q := by rw [core_arithmetic_prop_lem_2528, one_mul]

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_8 {a b : ℕ} {t : R} (hat : a * t = 1) {y : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : CoreArithmeticEchelonNs2 a y) (hF : IsMvpolyPolySuppLtPred4 a b F) :
    ∃! z, CoreArithmeticEchelonNs2 b z ∧ IsMvpolyPolySuppEqZeroPred a b y z F := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with h_step_hyp_54166
  have hY : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_hyp_54166, PowerSeries.coeff_mk]
    simpa using hy.1
  have he : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) := by
    intro m hm
    have := hF m hm
    omega
  obtain ⟨P, ⟨hP0, h_step_hyp_420⟩, huniq⟩ := core_arithmetic_exists_lem_670 a b t hY H.support H.coeff
    (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0) (fun m => m 1) he
  have hmonic : ∀ Q : PowerSeries R, PowerSeries.constantCoeff Q = 1 →
      CoreArithmeticEchelonNs2 b (single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Q) := by
    intro Q hQ
    refine ⟨?_, fun n hn => coeff_eq_zero_lem_286 _ Q hn⟩
    have := coeff_eq_lem_848 (-(b : ℤ)) Q 0
    rw [Nat.cast_zero, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ] at this
    exact this
  have artin_galois_eq_lem_782 : ∀ Q : PowerSeries R,
      PowerSeries.mk (fun n : ℕ => (single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Q).coeff (n + -(b : ℤ))) = Q := by
    intro Q
    ext n
    rw [PowerSeries.coeff_mk, coeff_eq_lem_848]
  have h1P : PowerSeries.constantCoeff (1 + P) = 1 := by simp [hP0]
  refine ⟨single (-(b : ℤ)) 1 * ofPowerSeries ℤ R (1 + P), ⟨hmonic _ h1P, ?_, hF⟩, ?_⟩
  · rw [polynomial_rings_iff_lem_186 hat hy (hmonic _ h1P) hF, artin_galois_eq_lem_782, add_sub_cancel_left]
    exact h_step_hyp_420
  · rintro z ⟨hz, hrel⟩
    have h_eq_hyp_194 := coeff_eq_lem_958 z (-(b : ℤ)) hz.2
    set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with h_step_hyp_32496
    have h_diff_hyp : PowerSeries.constantCoeff (Z - 1) = 0 := by
      rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_hyp_32496, PowerSeries.coeff_mk]
      simp [hz.1]
    have hfix := (polynomial_rings_iff_lem_186 hat hy hz hF).mp hrel.1
    have h_eq_hyp_3170 : Z - 1 = P := huniq _ ⟨h_diff_hyp, hfix⟩
    rw [h_eq_hyp_194, ← h_eq_hyp_3170, add_sub_cancel]

private theorem polynomial_rings_le_lem_1224 (n : ℕ) : n ≤ ex n := by
  unfold ex
  calc n ≤ n + 2 := by omega
    _ = (n + 2) ^ 1 := (pow_one _).symm
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem core_arithmetic_le_lem_5350 (n : ℕ) : (n + 2) ^ 2 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem polynomial_rings_le_lem_578 (s : ℕ) : s * (s + 9) + 5 ≤ ex^[3] s := by
  have h1 := core_arithmetic_le_lem_5350 s
  have h2 := core_arithmetic_le_lem_5350 (ex s)
  have h3 := polynomial_rings_le_lem_1224 (ex (ex s))
  have h4 : ex^[3] s = ex (ex (ex s)) := rfl
  have h5 : s + 4 ≤ ex s := by nlinarith
  have core_arithmetic_eq_lem_23628 : (s + 6) ^ 2 ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

private theorem polynomial_rings_lt_of_mvpoly_poly_lem_4 {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : IsMvpolyPolySuppLtPred4 a b F)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support) : m 0 < b ∧ m 1 < a := by
  have h := hF m hm
  constructor
  · by_contra hc
    have hc := not_lt.mp hc
    nlinarith
  · by_contra hc
    have hc := not_lt.mp hc
    nlinarith

private theorem mvpoly_poly_coeff_eq_lem_44 {a b : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : IsMvpolyPolySuppLtPred4 a b F) {m : Fin 2 →₀ ℕ} (hm : m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support) :
    (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = F.coeff m := by
  have h := hF m hm
  have h1 : Finsupp.single (1 : Fin 2) a ≠ m := by
    rintro rfl
    simp at h
  have h0 : Finsupp.single (0 : Fin 2) b ≠ m := by
    rintro rfl
    simp at h
    nlinarith [mul_comm a b]
  simp [MvPolynomial.coeff_X_pow, h1, h0]

private theorem card_supp_le_of_mvpoly_poly_lem_30 {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : IsMvpolyPolySuppLtPred4 a b F) :
    (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support.card ≤ a * b := by
  calc (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support.card ≤ (Finset.range b ×ˢ Finset.range a).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) (fun m hm => ?_) (fun m _ m' _ h => ?_)
        · have := polynomial_rings_lt_of_mvpoly_poly_lem_4 hF hm
          simp [this.1, this.2]
        · simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          · exact h.1
          · exact h.2
    _ = a * b := by rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]

private theorem polynomial_rings_le_lem_366 {u k : ℝ} (hu : 1 ≤ u) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ u) (n : ℕ) :
    u * (k * u * (1 / (8 * u ^ 7)) + 1 / (2 * u ^ 4) * (k * (k * u * (1 / (2 * u ^ 4)))) +
      k * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ 1 / (2 * u ^ 4) := by
  have hu0 : 0 < u := by linarith
  have hmono : u * (k * u * (1 / (8 * u ^ 7)) + 1 / (2 * u ^ 4) * (k * (k * u * (1 / (2 * u ^ 4)))) +
      k * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ u * (u * u * (1 / (8 * u ^ 7)) +
      1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4)))) + u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) := by
    gcongr
  have e1 : u * (u * u * (1 / (8 * u ^ 7))) = 1 / (8 * u ^ 4) := by field_simp
  have e2 : u * (1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4))))) = 1 / (4 * u ^ 4) := by field_simp; norm_num
  have matrix_linear_eq_lem_9940 : u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ 1 / (32 * u ^ 4) := by
    rw [show u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) = u ^ 5 / (32 * u ^ (n + 9)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc u ^ 5 * (32 * u ^ 4) = 32 * u ^ 9 := by ring
      _ ≤ 32 * u ^ (n + 9) := by
        have := pow_le_pow_right₀ hu (show 9 ≤ n + 9 by omega)
        linarith
      _ = 1 * (32 * u ^ (n + 9)) := by ring
  have matrix_linear_eq_lem_662 : 1 / (8 * u ^ 4) + 1 / (4 * u ^ 4) + 1 / (32 * u ^ 4) = 13 / 16 * (1 / (2 * u ^ 4)) := by
    field_simp; ring
  have hpos : 0 < 1 / (2 * u ^ 4) := by positivity
  calc _ ≤ _ := hmono
    _ = u * (u * u * (1 / (8 * u ^ 7))) + u * (1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4))))) +
        u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) := by ring
    _ ≤ 1 / (8 * u ^ 4) + 1 / (4 * u ^ 4) + 1 / (32 * u ^ 4) := by rw [e1, e2]; linarith
    _ ≤ 1 / (2 * u ^ 4) := by rw [matrix_linear_eq_lem_662]; linarith

private theorem coeff_le_lem_104 {a s : ℕ} {y : R⸨X⸩} {ν : RingSeminorm R} (hy : CoreArithmeticEchelonNs2 a y) (convex_measure_prop_lem_1812 : a ≤ s)
    (core_arithmetic_eq_lem_9086 : AbelianHeightsNs314 ν s y) (W : ℕ) :
    mvpolyPolyExpDef ν (1 / (32 * ((2 : ℝ) ^ s) ^ (s + 9))) W
      (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1) ≤ 1 / (8 * ((2 : ℝ) ^ s) ^ 7) := by
  set u : ℝ := 2 ^ s with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := by linarith
  set r : ℝ := 1 / (32 * u ^ (s + 9)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hq : u * r = 1 / (32 * u ^ (s + 8)) := by rw [hr]; field_simp; ring
  have polynomial_rings_eq_lem_1442 : 0 ≤ u * r := by positivity
  have norm_le_lem_540 : u * r ≤ 1 / 2 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := one_le_pow₀ hu1 (n := s + 8)
    linarith
  have hq3 : u ^ (s + 1) * (u * r) = 1 / (32 * u ^ 7) := by rw [hq]; field_simp; ring
  have key : ∀ k : ℕ, ν (PowerSeries.coeff k (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1)) * r ^ k ≤
      1 / (16 * u ^ 7) * (1 / 2) ^ k := by
    intro k
    rcases k with _ | j
    · simp [hy.1]
      positivity
    · have hc : PowerSeries.coeff (j + 1) (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1) =
          y.coeff (((j + 1 + s - a : ℕ) : ℤ) - s) := by
        rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        congr 1
        push_cast [Nat.cast_sub (show a ≤ j + 1 + s by omega)]
        ring
      have hb := core_arithmetic_eq_lem_9086.2 (j + 1 + s - a)
      rw [← hc] at hb
      have hb' : ν (PowerSeries.coeff (j + 1) (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1)) ≤
          u ^ (j + s + 2) := by
        refine hb.trans ?_
        rw [hu, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      calc _ ≤ u ^ (j + s + 2) * r ^ (j + 1) := by gcongr
        _ = u ^ (s + 1) * (u * r) * (u * r) ^ j := by ring
        _ ≤ 1 / (32 * u ^ 7) * (1 / 2) ^ j := by rw [hq3]; gcongr
        _ = 1 / (16 * u ^ 7) * (1 / 2) ^ (j + 1) := by field_simp; ring
  unfold mvpolyPolyExpDef
  calc _ ≤ ∑ k ∈ Finset.range (W + 1), 1 / (16 * u ^ 7) * (1 / 2) ^ k := Finset.sum_le_sum fun k _ => key k
    _ = 1 / (16 * u ^ 7) * ∑ k ∈ Finset.range (W + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 1 / (16 * u ^ 7) * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 1 / (8 * u ^ 7) := by field_simp; ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_620 {a b : ℕ} {t : R} (ha : 0 < a) (hb : 0 < b) (hat : a * t = 1) {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : CoreArithmeticEchelonNs2 a y) (hF : IsMvpolyPolySuppLtPred4 a b F) (hz : CoreArithmeticEchelonNs2 b z) (hr : IsMvpolyPolySuppEqZeroPred a b y z F)
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (ht : ν t ≤ 2 ^ s) (core_arithmetic_eq_lem_9086 : AbelianHeightsNs314 ν s y) (hs : a * b ≤ s)
    (hFs : ∀ m, ν (F.coeff m) ≤ 2 ^ s) : AbelianHeightsNs314 ν (ex^[3] s) z := by
  set S := ex^[3] s with hS
  have h_finrank_le_hyp_28 := polynomial_rings_le_lem_578 s
  have convex_measure_prop_lem_1812 : a ≤ s := le_trans (Nat.le_mul_of_pos_right a hb) hs
  have hbs : b ≤ s := le_trans (Nat.le_mul_of_pos_left b ha) hs
  have hsS : s ≤ S := by nlinarith
  have hu1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have artin_galois_eq_lem_9628 : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
  set u : ℝ := 2 ^ s with hu
  have hu0 : 0 < u := by linarith
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with IsConvexMeasureExistsPred82
  have hfix := (polynomial_rings_iff_lem_186 hat hy hz hF).1 hr.1
  have h_diff_hyp : PowerSeries.coeff 0 Z = 1 := by simp [IsConvexMeasureExistsPred82, hz.1]
  have hP0 : PowerSeries.constantCoeff (Z - 1) = 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_diff_hyp, map_one, sub_self]
  have hr0 : (0 : ℝ) ≤ 1 / (32 * u ^ (s + 9)) := by positivity
  have hr1 : 1 / (32 * u ^ (s + 9)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ hu1 (n := s + 9)
    linarith
  have hW := combinatorics_graph_prop_of_sum_lem_42 (K := s) (A := u) (x := 1 / (8 * u ^ 7)) (δ := 1 / (2 * u ^ 4)) hν hr0 hr1
    (by positivity) (by rw [div_le_one (by positivity)]; have := one_le_pow₀ hu1 (n := 7); linarith)
    (by positivity) (by rw [div_le_one (by positivity)]; have := one_le_pow₀ hu1 (n := 4); linarith) hu0.le hP0 hfix
    (coeff_le_lem_104 hy convex_measure_prop_lem_1812 core_arithmetic_eq_lem_9086) ht
    (fun m hm => by rw [mvpoly_poly_coeff_eq_lem_44 hF hm]; exact hFs m)
    (fun m hm => by have := hF m hm; omega)
    (fun m hm => by have := polynomial_rings_lt_of_mvpoly_poly_lem_4 hF hm; omega)
    (fun m hm => by have := polynomial_rings_lt_of_mvpoly_poly_lem_4 hF hm; omega) convex_measure_prop_lem_1812 hbs
    ((card_supp_le_of_mvpoly_poly_lem_30 hF).trans hs) (polynomial_rings_le_lem_366 hu1 (Nat.cast_nonneg s) artin_galois_eq_lem_9628 s)
  refine ⟨fun n hn => hz.2 n (by omega), fun w => ?_⟩
  by_cases hn : (w : ℤ) - S < -(b : ℤ)
  · rw [hz.2 _ hn, map_zero]
    positivity
  have hk : (w : ℤ) - S = ((w + b - S : ℕ) : ℤ) + -(b : ℤ) := by
    push_cast [Nat.cast_sub (show S ≤ w + b by omega)]
    ring
  have h_le_hyp_5788 : w + b - S ≤ w := by omega
  set k := w + b - S with h_step_hyp_5224
  have matrix_linear_eq_lem_8390 : z.coeff ((k : ℤ) + -(b : ℤ)) = PowerSeries.coeff k Z := by rw [IsConvexMeasureExistsPred82, PowerSeries.coeff_mk]
  rw [hk, matrix_linear_eq_lem_8390]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, h_diff_hyp]
    exact hν.trans (one_le_pow₀ (by norm_num))
  have hcoeff : PowerSeries.coeff k Z = PowerSeries.coeff k (Z - 1) := by
    have core_arithmetic_exists_lem_758 : k ≠ 0 := hpos.ne'
    simp [PowerSeries.coeff_one, core_arithmetic_exists_lem_758]
  rw [hcoeff]
  have h1 := (coeff_le_lem_8 hr0 (le_refl k) (Z - 1)).trans (hW k)
  have h2 : (32 * u ^ (s + 9)) = (2 : ℝ) ^ (s * (s + 9) + 5) := by
    rw [hu, ← pow_mul, _root_.pow_add]
    norm_num
    ring
  have h3 : (1 / (32 * u ^ (s + 9))) ^ k * (32 * u ^ (s + 9)) ^ k = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  have h4 : 1 / (2 * u ^ 4) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ hu1 (n := 4)
    linarith
  calc ν (PowerSeries.coeff k (Z - 1))
      = ν (PowerSeries.coeff k (Z - 1)) * (1 / (32 * u ^ (s + 9))) ^ k * (32 * u ^ (s + 9)) ^ k := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ 1 * (32 * u ^ (s + 9)) ^ k := by gcongr; exact h1.trans h4
    _ = (2 : ℝ) ^ ((s * (s + 9) + 5) * k) := by rw [one_mul, h2, ← pow_mul]
    _ ≤ 2 ^ (S * (w + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul h_finrank_le_hyp_28 (by omega))


theorem polynomial_rings_eq_lem_4944 : IsCoreArithmeticEqPred150 := by
  intro _ R _ a b t y F ha hb hat hy hF
  exact ⟨polynomial_rings_exists_of_mvpoly_poly_lem_8 hat hy hF, fun z ν s hz hr hν ht core_arithmetic_eq_lem_9086 hs hFs =>
    polynomial_rings_prop_of_mvpoly_poly_lem_620 ha hb hat hy hF hz hr ν s hν ht core_arithmetic_eq_lem_9086 hs hFs⟩

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
