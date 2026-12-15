module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois2674
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart6
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart16
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumEqZero
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmodPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLe
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666


set_option maxHeartbeats 800000 in
theorem exp_exists_of_prime_lem_2 (hH : IsExpGaloisExistsPred) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : TowerConstants g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : CoreArithmeticNs3364) (L : CoreArithmeticNs884) (G₀ e₀ ε₀ κ : ℝ)
      (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc'.ω (L.CoreArithmeticNs3984 k) sc'.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀)
      (MatrixLinearNs1444 : ∀ r k, w.ArtinGaloisNs814 sc'.ω (L.M k) sc'.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀),
      L.MatrixLinearNs364 c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : towerBound → ZMod (L.CoreArithmeticNs3984 k)), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((MatrixLinearNs1768 r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : towerBound → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : towerBound → ZMod (L.M k)), MatrixLinearNs1134 X →
        -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ((MatrixLinearNs1444 r k).Y X)) ∧
      ∃ J' : w.ConvexMeasureNs1206 sc' (L.M 0) (t.trunc L.n).convex_measure_eq_lem_2594, J'.Y = (MatrixLinearNs1444 L.n 0).Y := by
  obtain ⟨cH, hF⟩ := log_card_le_of_galois_lem hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, h_mem_hyp_4096⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have h_le_hyp_11786 : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t core_arithmetic_eq_lem_4152 h_lt_hyp_462 h_le_hyp_860 k prod_prop_lem h_mem_hyp_784
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, hlo, hΛ, h_step_hyp_57014, h_step_hyp_14172, h_mem_hyp_2592⟩ := hR
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  obtain ⟨h_step_hyp_35912, h_step_hyp_10734, val_fld_5458, val_fld_5644⟩ := CoreArithmeticNs326.core_arithmetic_le_lem_3734 h_le_hyp_13692
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_hyp_19836 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ val_fld_5822 hm).trans h_step_hyp_55652
  have h_le_hyp_8634 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ h_mem_hyp_3552 hm
  have h_eq_hyp_9586 := CoreArithmeticNs326.core_arithmetic_le_lem_1380 sc
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [h_eq_hyp_9586.2]
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ sc.T := CoreArithmeticNs326.combinatorics_graph_le_lem_3096 sc
  have h_le_hyp_3240 : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 core_arithmetic_eq_lem_4152).trans h_le_hyp_8126
  have h_step_hyp_35408 : sc.T ≤ sc.T ^ a := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_12366 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ val_fld_5822 (by norm_num)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, h_step_hyp_27578, hk, hu, h_step_hyp_4998, prop_fld_166, h_eq_hyp_252, hsize⟩ :=
    core_arithmetic_le_of_exp_prime_lem C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) core_arithmetic_eq_lem_4152 (by linarith) (hq₀.trans h_le_hyp_12366) (by positivity) (inv_le_one_of_one_le₀ h_le_hyp_2972) h_le_hyp_2972 le_rfl h_le_hyp_11368
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := CoreArithmeticNs326.convex_measure_le_lem_2408 h_le_hyp_2972 val_fld_2864.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul h_le_hyp_11786 (Nat.succ_le_succ core_arithmetic_eq_lem_4152)
          linarith
        refine le_trans ?_ prod_prop_lem
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ h_mem_hyp_3552 h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 val_fld_2864.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, h_eq_hyp_5380, h_ne_zero_hyp_1758, h_step_hyp_23548, h_step_hyp_4120, h_le_hyp_7124, h_step_hyp_54414, -⟩ := CoreArithmeticNs884.sum_eq_zero_of_submodule_card_lem q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ h_step_hyp_27578 (fun _ : towerBound => ()) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ polynomial_rings_eq_lem_774 h
  have h_le_hyp_1646 : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_le_hyp_2972 (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (val_fld_5822.trans h_le_hyp_12366)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, h_mem_hyp_4096]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := h_eq_hyp_252
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have h_le_hyp_7806 : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans h_mem_hyp_784
  have h_le_hyp_12030 : b₁ ≤ b₀ := by omega
  have h_le_hyp_9864 : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.CoreArithmeticNs3984 j : ℕ) : ℝ) ∧
      ((L.CoreArithmeticNs3984 j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [CoreArithmeticNs884.CoreArithmeticNs3984, Nat.cast_pow, h_eq_hyp_5380, h_ne_zero_hyp_1758, h_step_hyp_23548, h_le_hyp_7124]
    refine ⟨h_le_hyp_1646 _ (by omega), h_le_hyp_7806 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [CoreArithmeticNs884.M, Nat.cast_pow, h_eq_hyp_5380, h_ne_zero_hyp_1758, h_step_hyp_23548, h_le_hyp_7124]
    refine ⟨h_le_hyp_1646 _ (by omega), h_le_hyp_7806 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have prop_fld_1538 : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [CoreArithmeticNs884.M, Nat.cast_pow, h_eq_hyp_5380, h_ne_zero_hyp_1758, h_step_hyp_23548, h_le_hyp_7124, Nat.sub_zero, hk]
  have h_le_hyp_7450 : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ val_fld_5822 (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have h_le_hyp_9536 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
  have h_eq_hyp_4374 : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [prop_fld_1538, ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_hyp_1696]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1696.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ h_mem_hyp_3552 h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := prod_prop_lem
  have h_le_hyp_214 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := CoreArithmeticNs326.convex_measure_le_lem_2408 h_le_hyp_2972 val_fld_2864.le (by omega)
  have h_le_hyp_1442 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (val_fld_5822.trans h_step_hyp_35408)
  have h_step_hyp_416 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, h_mem_hyp_4096]; ring_nf
  have h_le_hyp_9600 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := h_step_hyp_416
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have h_le_hyp_7136 : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (h_step_hyp_35408.trans (le_mul_of_one_le_left (by positivity) h_le_hyp_2972)).trans (le_self_pow₀ h_le_hyp_1442 (by omega))
  have h_le_hyp_10536 : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ val_fld_2864 h_step_hyp_35408
  have h_le_hyp_6442 : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_step_hyp_19836 _ (by omega))
  have h_le_hyp_11560 : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := h_le_hyp_8634 _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let prop_fld_1632 : CoreArithmeticNs3364 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.computable_exists_lem_38, sc.core_arithmetic_le_lem_838, sc.log_le_fld_60, sc.artin_galois_le_lem_1846, h_le_hyp_7136, by positivity, h_le_hyp_10536, by positivity, h_le_hyp_6442, h_le_hyp_11560⟩
  have h_lt_hyp_1016 : 0 < sc.T ^ 20 := by positivity
  have h_lt_hyp_1882 : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_322 : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
  have h_le_hyp_7892 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ h_lt_hyp_1016 h_lt_hyp_1882
  have h_le_hyp_11672 : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_step_hyp_19836 _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_le_hyp_7236 : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := h_le_hyp_8634 _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.prop_fld_1558
      have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 hee) 20
  let sc' : CoreArithmeticNs3364 := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.computable_exists_lem_38, sc.core_arithmetic_le_lem_838, sc.log_le_fld_60.trans h_le_hyp_12366, sc.artin_galois_le_lem_1846.trans h_le_hyp_12366, h_le_hyp_322, by positivity, h_le_hyp_7892, by positivity,
    h_le_hyp_11672, h_le_hyp_7236⟩
  have h_le_hyp_3334 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← h_mem_hyp_4096]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_eq_hyp_6304 : ArtinGaloisNs1314 cH prop_fld_1632 g (sc.T ^ a) := by
    have h_le_hyp_2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, h_mem_hyp_4096]
        _ ≤ (g.β * sc.T) ^ c := h_le_hyp_8634 _ (by omega)
    exact ⟨hK.trans h_step_hyp_35408, h_le_hyp_7728.trans h_step_hyp_35408, h_le_hyp_3334.trans h_step_hyp_55652, h_le_hyp_2.trans hlo, h_le_hyp_2.trans hΛ, h_step_hyp_57014,
      CoreArithmeticNs326.core_arithmetic_le_lem_4248 h_step_hyp_14172 (inv_anti₀ (by positivity) h_le_hyp_3334), h_mem_hyp_2592⟩
  have matrix_eq_zero_lem_168 : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.ConvexMeasureNs1206 prop_fld_1632 q (t.trunc r).convex_measure_eq_lem_2594) := by
    intro q _ r h1 h2
    refine hF w prop_fld_1632 g (sc.T ^ a) h_step_hyp_35408 le_rfl h_eq_hyp_6304 (pow_le_pow_right₀ h_le_hyp_1442 (by omega))
      (inv_anti₀ (by positivity) (h_le_hyp_3334.trans h_step_hyp_55652)) le_rfl _ q ?_ (WittSubspaceNs8.convex_measure_le_lem_3280 _)
      (WittSubspaceNs8.convex_measure_le_lem_1214 _) h1 h2
    refine WittSubspaceNs8.measurable_lt_lem_22 _ fun i => ?_
    show min (t.scheme_eq_lem_284 i) r - min (t.scheme_eq_lem_284 (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.scheme_eq_lem_284 0 = t.n := rfl
    omega
  let MatrixLinearNs1768 : ∀ r j, w.ArtinGaloisNs814 sc'.ω (L.CoreArithmeticNs3984 j) sc'.n (t.trunc r).convex_measure_eq_lem_2594 ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (matrix_eq_zero_lem_168 (L.CoreArithmeticNs3984 j) r (h_le_hyp_9864 j).1 (h_le_hyp_9864 j).2)).toArtinGaloisNs814
  let MatrixLinearNs1444 : ∀ r j, w.ArtinGaloisNs814 sc'.ω (L.M j) sc'.n (t.trunc r).convex_measure_eq_lem_2594 ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (matrix_eq_zero_lem_168 (L.M j) r (hM j).1 (hM j).2)).toArtinGaloisNs814
  have h_eq_hyp_7670 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (h_step_hyp_416.trans (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)))
  have h_step_hyp_14164 : L.MatrixLinearNs364 c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have h_le_hyp_4188 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
    have h_le_hyp_1398 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact CoreArithmeticNs326.convex_measure_le_lem_2408 h_le_hyp_2972 val_fld_2864.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := h_le_hyp_8634 _ (by omega)
    have h_le_hyp_7234 : 1 ≤ sc.T ^ 20 := val_fld_5822.trans h_le_hyp_12366
    refine
      { exp_eventually_lem_18 := ⟨⟨?_, le_rfl⟩, hK.trans h_le_hyp_12366, h_le_hyp_7728.trans h_le_hyp_12366, h_le_hyp_4188.trans h_step_hyp_55652, h_le_hyp_1398.trans hlo, h_le_hyp_1398.trans hΛ,
          h_step_hyp_57014, CoreArithmeticNs326.core_arithmetic_le_lem_4248 h_step_hyp_14172 (inv_anti₀ (by positivity) h_le_hyp_4188), h_mem_hyp_2592⟩
        prop_fld_2394 := by rw [h_eq_hyp_5380]; exact hq₀.trans h_le_hyp_12366
        n_eq := h_le_hyp_7124.symm
        inj_le_lem_42 := by rw [h_le_hyp_7124]; exact core_arithmetic_eq_lem_4152
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [h_le_hyp_7124]; linarith
        contNormDef := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [h_eq_hyp_5380]
          refine h_le_hyp_860.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le val_fld_2864 h_le_hyp_12366
          linarith
        card_le_fld_26 := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, h_eq_hyp_5380, h_ne_zero_hyp_1758]
          exact (pow_le_pow_right₀ h_le_hyp_7234 (by omega)).trans hu
        card_le_fld_20 := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, h_eq_hyp_5380, h_ne_zero_hyp_1758, h_le_hyp_7124]
          exact h_step_hyp_4998
        artin_galois_ne_lem_14 := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [h_eq_hyp_5380, h_step_hyp_4120, h_le_hyp_7124, div_le_iff₀ (by positivity)]
          have h_step_hyp_49020 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.computable_exists_lem_38 P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left h_step_hyp_49020 (by positivity)
          linarith
        prop_fld_1504 := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [h_eq_hyp_5380, h_step_hyp_4120]
          refine le_trans ?_ h_eq_hyp_252
          gcongr
          · exact one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_le_hyp_7234
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [h_le_hyp_7124, h_ne_zero_hyp_1758, h_step_hyp_23548, h_step_hyp_4120, h_eq_hyp_5380]
          exact hsize
        val_fld_4774 := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [h_le_hyp_7124]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        card_le_fld_24 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [h_le_hyp_7124, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        prop_fld_4 := one_le_pow₀ h_le_hyp_1442
        log_le_fld_8 := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            h_le_hyp_9600.trans ((h_le_hyp_8634 _ (by omega)).trans (hlo.trans h_eq_hyp_9586.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_hyp_11368
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.log_le_fld_60]
        card_le_fld_4 := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [h_le_hyp_7124]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
  have h_eq_hyp_7790 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ val_fld_5822
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, MatrixLinearNs1768, MatrixLinearNs1444,
    h_step_hyp_14164, h_eq_hyp_5380, h_le_hyp_7124, by rw [h_ne_zero_hyp_1758, h_le_hyp_7124, h_step_hyp_23548]; exact hk, rfl, ?_, ?_, h_step_hyp_19836 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, h_le_hyp_12366, hee, le_max_left _ _, h_mem_hyp_2884, h_eq_hyp_4374, ?_, ?_, ?_⟩
  · rw [h_step_hyp_54414]; exact Nat.le_ceil _
  · rw [h_step_hyp_54414]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
  · rw [h_le_hyp_7124]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := h_step_hyp_10734
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ val_fld_5822 (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w _ hX
  · intro Γ Z IsConvexMeasureExistsPred82 hH r j X hX
    rw [convex_measure_eq_lem_500]
    exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w (Classical.choice (matrix_eq_zero_lem_168 (L.M j) r (hM j).1 (hM j).2)) hX IsConvexMeasureExistsPred82 hH
  · exact CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (sc' := sc')
      (Classical.choice (matrix_eq_zero_lem_168 (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl h_le_hyp_12366 h_le_hyp_9536 h_eq_hyp_7670 le_rfl h_eq_hyp_4374

end AnalyticZeroFree
