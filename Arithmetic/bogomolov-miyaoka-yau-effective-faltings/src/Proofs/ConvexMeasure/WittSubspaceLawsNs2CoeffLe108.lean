import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1930
open HahnSeries (single)

theorem coeff_le_lem_108 (x : ℂ⸨X⸩) (n : ℤ) : (deriv_sum_eq_of_coeff_lem x).coeff n = ((n : ℂ) + 1) * x.coeff (n + 1) := by
  simp [deriv_sum_eq_of_coeff_lem, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

theorem coeff_le_lem_50 (p : PowerSeries ℂ) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp at hm
    omega

theorem deriv_eq_lem_54 (p : PowerSeries ℂ) :
    deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ p) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) p) := by
  ext n
  rw [coeff_le_lem_108, coeff_le_lem_50, coeff_le_lem_50]
  by_cases h : 0 ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, PowerSeries.coeff_derivative]
    have : (n + 1).toNat = n.toNat + 1 := by omega
    rw [this, mul_comm]
    congr 1
    have h2 : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := by rw [Int.toNat_of_nonneg h]
    rw [← h2]
    push_cast
    ring
  · rw [ite_eq_right h]
    by_cases h' : n = -1
    · subst h'
      simp
    · rw [ite_eq_right (by omega), mul_zero]

theorem convex_measure_eq_lem_5536 (a : ℤ) (x : ℂ⸨X⸩) :
    deriv_sum_eq_of_coeff_lem (single a (1 : ℂ) * x) = single (a - 1) (a : ℂ) * x + single a (1 : ℂ) * deriv_sum_eq_of_coeff_lem x := by
  ext n
  rw [HahnSeries.coeff_add, coeff_le_lem_108, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, coeff_le_lem_108]
  have h1 : n - (a - 1) = n + 1 - a := by ring
  have h2 : n - a + 1 = n + 1 - a := by ring
  rw [h1, h2, show n + 1 - a = n + 1 - a from rfl]
  push_cast
  ring

theorem abs_ne_zero_lem_60 (m : ℤ) : (single m (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ m := by
  rcases m with j | j
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc, HahnSeries.single_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Int.negSucc_eq]
    simp

theorem convex_measure_ne_zero_lem_172 : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := by
  simp

theorem sum_eq_lem_1494 (x : ℂ⸨X⸩) : x = single x.order (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ x.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem matrix_linear_eq_lem_5100 (x y : ℂ⸨X⸩) : deriv_sum_eq_of_coeff_lem (x * y) = x * deriv_sum_eq_of_coeff_lem y + y * deriv_sum_eq_of_coeff_lem x := by
  obtain ⟨a, P, hx⟩ : ∃ a P, x = single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, sum_eq_lem_1494 x⟩
  obtain ⟨b, Q, hy⟩ : ∃ b Q, y = single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, sum_eq_lem_1494 y⟩
  subst hx hy
  have hPQ : deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ (P * Q)) = HahnSeries.ofPowerSeries ℤ ℂ P *
      deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ Q) + HahnSeries.ofPowerSeries ℤ ℂ Q *
      deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ P) := by
    rw [deriv_eq_lem_54, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, deriv_eq_lem_54,
      deriv_eq_lem_54]
  have hs : (single (a + b) (1 : ℂ) : ℂ⸨X⸩) = single a 1 * single b 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hxy : single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      single (a + b) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ (P * Q) := by
    rw [hs, map_mul]; ring
  rw [hxy, convex_measure_eq_lem_5536, hPQ, convex_measure_eq_lem_5536, convex_measure_eq_lem_5536]
  have e1 : ∀ (m : ℤ) (c : ℂ), (single m c : ℂ⸨X⸩) = HahnSeries.C c * single m (1 : ℂ) := by
    intro m c
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [e1 (a + b - 1), e1 (a - 1), e1 (b - 1)]
  rw [abs_ne_zero_lem_60 (a + b - 1), abs_ne_zero_lem_60 (a - 1), abs_ne_zero_lem_60 (b - 1),
    abs_ne_zero_lem_60 (a + b), abs_ne_zero_lem_60 a, abs_ne_zero_lem_60 b]
  set t : ℂ⸨X⸩ := single 1 (1 : ℂ)
  have ht : t ≠ 0 := convex_measure_ne_zero_lem_172
  have matrix_linear_eq_lem_13958 : t ^ a = t * t ^ (a - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have artin_galois_le_lem_2990 : t ^ b = t * t ^ (b - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have h_step_hyp_23686 : t ^ (a + b - 1) = t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  have h_step_hyp_54944 : t ^ (a + b) = t * t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  rw [h_step_hyp_23686, h_step_hyp_54944, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
  push_cast
  simp only [map_add]
  ring

def convexMeasureDef_474 : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := deriv_sum_eq_of_coeff_lem
  map_add' x y := map_add (LaurentSeries.derivative ℂ) x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, Genus.polynomial_rings_eq_lem_646 c (deriv_sum_eq_of_coeff_lem x), Genus.matrix_linear_le_lem_1900]
    ext n
    rw [coeff_le_lem_108, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, coeff_le_lem_108]
    simp only [sub_zero]
    ring
  map_one_eq_zero' := by
    ext n
    show (deriv_sum_eq_of_coeff_lem 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [coeff_le_lem_108, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases h : n = -1
    · subst h; simp
    · rw [ite_eq_right (by omega)]; simp
  leibniz' x y := by
    show deriv_sum_eq_of_coeff_lem (x * y) = x • deriv_sum_eq_of_coeff_lem y + y • deriv_sum_eq_of_coeff_lem x
    rw [smul_eq_mul, smul_eq_mul]; exact matrix_linear_eq_lem_5100 x y

theorem convex_measure_eq_lem_944 (x : ℂ⸨X⸩) : convexMeasureDef_474 x = deriv_sum_eq_of_coeff_lem x := rfl

end ConvexMeasureNs1930

namespace ConvexMeasureNs1930
open HahnSeries (single)

def PolynomialRingsNs1822 (u : ℂ⸨X⸩) : Prop := ∀ m < 0, u.coeff m = 0

theorem convex_measure_le_lem_3158 {u : ℂ⸨X⸩} (h : PolynomialRingsNs1822 u) (hu : u ≠ 0) : 0 ≤ u.order := by
  by_contra h'
  have h2 := HahnSeries.leadingCoeff_ne_zero.mpr hu
  rw [HahnSeries.leadingCoeff_eq] at h2
  exact h2 (h _ (by omega))

theorem coeff_eq_zero_lem_270 {u v : ℂ⸨X⸩} (hu : PolynomialRingsNs1822 u) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs1822 v) : PolynomialRingsNs1822 (u * v) := by
  intro m hm
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases abs_sum_le_lem_246 : v = 0
  · simp [abs_sum_le_lem_246]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 abs_sum_le_lem_246]
  have := convex_measure_le_lem_3158 hu hu0
  have := convex_measure_le_lem_3158 core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
  omega

theorem coeff_eq_lem_466 : PolynomialRingsNs1822 1 := by
  intro m hm
  rw [HahnSeries.coeff_one, ite_eq_right (by omega)]

theorem abs_eq_lem_1028 {u : ℂ⸨X⸩} (hu : PolynomialRingsNs1822 u) (n : ℕ) : PolynomialRingsNs1822 (u ^ n) := by
  induction n with
  | zero => simpa using coeff_eq_lem_466
  | succ n ih => rw [pow_succ]; exact coeff_eq_zero_lem_270 ih hu

theorem coeff_eq_zero_lem_38 {u : ℂ⸨X⸩} (hu : PolynomialRingsNs1822 u) : PolynomialRingsNs1822 (deriv_sum_eq_of_coeff_lem u) := by
  intro m hm
  rw [coeff_le_lem_108]
  by_cases h : m = -1
  · subst h; simp
  · rw [hu _ (by omega), mul_zero]

theorem coeff_eq_zero_lem_176 (u : ℂ⸨X⸩) : (deriv_sum_eq_of_coeff_lem u).coeff (-1) = 0 := by
  rw [coeff_le_lem_108]; simp

theorem coeff_eq_lem_54 (c : ℂ) (u : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * u).coeff n = c * u.coeff n := by
  rw [Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single_mul, sub_zero]

theorem coeff_eq_lem_654 {τ : ℂ⸨X⸩} (h0 : ∀ n < 1, τ.coeff n = 0) (h1 : τ.coeff 1 = 1) (m : ℤ) :
    (τ ^ m * deriv_sum_eq_of_coeff_lem τ).coeff (-1) = if m = -1 then 1 else 0 := by
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  split_ifs with hm
  · subst hm
    set w : ℂ⸨X⸩ := single (-1) (1 : ℂ) * τ with hw
    have h_lt_hyp_1484 : τ = single 1 (1 : ℂ) * w := by
      rw [hw, ← mul_assoc, HahnSeries.single_mul_single]; simp
    have hwn : PolynomialRingsNs1822 w := by
      intro m hm
      rw [hw, HahnSeries.coeff_single_mul]
      rw [one_mul]; exact h0 (m - -1) (by omega)
    have hw0 : w.coeff 0 = 1 := by
      rw [hw, HahnSeries.coeff_single_mul]; simpa using h1
    have h_abs_eq_hyp_10 : w ≠ 0 := by
      intro h; rw [h] at hw0; simp at hw0
    have hwo : w.order = 0 := by
      have := HahnSeries.order_le_of_coeff_ne_zero (x := w) (g := 0)
        (by rw [hw0]; exact one_ne_zero)
      have := convex_measure_le_lem_3158 hwn h_abs_eq_hyp_10
      omega
    have hwi : PolynomialRingsNs1822 w⁻¹ := by
      have h_step_hyp_28534 : w⁻¹ ≠ 0 := inv_ne_zero h_abs_eq_hyp_10
      have ho := HahnSeries.order_mul h_step_hyp_28534 h_abs_eq_hyp_10
      rw [inv_mul_cancel₀ h_abs_eq_hyp_10, HahnSeries.order_one, hwo] at ho
      intro m hm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    have hd : deriv_sum_eq_of_coeff_lem τ = w + single 1 (1 : ℂ) * deriv_sum_eq_of_coeff_lem w := by
      rw [h_lt_hyp_1484, convex_measure_eq_lem_5536]; simp
    have ht : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := convex_measure_ne_zero_lem_172
    have key : τ ^ (-1 : ℤ) * deriv_sum_eq_of_coeff_lem τ = single (-1) (1 : ℂ) + w⁻¹ * deriv_sum_eq_of_coeff_lem w := by
      rw [hd, zpow_neg_one, h_lt_hyp_1484, mul_inv, mul_add]
      have e : (single (-1) (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ))⁻¹ := by
        rw [abs_ne_zero_lem_60 (-1), zpow_neg_one]
      rw [e]
      field_simp
    rw [key, HahnSeries.coeff_add, coeff_eq_zero_lem_270 hwi (coeff_eq_zero_lem_38 hwn) _ (by omega)]
    simp
  · have hD := Derivation.leibniz_zpow convexMeasureDef_474 τ (m + 1)
    rw [convex_measure_eq_lem_944, convex_measure_eq_lem_944, add_sub_cancel_right] at hD
    have e : deriv_sum_eq_of_coeff_lem (τ ^ (m + 1)) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) * (τ ^ m * deriv_sum_eq_of_coeff_lem τ) := by
      rw [hD, zsmul_eq_mul, smul_eq_mul]
      have : ((m + 1 : ℤ) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) := by
        rw [map_add, map_one, map_intCast]; push_cast; ring
      rw [this]
    have := coeff_eq_zero_lem_176 (τ ^ (m + 1))
    rw [e, coeff_eq_lem_54] at this
    have hm1 : (m : ℂ) + 1 ≠ 0 := by
      intro h
      apply hm
      have : ((m + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      omega
    exact (mul_eq_zero.mp this).resolve_left hm1

end ConvexMeasureNs1930

namespace ConvexMeasureNs1930
open HahnSeries (single)

theorem convex_measure_eq_lem_3650 (j : ℤ) (c : ℂ) :
    (single j c : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ c * (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ j := by
  rw [← abs_ne_zero_lem_60, Genus.matrix_linear_le_lem_1900, HahnSeries.single_mul_single, zero_add, mul_one]

theorem coeff_eq_lem_874 (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (hΨ : IsCoeffEqZeroPred6 1 Ψ) (d : ℂ⸨X⸩) (e : ℤ) :
    (Ψ d * Ψ (single 1 (1 : ℂ)) ^ e * deriv_sum_eq_of_coeff_lem (Ψ (single 1 (1 : ℂ)))).coeff (-1) =
      d.coeff (-1 - e) := by
  set τ := Ψ (single 1 (1 : ℂ)) with h_step_hyp_22742
  have hs0 : ∀ m < (1 : ℤ), (single 1 (1 : ℂ) : ℂ⸨X⸩).coeff m = 0 := by
    intro m hm; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have h_le_hyp_8702 : ∀ m < (1 : ℤ), τ.coeff m = 0 := (hΨ 1 _ hs0).1
  have hτ1 : τ.coeff 1 = 1 := by
    rw [(hΨ 1 _ hs0).2]; simp
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at hτ1; simp at hτ1
  have h_ne_zero_hyp_266 : PolynomialRingsNs1822 τ := fun m hm => h_le_hyp_8702 m (by omega)
  have h_eventually_hyp_60 : ∀ (j : ℤ) (c : ℂ), Ψ (single j c) = algebraMap ℂ ℂ⸨X⸩ c * τ ^ j := by
    intro j c
    rw [convex_measure_eq_lem_3650, map_mul, AlgEquiv.commutes, map_zpow₀]
  set N : ℕ := (-e).toNat with hN
  set L : ℤ := min d.order (-1 - e) with hL
  set p : ℂ⸨X⸩ := ∑ j ∈ Finset.Ico L (N : ℤ), single j (d.coeff j) with hp
  have hpc : ∀ m, p.coeff m = if m ∈ Finset.Ico L (N : ℤ) then d.coeff m else 0 := by
    intro m
    rw [hp, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases core_arithmetic_prop_lem_2620 : m ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos core_arithmetic_prop_lem_2620, Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd core_arithmetic_prop_lem_2620 h
    · rw [if_neg core_arithmetic_prop_lem_2620]
      apply Finset.sum_eq_zero
      intro j hj
      have : m ≠ j := fun h => core_arithmetic_prop_lem_2620 (h ▸ hj)
      simp [this]
  set r : ℂ⸨X⸩ := single (-(N : ℤ)) (1 : ℂ) * (d - p) with hr
  have hdr : d = p + single (N : ℤ) (1 : ℂ) * r := by
    rw [hr, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hrn : PolynomialRingsNs1822 r := by
    intro m hm
    rw [hr, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub, hpc]
    by_cases core_arithmetic_prop_lem_2620 : m - -(N : ℤ) ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos core_arithmetic_prop_lem_2620, sub_self]
    · rw [if_neg core_arithmetic_prop_lem_2620, sub_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at core_arithmetic_prop_lem_2620
      have : m - -(N : ℤ) < N := by omega
      by_contra hc
      push_neg at hc
      have h1 : L ≤ m - -(N : ℤ) := le_trans (min_le_left _ _) hc
      exact absurd (core_arithmetic_prop_lem_2620 h1) (by omega)
  have h_step_hyp_27924 : PolynomialRingsNs1822 (Ψ r) := fun m hm => (hΨ 0 r (fun m hm => hrn m hm)).1 m hm
  have h_step_hyp_4002 : Ψ d = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) * τ ^ j +
      τ ^ (N : ℤ) * Ψ r := by
    conv_lhs => rw [hdr]
    rw [map_add, map_mul, hp, map_sum, h_eventually_hyp_60, map_one, one_mul]
    simp only [h_eventually_hyp_60]
  have hNe : 0 ≤ (N : ℤ) + e := by omega
  have eq : Ψ d * τ ^ e * deriv_sum_eq_of_coeff_lem τ = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) *
      (τ ^ (j + e) * deriv_sum_eq_of_coeff_lem τ) + τ ^ (((N : ℤ) + e).toNat) * (Ψ r * deriv_sum_eq_of_coeff_lem τ) := by
    rw [h_step_hyp_4002, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [zpow_add₀ hτ]; ring
    · rw [← zpow_natCast, Int.toNat_of_nonneg hNe, zpow_add₀ hτ]; ring
  rw [eq, HahnSeries.coeff_add, coeff_eq_zero_lem_270 (abs_eq_lem_1028 h_ne_zero_hyp_266 _) (coeff_eq_zero_lem_270 h_step_hyp_27924 (coeff_eq_zero_lem_38 h_ne_zero_hyp_266)) _ (by omega),
    add_zero, HahnSeries.coeff_sum]
  simp only [coeff_eq_lem_54, coeff_eq_lem_654 h_le_hyp_8702 hτ1]
  have h_diff_on_diff_eventually_hyp : ∀ j : ℤ, (j + e = -1) ↔ (j = -1 - e) := fun j => by omega
  simp only [h_diff_on_diff_eventually_hyp, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  simp only [Finset.mem_Ico]
  constructor
  · exact min_le_right _ _
  · omega

end ConvexMeasureNs1930

namespace ConvexMeasureNs1930

theorem prod_mem_lem_156 {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A)
    (b : Fin k → A) (hb : LinearRecurrenceNs4 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (h : Fin k → (A →ₐ[ℂ] K))
    (hinj : Function.Injective h) (t : K) (ht : ∀ j, h j φ = t) :
    aeval t (∑ a, M a a) = ∑ j, h j y := by
  classical
  set V : Matrix (Fin k) (Fin k) K := Matrix.of fun a j => h j (b a) with hV
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ j (P : ℂ[X]), h j (aeval φ P) = aeval t P := by
    intro j P; rw [← Polynomial.aeval_algHom_apply, ht]
  have diff_det_eq_of_matrix_lem_6 : V.det ≠ 0 := by
    intro h0
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply abs_sum_le_lem_246
    have hg : Function.Injective (fun j => (h j : A →* K)) := by
      intro i j hij
      apply hinj
      ext z
      exact congrArg (fun f : A →* K => f z) hij
    have hli := (linearIndependent_monoidHom A K).comp _ hg
    have hsum : ∑ j, v j • ((fun f : A →* K => (f : A → K)) ∘ (fun j => (h j : A →* K))) j
        = 0 := by
      funext z
      obtain ⟨q, hq, -⟩ := hb z
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply, MonoidHom.coe_coe]
      rw [hq]
      simp only [map_sum, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      have ha := congrFun core_arithmetic_eq_lem_15176 a
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply, Pi.zero_apply] at ha
      calc ∑ j, v j * (aeval t (q a) * h j (b a))
          = aeval t (q a) * ∑ j, h j (b a) * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [ha, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli v hsum)
  set M' : Matrix (Fin k) (Fin k) K := Matrix.of fun a a' => aeval t (M a a') with hM'
  have h_eq_hyp_9254 : M' * V = V * Matrix.diagonal (fun j => h j y) := by
    ext a j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hM', hV, Matrix.of_apply]
    have := congrArg (h j) (hM a)
    simp only [map_mul, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_12] at this
    rw [← this, mul_comm]
  have hinv : IsUnit V.det := isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6
  have h_step_hyp_28914 : M' = V * Matrix.diagonal (fun j => h j y) * V⁻¹ := by
    rw [← h_eq_hyp_9254, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have matrix_linear_mem_lem_1702 : M'.trace = ∑ j, h j y := by
    rw [h_step_hyp_28914, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [map_sum, ← matrix_linear_mem_lem_1702]
  simp [Matrix.trace, hM']

theorem sum_mem_of_ncard_lem {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A) (b : Fin k → A) (hb : LinearRecurrenceNs4 φ b)
    (M : Fin k → Fin k → ℂ[X]) (y : A) (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a')
    (T : ℂ) (hT : (matrix_linear_nonempty_lem_12 φ T).ncard = k) : ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y = (∑ a, M a a).eval T := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      obtain ⟨q, hq, -⟩ := hb 1
      simp at hq
    · exact hk
  have hfin : (matrix_linear_nonempty_lem_12 φ T).Finite := Set.finite_of_ncard_pos (by omega)
  set s := hfin.toFinset with hs
  have hcard : s.card = k := by rw [Set.ncard_eq_toFinset_card _ hfin] at hT; exact hT
  let e : Fin k ≃ s := (s.equivFin.trans (finCongr hcard)).symm
  have hmem : ∀ j, (e j).1 ∈ matrix_linear_nonempty_lem_12 φ T := fun j => hfin.mem_toFinset.mp (e j).2
  have hinj : Function.Injective (fun j => (e j).1) := fun i j hij =>
    e.injective (Subtype.ext hij)
  have := prod_mem_lem_156 (K := ℂ) φ b hb M y hM (fun j => (e j).1) hinj T (fun j => hmem j)
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hs, ← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp e (fun x : s => x.1 y)).symm

end ConvexMeasureNs1930

namespace ConvexMeasureNs1930
open HahnSeries (single)

theorem cond_2 (k : ℕ) (hk : 0 < k) (n : ℤ) (j : ℕ) (h : (k : ℤ) * n = (j : ℤ) * k) :
    (j : ℤ) = n := by
  have h2 : (k : ℤ) * (n - j) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega

theorem coeff_le_lem_36 (k : ℕ) (hk : 0 < k) (Q : ℂ[X]) (n : ℤ) :
    (aeval (single (-(k : ℤ)) (1 : ℂ) : ℂ⸨X⸩) Q).coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then Q.coeff n.toNat else 0 := by
  rw [aeval_eq_sum_range, HahnSeries.coeff_sum]
  simp only [HahnSeries.single_pow, one_pow, Algebra.smul_def, coeff_eq_lem_54,
    HahnSeries.coeff_single]
  have hc : ∀ i : ℕ, (-((k : ℤ) * n) = i • (-(k : ℤ))) ↔ (i : ℤ) = n := by
    intro i
    rw [nsmul_eq_mul]
    constructor
    · intro h
      have h2 : (k : ℤ) * (n - i) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · omega
    · intro h; rw [← h]; ring
  simp only [hc, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Nat.cast_inj, Int.toNat_natCast]
    by_cases hm : m ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj
        simp [hj]
        intro h
        exact absurd (by exact_mod_cast cond_2 k hk _ _ h) hj
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        have : j ≠ m := fun h => hm (h ▸ hj)
        simp [this]
        intro h
        exact absurd (by exact_mod_cast cond_2 k hk _ _ h) this
  · apply Finset.sum_eq_zero
    intro j _
    have : (j : ℤ) ≠ n := by omega
    simp [this]
    intro h
    exact absurd (cond_2 k hk n j h) this

theorem matrix_linear_exists_lem_400 (witt_subspace_prop_of_mvpoly_poly_lem_138 : Genus.ComplexAnalyticNs2) (hch : Genus.IdealCoeffStruct) {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ}
    (hk : 0 < k) (φ f : A) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (b : Fin k → A)
    (hb : LinearRecurrenceNs4 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (n : ℤ) :
    (y.1 * deriv_sum_eq_of_coeff_lem φ.1 * φ.1 ^ (-n - 1)).coeff (-1) =
      if 0 ≤ n then -(∑ a, M a a).coeff n.toNat else 0 := by
  have hku : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
  obtain ⟨Φ, ⟨hΦ, h_step_hyp_25700⟩, -⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 ℂ k φ.1 hk hku hφ
  have hΨ : IsCoeffEqZeroPred6 1 Φ.symm := by
    have := (((hch ℂ).2 1).2 Φ hΦ).1
    rwa [inv_one] at this
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with h_step_hyp_9616
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk.ne'
  have h_step_hyp_2520 : ∀ j : ℕ, ω ^ j ≠ 0 := fun j => pow_ne_zero _ (hω.ne_zero hk.ne')
  have hR : ∀ j : Fin k, ∃ R : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩, ∀ z m,
      (R z).coeff m = (ω ^ (j : ℕ)) ^ m * z.coeff m := by
    intro j
    obtain ⟨R, -, hR⟩ := ((hch ℂ).2 (Units.mk0 (ω ^ (j : ℕ)) (h_step_hyp_2520 j))).1
    exact ⟨R, fun z m => by rw [hR, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
  choose R hR using hR
  let h : Fin k → (A →ₐ[ℂ] ℂ⸨X⸩) := fun j =>
    ((R j : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)).comp A.val
  have hh : ∀ j z, h j z = R j (Φ z.1) := fun j z => rfl
  have h_step_hyp_54192 : ∀ j : ℕ, (ω ^ j) ^ k = 1 := by
    intro j; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have h_step_hyp_62482 : ∀ (j : ℕ) (m : ℤ), (ω ^ j) ^ ((k : ℤ) * m) = 1 := by
    intro j m; rw [zpow_mul, zpow_natCast, h_step_hyp_54192, one_zpow]
  have ht : ∀ j, h j φ = single (-(k : ℤ)) (1 : ℂ) := by
    intro j
    rw [hh, h_step_hyp_25700]
    ext m
    rw [hR, HahnSeries.coeff_single]
    split_ifs with hm
    · subst hm; rw [show -(k : ℤ) = k * (-1) by ring, h_step_hyp_62482, one_mul]
    · rw [mul_zero]
  have h_coeff_eq_hyp_20 : (Φ f.1).coeff (-((k : ℤ) + 1)) = 1 := by
    have h1 := (hΦ (-((k : ℤ) + 1)) f.1 (fun m hm => hf.2 m (by push_cast; omega))).2
    rw [h1]
    have h2 := hf.1
    push_cast at h2
    rw [h2]
    simp
  have key : ∀ j : ℕ, (ω ^ j) ^ (-((k : ℤ) + 1)) = (ω ^ j)⁻¹ := by
    intro j
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ, h_step_hyp_54192, one_mul]
  have hinj : Function.Injective h := by
    intro i i' hii
    have e1 := congrArg (fun g : A →ₐ[ℂ] ℂ⸨X⸩ => (g f).coeff (-((k : ℤ) + 1))) hii
    simp only [hh, hR, h_coeff_eq_hyp_20, mul_one, key, inv_inj] at e1
    exact Fin.ext (hω.pow_inj i.2 i'.2 e1)
  have matrix_linear_mem_lem_1702 := prod_mem_lem_156 φ b hb M y hM h hinj _ ht
  set d := Φ y.1 with hd
  have h_step_hyp_40776 : (k : ℂ) * d.coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then (∑ a, M a a).coeff n.toNat else 0 := by
    have e2 := congrArg (fun z : ℂ⸨X⸩ => z.coeff (-((k : ℤ) * n))) matrix_linear_mem_lem_1702
    rw [coeff_le_lem_36 k hk, HahnSeries.coeff_sum] at e2
    rw [e2]
    have matrix_linear_eq_lem_9940 : ∀ j : Fin k, (h j y).coeff (-((k : ℤ) * n)) = d.coeff (-((k : ℤ) * n)) := by
      intro j
      rw [hh, hR, show -((k : ℤ) * n) = (k : ℤ) * (-n) by ring, h_step_hyp_62482, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => matrix_linear_eq_lem_9940 j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  set τ := Φ.symm (single 1 (1 : ℂ)) with h_step_hyp_22742
  have hτ : τ ≠ 0 := fun h0 => convex_measure_ne_zero_lem_172 (Φ.symm.injective (h0.trans (map_zero _).symm))
  have h_step_hyp_61564 : φ.1 = τ ^ (-(k : ℤ)) := by
    rw [h_step_hyp_22742, ← map_zpow₀, ← abs_ne_zero_lem_60, ← h_step_hyp_25700, AlgEquiv.symm_apply_apply]
  have h_step_hyp_37684 : y.1 = Φ.symm d := (AlgEquiv.symm_apply_apply Φ y.1).symm
  have diff_deriv_eq_lem_12 : deriv_sum_eq_of_coeff_lem (τ ^ (-(k : ℤ))) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (τ ^ (-(k : ℤ) - 1) * deriv_sum_eq_of_coeff_lem τ) := by
    have matrix_linear_eq_lem_662 := Derivation.leibniz_zpow convexMeasureDef_474 τ (-(k : ℤ))
    rw [convex_measure_eq_lem_944, convex_measure_eq_lem_944] at matrix_linear_eq_lem_662
    rw [matrix_linear_eq_lem_662, zsmul_eq_mul, smul_eq_mul, map_neg, map_natCast]
    push_cast
    ring
  have hexpr : y.1 * deriv_sum_eq_of_coeff_lem φ.1 * φ.1 ^ (-n - 1) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (Φ.symm d * τ ^ ((k : ℤ) * n - 1) * deriv_sum_eq_of_coeff_lem τ) := by
    rw [h_step_hyp_61564, diff_deriv_eq_lem_12, h_step_hyp_37684, ← zpow_mul,
      show (k : ℤ) * n - 1 = (-(k : ℤ) - 1) + (-(k : ℤ) * (-n - 1)) by ring, zpow_add₀ hτ]
    ring
  rw [hexpr, coeff_eq_lem_54, h_step_hyp_22742, coeff_eq_lem_874 _ hΨ,
    show -1 - ((k : ℤ) * n - 1) = -((k : ℤ) * n) by ring, neg_mul, h_step_hyp_40776]
  split_ifs <;> simp

end ConvexMeasureNs1930

theorem ConvexMeasureNs1930 : IsLinearRecurrenceEqPred162 := by
  intro E A γ k φ f y hA hk hφ hf
  obtain ⟨⟨b, hb⟩, -⟩ := E.val_fld_3280 A γ k φ f hA hk hφ hf
  have h_exists_hyp_412 : ∀ a, ∃ q : Fin k → ℂ[X], y * b a = ∑ a', aeval φ (q a') * b a' :=
    fun a => (hb (y * b a)).exists
  choose M hM using h_exists_hyp_412
  exact ⟨∑ a, M a a, fun T hT => ConvexMeasureNs1930.sum_mem_of_ncard_lem φ b hb M y hM T hT,
    fun n => ConvexMeasureNs1930.matrix_linear_exists_lem_400 E.root E.val_fld_4804 hk φ f hφ hf b hb M y hM n⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
