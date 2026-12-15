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

namespace MatrixLinearChangeNs

lemma coeff_eq_lem_656 (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma matrix_linear_eq_lem_3616 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [coeff_eq_lem_656, coeff_eq_lem_656, mul_assoc]

def convexMeasureDef_164 (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma matrix_linear_iff_lem_384 {n : ℤ} {y : ℂ⸨X⸩} : convexMeasureDef_164 n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma matrix_linear_eq_lem_8004 {a b : ℤ} {x y : ℂ⸨X⸩} (hx : convexMeasureDef_164 a x) (hy : convexMeasureDef_164 b y) : convexMeasureDef_164 (a + b) (x * y) := by
  rw [matrix_linear_iff_lem_384] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma coeff_eq_lem_800 {n : ℤ} {x y : ℂ⸨X⸩} (hx : convexMeasureDef_164 n x) (hy : convexMeasureDef_164 n y) : convexMeasureDef_164 n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma coeff_eq_lem_214 (k : ℤ) (c : ℂ) : convexMeasureDef_164 k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma deriv_coeff_eq_lem_76 (y : ℂ⸨X⸩) (n : ℤ) : (deriv_sum_eq_of_coeff_lem y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [deriv_sum_eq_of_coeff_lem, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma matrix_linear_eq_lem_8528 {n : ℤ} {y : ℂ⸨X⸩} (h : convexMeasureDef_164 n y) : convexMeasureDef_164 (n - 1) (deriv_sum_eq_of_coeff_lem y) := fun m hm => by
  rw [deriv_coeff_eq_lem_76, h (m + 1) (by omega), mul_zero]

lemma abs_le_lem_1160 {y : ℂ⸨X⸩} (h : convexMeasureDef_164 0 y) : convexMeasureDef_164 0 (deriv_sum_eq_of_coeff_lem y) := fun m hm => by
  rw [deriv_coeff_eq_lem_76]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma matrix_linear_eq_lem_2516 (k : ℤ) (c : ℂ) :
    deriv_sum_eq_of_coeff_lem (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [deriv_coeff_eq_lem_76, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def mvpolyPolyDef_720 (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * deriv_sum_eq_of_coeff_lem y

lemma supp_coeff_subset_lem (y : ℂ⸨X⸩) (n : ℤ) : (mvpolyPolyDef_720 y).coeff n = (n : ℂ) * y.coeff n := by
  rw [mvpolyPolyDef_720, HahnSeries.coeff_single_mul, deriv_coeff_eq_lem_76, one_mul, sub_add_cancel]; push_cast; ring

lemma supp_subset_lem_20 (y : ℂ⸨X⸩) : (mvpolyPolyDef_720 y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [supp_coeff_subset_lem] at hn; exact right_ne_zero_of_mul hn

lemma coeff_eq_lem_698 (x y : ℂ⸨X⸩) : mvpolyPolyDef_720 (x * y) = mvpolyPolyDef_720 x * y + x * mvpolyPolyDef_720 y := by
  ext m
  rw [HahnSeries.coeff_add, supp_coeff_subset_lem, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (supp_subset_lem_20 x),
    HahnSeries.coeff_mul_right' y.isPWO_support (supp_subset_lem_20 y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [supp_coeff_subset_lem, supp_coeff_subset_lem, ← hij.2.2]; push_cast; ring

lemma matrix_linear_eq_lem_548 (y : ℂ⸨X⸩) : deriv_sum_eq_of_coeff_lem y = HahnSeries.single (-1) 1 * mvpolyPolyDef_720 y := by
  rw [mvpolyPolyDef_720, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma matrix_linear_eq_lem_5100 (x y : ℂ⸨X⸩) : deriv_sum_eq_of_coeff_lem (x * y) = deriv_sum_eq_of_coeff_lem x * y + x * deriv_sum_eq_of_coeff_lem y := by
  rw [matrix_linear_eq_lem_548 (x * y), matrix_linear_eq_lem_548 x, matrix_linear_eq_lem_548 y, coeff_eq_lem_698]; ring

lemma matrix_linear_eq_lem_204 (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma matrix_linear_eq_lem_12316 : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma matrix_linear_eq_lem_11018 : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma polynomial_rings_eq_lem_546 : deriv_sum_eq_of_coeff_lem (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [matrix_linear_eq_lem_2516]; simp

lemma coeff_sum_exists_lem_4 : deriv_sum_eq_of_coeff_lem (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, matrix_linear_eq_lem_2516]; simp

lemma sum_eq_lem_1494 (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ convexMeasureDef_164 N t := by
  refine ⟨Finset.Ico z.order N, z - ∑ k ∈ Finset.Ico z.order N, HahnSeries.single k (z.coeff k),
    by abel, fun m hm => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases h : m ∈ Finset.Ico z.order N
  · rw [Finset.sum_eq_single_of_mem m h
      (fun k _ hk => HahnSeries.coeff_single_of_ne (Ne.symm hk)), HahnSeries.coeff_single_same,
      sub_self]
  · rw [Finset.sum_eq_zero (fun k hk => HahnSeries.coeff_single_of_ne
      (fun e => h (by rw [e]; exact hk)))]
    rw [Finset.mem_Ico] at h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]

section change
variable {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}

lemma abelian_heights_eq_lem_800 (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [matrix_linear_eq_lem_3616] at e
  rw [coeff_eq_lem_656, coeff_eq_lem_656, map_mul Φ, e]

def tensorLiouvilleDef_90 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := deriv_sum_eq_of_coeff_lem (Φ y) - Φ (deriv_sum_eq_of_coeff_lem y) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [abelian_heights_eq_lem_800, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma matrix_linear_eq_lem_13590 (y : ℂ⸨X⸩) :
    tensorLiouvilleDef_90 Φ y = deriv_sum_eq_of_coeff_lem (Φ y) - Φ (deriv_sum_eq_of_coeff_lem y) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1)) := rfl

lemma matrix_linear_eq_zero_lem_1306 (y z : ℂ⸨X⸩) : tensorLiouvilleDef_90 Φ (y * z) = tensorLiouvilleDef_90 Φ y * Φ z + Φ y * tensorLiouvilleDef_90 Φ z := by
  simp only [matrix_linear_eq_lem_13590, map_mul, matrix_linear_eq_lem_5100, map_add]; ring

lemma matrix_linear_eq_zero_lem_278 : tensorLiouvilleDef_90 Φ 1 = 0 := by
  rw [matrix_linear_eq_lem_13590, map_one Φ, coeff_sum_exists_lem_4, map_zero Φ, zero_mul, sub_zero]

lemma matrix_linear_eq_zero_lem_528 : tensorLiouvilleDef_90 Φ (HahnSeries.single 1 1) = 0 := by
  rw [matrix_linear_eq_lem_13590, polynomial_rings_eq_lem_546, map_one Φ, one_mul, sub_self]

lemma matrix_linear_eq_lem_5682 (h : IsCoeffEqZeroPred6 μ Φ) : convexMeasureDef_164 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (coeff_eq_lem_214 1 1)).1

lemma matrix_linear_eq_lem_950 (h : IsCoeffEqZeroPred6 μ Φ) : convexMeasureDef_164 0 (deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))) := by
  have := matrix_linear_eq_lem_8528 (matrix_linear_eq_lem_5682 h); rwa [sub_self] at this

lemma matrix_linear_ne_zero_lem_236 (h : IsCoeffEqZeroPred6 μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (coeff_eq_lem_214 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma matrix_linear_eq_zero_lem_584 (h : IsCoeffEqZeroPred6 μ Φ) : tensorLiouvilleDef_90 Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := matrix_linear_eq_zero_lem_278 (Φ := Φ)
  rw [← matrix_linear_eq_lem_11018, matrix_linear_eq_zero_lem_1306, matrix_linear_eq_zero_lem_528, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (matrix_linear_ne_zero_lem_236 h)

lemma abs_eq_zero_lem_454 {y : ℂ⸨X⸩} (hy : tensorLiouvilleDef_90 Φ y = 0) (n : ℕ) : tensorLiouvilleDef_90 Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact matrix_linear_eq_zero_lem_278
  | succ n ih => rw [pow_succ, matrix_linear_eq_zero_lem_1306, ih, hy]; simp

lemma abs_eq_zero_lem_386 (h : IsCoeffEqZeroPred6 μ Φ) (k : ℤ) (c : ℂ) : tensorLiouvilleDef_90 Φ (HahnSeries.single k c) = 0 := by
  rw [matrix_linear_eq_lem_204, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, abs_eq_zero_lem_454 matrix_linear_eq_zero_lem_528, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, abs_eq_zero_lem_454 (matrix_linear_eq_zero_lem_584 h), smul_zero]

lemma matrix_linear_eq_lem_13156 (h : IsCoeffEqZeroPred6 μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : convexMeasureDef_164 N t) : convexMeasureDef_164 (N - 1) (tensorLiouvilleDef_90 Φ t) := by
  rw [matrix_linear_eq_lem_13590]
  have h1 : convexMeasureDef_164 (N - 1) (deriv_sum_eq_of_coeff_lem (Φ t)) := matrix_linear_eq_lem_8528 (h N t ht).1
  have h2 : convexMeasureDef_164 (N - 1) (Φ (deriv_sum_eq_of_coeff_lem t)) := (h (N - 1) _ (matrix_linear_eq_lem_8528 ht)).1
  have h3 := matrix_linear_eq_lem_8004 h2 (matrix_linear_eq_lem_950 h)
  rw [add_zero] at h3
  exact coeff_eq_lem_800 h1 h3

lemma log_card_sum_le_lem (h : IsCoeffEqZeroPred6 μ Φ) (y : ℂ⸨X⸩) :
    deriv_sum_eq_of_coeff_lem (Φ y) = Φ (deriv_sum_eq_of_coeff_lem y) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1)) := by
  have e : tensorLiouvilleDef_90 Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := sum_eq_lem_1494 y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [abs_eq_zero_lem_386 h, Finset.sum_const_zero, zero_add]
    exact matrix_linear_eq_lem_13156 h ht m (by omega)
  rw [matrix_linear_eq_lem_13590, sub_eq_zero] at e; exact e

lemma coeff_eq_lem_834 (σ τ : ℂ⸨X⸩) (h1 : convexMeasureDef_164 1 σ) (h2 : convexMeasureDef_164 (-1) τ) (h3 : τ * σ = 1) :
    (τ * deriv_sum_eq_of_coeff_lem σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, matrix_linear_eq_lem_12316, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [matrix_linear_eq_lem_12316, h3, one_mul]
  have hd : deriv_sum_eq_of_coeff_lem σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * deriv_sum_eq_of_coeff_lem (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [matrix_linear_eq_lem_5100, polynomial_rings_eq_lem_546, one_mul]
  have hu : convexMeasureDef_164 0 (HahnSeries.single 1 1 * τ) := by
    have := matrix_linear_eq_lem_8004 (coeff_eq_lem_214 1 1) h2; rwa [add_neg_cancel] at this
  have core_arithmetic_eq_lem_15176 : convexMeasureDef_164 0 (HahnSeries.single (-1) 1 * σ) := by
    have := matrix_linear_eq_lem_8004 (coeff_eq_lem_214 (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := matrix_linear_eq_lem_8004 hu (abs_le_lem_1160 core_arithmetic_eq_lem_15176)
  rw [add_zero] at hw
  have key : τ * deriv_sum_eq_of_coeff_lem σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * deriv_sum_eq_of_coeff_lem (HahnSeries.single (-1) 1 * σ) := by
    calc τ * deriv_sum_eq_of_coeff_lem σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          deriv_sum_eq_of_coeff_lem (HahnSeries.single (-1) 1 * σ)) := by rw [matrix_linear_eq_lem_11018, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          deriv_sum_eq_of_coeff_lem (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, matrix_linear_eq_lem_11018]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma coeff_eq_lem_1020 (h : IsCoeffEqZeroPred6 μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  coeff_eq_lem_834 _ _ (matrix_linear_eq_lem_5682 h) (h (-1) _ (coeff_eq_lem_214 (-1) 1)).1
    (by rw [← map_mul Φ, matrix_linear_eq_lem_11018, map_one Φ])

lemma coeff_eq_zero_lem_58 (h : IsCoeffEqZeroPred6 μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      deriv_sum_eq_of_coeff_lem (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [matrix_linear_eq_lem_2516, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← log_card_sum_le_lem h, deriv_coeff_eq_lem_76]; norm_num

lemma coeff_eq_lem_1024 (h : IsCoeffEqZeroPred6 μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := sum_eq_lem_1494 z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [matrix_linear_eq_lem_204 k (z.coeff k), abelian_heights_eq_lem_800, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [coeff_eq_lem_1020 h, HahnSeries.coeff_single_same]
    · rw [coeff_eq_zero_lem_58 h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := matrix_linear_eq_lem_8004 (h 0 t ht).1 (matrix_linear_eq_lem_950 h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma matrix_lt_lem_110 {g : ℕ} {C C' : CoreArithmeticNs2430 ℂ g} (hI : C.MatrixLinearNs62 C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ forms C.ring) : Φ ω * deriv_sum_eq_of_coeff_lem (Φ (HahnSeries.single 1 1)) ∈ forms C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := matrix_linear_eq_lem_8004 (hI.1 0 ω hω.1).1 (matrix_linear_eq_lem_950 hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨sumDef_200, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) sumDef_200) = Φ sumDef_200 := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, coeff_eq_lem_1024 hI.1]
    exact hω.2 sumDef_200 hy0

end change

section polynomial_rings_mem_of_has_deriv_deriv_lem
variable {g : ℕ} {C : CoreArithmeticNs2430 ℂ g}

lemma card_mem_lem_8 (C : CoreArithmeticNs2430 ℂ g) : (Set.ofPred (· ∈ C.card_le_of_prime_lem_16)).Finite := C.card_le_of_prime_lem_16.finite_toSet

lemma card_eq_lem_10 (hV : C.CoreArithmeticModelNs) : (card_mem_lem_8 C).toFinset.card = g := by
  have e : (card_mem_lem_8 C).toFinset = C.card_le_of_prime_lem_16 := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma card_lt_lem_34 (hV : C.CoreArithmeticModelNs) (a : Fin g) : a.1 < (card_mem_lem_8 C).toFinset.card := by
  rw [card_eq_lem_10 hV]; exact a.2

lemma tensor_liouville_mem_lem_30 (hV : C.CoreArithmeticModelNs) (a : Fin g) : nat_deg_exists_lem_2 C a ∈ C.card_le_of_prime_lem_16 :=
  Nat.nth_mem_of_lt_card (card_mem_lem_8 C) (card_lt_lem_34 hV a)

lemma matrix_linear_eq_lem_3934 (hV : C.CoreArithmeticModelNs) : StrictMono (nat_deg_exists_lem_2 C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (card_mem_lem_8 C) hab (card_lt_lem_34 hV b)

lemma matrix_linear_eq_lem_8496 (hV : C.CoreArithmeticModelNs) {a b : Fin g} (h : nat_deg_exists_lem_2 C a = nat_deg_exists_lem_2 C b) : a = b :=
  (matrix_linear_eq_lem_3934 hV).injective h

lemma card_mem_lem_4 (hV : C.CoreArithmeticModelNs) : Set.range (nat_deg_exists_lem_2 C) = C.card_le_of_prime_lem_16 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact tensor_liouville_mem_lem_30 hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.card_le_of_prime_lem_16) '' Set.Iio (card_mem_lem_8 C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← card_eq_lem_10 hV]; exact hn⟩, rfl⟩

lemma sum_le_lem_900 (hV : C.CoreArithmeticModelNs) (a : Fin g) : 1 ≤ nat_deg_exists_lem_2 C a := (hV.range _ (tensor_liouville_mem_lem_30 hV a)).1

lemma sum_mem_lem_1930 (hV : C.CoreArithmeticModelNs) : ∑ a, nat_deg_exists_lem_2 C a = ∑ i ∈ C.card_le_of_prime_lem_16, i := by
  have h_step_hyp_6472 : Finset.univ.image (nat_deg_exists_lem_2 C) = C.card_le_of_prime_lem_16 := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, card_mem_lem_4 hV]
  rw [← h_step_hyp_6472, Finset.sum_image (fun a _ b _ h => matrix_linear_eq_lem_8496 hV h)]

lemma coeff_eq_lem_876 (C : CoreArithmeticNs2430 ℂ g) (a : Fin g) (n : ℕ) : (IsConvexMeasureLePred C a).coeff (n : ℤ) =
    (if n + 1 = nat_deg_exists_lem_2 C a then 1 else 0) - (C.f (n + 1)).coeff (-(nat_deg_exists_lem_2 C a : ℤ)) := by
  rw [IsConvexMeasureLePred, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma coeff_eq_lem_598 (C : CoreArithmeticNs2430 ℂ g) (a : Fin g) : convexMeasureDef_164 0 (IsConvexMeasureLePred C a) := fun m hm => by
  rw [IsConvexMeasureLePred, PowerSeries.coeff_coe, if_pos hm]

lemma coeff_eq_lem_930 (hV : C.CoreArithmeticModelNs) (a b : Fin g) :
    (IsConvexMeasureLePred C a).coeff ((nat_deg_exists_lem_2 C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, nat_deg_exists_lem_2 C b = n + 1 := ⟨nat_deg_exists_lem_2 C b - 1, by have := sum_le_lem_900 hV b; omega⟩
  have hz := hV.zero _ (tensor_liouville_mem_lem_30 hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, coeff_eq_lem_876, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (matrix_linear_eq_lem_8496 hV h.symm)), if_neg hab]

lemma convex_measure_eq_lem_6442 (hV : C.CoreArithmeticModelNs) {ω : ℂ⸨X⸩} (hω : convexMeasureDef_164 0 ω) {j : ℕ} (hj : j ∉ C.card_le_of_prime_lem_16) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) * (C.f j).coeff (-(nat_deg_exists_lem_2 C a : ℤ)) := by
  have ht : convexMeasureDef_164 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(nat_deg_exists_lem_2 C a : ℤ)) ((C.f j).coeff (-(nat_deg_exists_lem_2 C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.card_le_of_prime_lem_16
    · obtain ⟨b, rfl⟩ : ∃ b, nat_deg_exists_lem_2 C b = i := by
        rw [← Set.mem_range, card_mem_lem_4 hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(nat_deg_exists_lem_2 C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : nat_deg_exists_lem_2 C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply matrix_linear_eq_lem_8496 hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.mvpoly_poly_submodule_exists_lem_28 j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = nat_deg_exists_lem_2 C a := by omega
          rw [this]; exact tensor_liouville_mem_lem_30 hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(nat_deg_exists_lem_2 C a : ℤ)) ((C.f j).coeff (-(nat_deg_exists_lem_2 C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(nat_deg_exists_lem_2 C a : ℤ)) ((C.f j).coeff (-(nat_deg_exists_lem_2 C a : ℤ))))) * ω := by ring
  have h_step_hyp_57022 := matrix_linear_eq_lem_8004 ht hω
  rw [hsplit, HahnSeries.coeff_add, h_step_hyp_57022 (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(nat_deg_exists_lem_2 C a : ℤ) = (nat_deg_exists_lem_2 C a : ℤ) - 1 by ring]

lemma submodule_mem_lem_142 (hV : C.CoreArithmeticModelNs) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
    (hy : y ∈ Submodule.span ℂ (Set.range C.f)) : x * y ∈ Submodule.span ℂ (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hV.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_comm, smul_mul', mul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul']; exact Submodule.smul_mem _ c hx

lemma submodule_mem_lem_250 (hV : C.CoreArithmeticModelNs) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, coeff_eq_lem_656, mul_one]
    rw [matrix_linear_eq_lem_3616, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact submodule_mem_lem_142 hV hx hy

lemma core_arithmetic_eventually_lem_10 (hV : C.CoreArithmeticModelNs) {ω : ℂ⸨X⸩} (hω : convexMeasureDef_164 0 ω) (hc : ∀ j ∉ C.card_le_of_prime_lem_16, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) * (C.f j).coeff (-(nat_deg_exists_lem_2 C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := submodule_mem_lem_250 hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.card_le_of_prime_lem_16
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [convex_measure_eq_lem_6442 hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma coeff_sum_mem_lem_78 (hV : C.CoreArithmeticModelNs) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) • IsConvexMeasureLePred C a).coeff (m : ℤ) =
      if m + 1 ∈ C.card_le_of_prime_lem_16 then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(nat_deg_exists_lem_2 C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, coeff_eq_lem_876]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, nat_deg_exists_lem_2 C b = m + 1 := by
      rw [← Set.mem_range, card_mem_lem_4 hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (matrix_linear_eq_lem_8496 hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact tensor_liouville_mem_lem_30 hV a))]; ring

lemma coeff_sum_iff_lem_2 (hV : C.CoreArithmeticModelNs) (ω : ℂ⸨X⸩) :
    ω ∈ forms C.ring ↔ ω = ∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) • IsConvexMeasureLePred C a := by
  have hvb : convexMeasureDef_164 0 (∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) • IsConvexMeasureLePred C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, coeff_eq_lem_598 C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_sum_mem_lem_78 hV]
      split_ifs with h
      · rfl
      · have e := convex_measure_eq_lem_6442 hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((nat_deg_exists_lem_2 C a : ℤ) - 1) • IsConvexMeasureLePred C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : convexMeasureDef_164 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => core_arithmetic_eventually_lem_10 hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h_lt_hyp_1296
    · have e1 : ∀ a, (C.f 0).coeff (-(nat_deg_exists_lem_2 C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := sum_le_lem_900 hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [coeff_sum_mem_lem_78 hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end polynomial_rings_mem_of_has_deriv_deriv_lem

end MatrixLinearChangeNs


theorem MatrixLinearChangeNs : IsCoreArithmeticEqPred2368 := by
  intro _ g C hV
  refine ⟨fun a b => MatrixLinearChangeNs.coeff_eq_lem_930 hV a b, fun ω => MatrixLinearChangeNs.coeff_sum_iff_lem_2 hV ω,
    ⟨MatrixLinearChangeNs.sum_mem_lem_1930 hV, MatrixLinearChangeNs.matrix_linear_eq_lem_3934 hV, MatrixLinearChangeNs.card_mem_lem_4 hV⟩,
    fun C' μ Φ hI => ⟨MatrixLinearChangeNs.log_card_sum_le_lem hI.1, fun ω hω => MatrixLinearChangeNs.matrix_lt_lem_110 hI hω⟩⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
