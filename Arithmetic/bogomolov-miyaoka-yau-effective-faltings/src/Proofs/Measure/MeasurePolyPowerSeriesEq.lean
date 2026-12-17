import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs2561

lemma laurent_eq_of_complex_lem_2 (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma laurent_alg_hom_eq_lem_7 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [laurent_eq_of_complex_lem_2, laurent_eq_of_complex_lem_2, mul_assoc]

def aux_sym_2010 (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma iff_of_laurent_complex_lem {n : ℤ} {y : ℂ⸨X⸩} : aux_sym_2010 n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma of_laurent_complex_lem_4 {a b : ℤ} {x y : ℂ⸨X⸩} (hx : aux_sym_2010 a x) (hy : aux_sym_2010 b y) : aux_sym_2010 (a + b) (x * y) := by
  rw [iff_of_laurent_complex_lem] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma of_laurent_complex_lem_8 {n : ℤ} {x y : ℂ⸨X⸩} (hx : aux_sym_2010 n x) (hy : aux_sym_2010 n y) : aux_sym_2010 n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma laurent_of_complex_lem (k : ℤ) (c : ℂ) : aux_sym_2010 k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma complex_coeff_eq_of_laurent_lem_3 (y : ℂ⸨X⸩) (n : ℤ) : (aux_sym_1508 y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [aux_sym_1508, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma of_laurent_complex_lem_5 {n : ℤ} {y : ℂ⸨X⸩} (h : aux_sym_2010 n y) : aux_sym_2010 (n - 1) (aux_sym_1508 y) := fun m hm => by
  rw [complex_coeff_eq_of_laurent_lem_3, h (m + 1) (by omega), mul_zero]

lemma of_laurent_complex_lem_3 {y : ℂ⸨X⸩} (h : aux_sym_2010 0 y) : aux_sym_2010 0 (aux_sym_1508 y) := fun m hm => by
  rw [complex_coeff_eq_of_laurent_lem_3]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma laurent_complex_eq_lem_4 (k : ℤ) (c : ℂ) :
    aux_sym_1508 (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [complex_coeff_eq_of_laurent_lem_3, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def aux_sym_5344 (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * aux_sym_1508 y

lemma complex_coeff_eq_of_laurent_lem (y : ℂ⸨X⸩) (n : ℤ) : (aux_sym_5344 y).coeff n = (n : ℂ) * y.coeff n := by
  rw [aux_sym_5344, HahnSeries.coeff_single_mul, complex_coeff_eq_of_laurent_lem_3, one_mul, sub_add_cancel]; push_cast; ring

lemma subset_of_laurent_complex_lem_2 (y : ℂ⸨X⸩) : (aux_sym_5344 y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [complex_coeff_eq_of_laurent_lem] at hn; exact right_ne_zero_of_mul hn

lemma aux_lem_22763 (x y : ℂ⸨X⸩) : aux_sym_5344 (x * y) = aux_sym_5344 x * y + x * aux_sym_5344 y := by
  ext m
  rw [HahnSeries.coeff_add, complex_coeff_eq_of_laurent_lem, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (subset_of_laurent_complex_lem_2 x),
    HahnSeries.coeff_mul_right' y.isPWO_support (subset_of_laurent_complex_lem_2 y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [complex_coeff_eq_of_laurent_lem, complex_coeff_eq_of_laurent_lem, ← hij.2.2]; push_cast; ring

lemma laurent_eq_of_complex_lem (y : ℂ⸨X⸩) : aux_sym_1508 y = HahnSeries.single (-1) 1 * aux_sym_5344 y := by
  rw [aux_sym_5344, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma eq_of_laurent_complex_lem_2 (x y : ℂ⸨X⸩) : aux_sym_1508 (x * y) = aux_sym_1508 x * y + x * aux_sym_1508 y := by
  rw [laurent_eq_of_complex_lem (x * y), laurent_eq_of_complex_lem x, laurent_eq_of_complex_lem y, aux_lem_22763]; ring

lemma laurent_complex_eq_lem_2 (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma laurent_complex_eq_lem_8 : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma laurent_complex_eq_lem_7 : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma aux_eq_lem_1390 : aux_sym_1508 (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [laurent_complex_eq_lem_4]; simp

lemma aux_sym_4909 : aux_sym_1508 (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, laurent_complex_eq_lem_4]; simp

lemma aux_decl_758 (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ aux_sym_2010 N t := by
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

lemma eq_of_complex_lem_259 (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [laurent_alg_hom_eq_lem_7] at e
  rw [laurent_eq_of_complex_lem_2, laurent_eq_of_complex_lem_2, map_mul Φ, e]

def aux_sym_4047 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := aux_sym_1508 (Φ y) - Φ (aux_sym_1508 y) * aux_sym_1508 (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [eq_of_complex_lem_259, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma laurent_eq_of_complex_lem_3 (y : ℂ⸨X⸩) :
    aux_sym_4047 Φ y = aux_sym_1508 (Φ y) - Φ (aux_sym_1508 y) * aux_sym_1508 (Φ (HahnSeries.single 1 1)) := rfl

lemma eq_of_laurent_complex_lem_7 (y z : ℂ⸨X⸩) : aux_sym_4047 Φ (y * z) = aux_sym_4047 Φ y * Φ z + Φ y * aux_sym_4047 Φ z := by
  simp only [laurent_eq_of_complex_lem_3, map_mul, eq_of_laurent_complex_lem_2, map_add]; ring

lemma aux_eq_zero_lem_394 : aux_sym_4047 Φ 1 = 0 := by
  rw [laurent_eq_of_complex_lem_3, map_one Φ, aux_sym_4909, map_zero Φ, zero_mul, sub_zero]

lemma laurent_eq_zero_lem : aux_sym_4047 Φ (HahnSeries.single 1 1) = 0 := by
  rw [laurent_eq_of_complex_lem_3, aux_eq_lem_1390, map_one Φ, one_mul, sub_self]

lemma laurent_lem_10 (h : auxDef_8378 μ Φ) : aux_sym_2010 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (laurent_of_complex_lem 1 1)).1

lemma laurent_lem_2 (h : auxDef_8378 μ Φ) : aux_sym_2010 0 (aux_sym_1508 (Φ (HahnSeries.single 1 1))) := by
  have := of_laurent_complex_lem_5 (laurent_lem_10 h); rwa [sub_self] at this

lemma laurent_ne_zero_lem (h : auxDef_8378 μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (laurent_of_complex_lem 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma laurent_eq_zero_lem_2 (h : auxDef_8378 μ Φ) : aux_sym_4047 Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := aux_eq_zero_lem_394 (Φ := Φ)
  rw [← laurent_complex_eq_lem_7, eq_of_laurent_complex_lem_7, laurent_eq_zero_lem, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (laurent_ne_zero_lem h)

lemma eq_zero_of_laurent_complex_lem_3 {y : ℂ⸨X⸩} (hy : aux_sym_4047 Φ y = 0) (n : ℕ) : aux_sym_4047 Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact aux_eq_zero_lem_394
  | succ n ih => rw [pow_succ, eq_of_laurent_complex_lem_7, ih, hy]; simp

lemma laurent_eq_zero_of_complex_lem (h : auxDef_8378 μ Φ) (k : ℤ) (c : ℂ) : aux_sym_4047 Φ (HahnSeries.single k c) = 0 := by
  rw [laurent_complex_eq_lem_2, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, eq_zero_of_laurent_complex_lem_3 laurent_eq_zero_lem, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, eq_zero_of_laurent_complex_lem_3 (laurent_eq_zero_lem_2 h), smul_zero]

lemma of_laurent_complex_lem_10 (h : auxDef_8378 μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : aux_sym_2010 N t) : aux_sym_2010 (N - 1) (aux_sym_4047 Φ t) := by
  rw [laurent_eq_of_complex_lem_3]
  have h1 : aux_sym_2010 (N - 1) (aux_sym_1508 (Φ t)) := of_laurent_complex_lem_5 (h N t ht).1
  have h2 : aux_sym_2010 (N - 1) (Φ (aux_sym_1508 t)) := (h (N - 1) _ (of_laurent_complex_lem_5 ht)).1
  have h3 := of_laurent_complex_lem_4 h2 (laurent_lem_2 h)
  rw [add_zero] at h3
  exact of_laurent_complex_lem_8 h1 h3

lemma aux_decl_49 (h : auxDef_8378 μ Φ) (y : ℂ⸨X⸩) :
    aux_sym_1508 (Φ y) = Φ (aux_sym_1508 y) * aux_sym_1508 (Φ (HahnSeries.single 1 1)) := by
  have e : aux_sym_4047 Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := aux_decl_758 y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [laurent_eq_zero_of_complex_lem h, Finset.sum_const_zero, zero_add]
    exact of_laurent_complex_lem_10 h ht m (by omega)
  rw [laurent_eq_of_complex_lem_3, sub_eq_zero] at e; exact e

lemma coeff_eq_of_laurent_complex_lem_4 (σ τ : ℂ⸨X⸩) (h1 : aux_sym_2010 1 σ) (h2 : aux_sym_2010 (-1) τ) (h3 : τ * σ = 1) :
    (τ * aux_sym_1508 σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, laurent_complex_eq_lem_8, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [laurent_complex_eq_lem_8, h3, one_mul]
  have hd : aux_sym_1508 σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * aux_sym_1508 (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [eq_of_laurent_complex_lem_2, aux_eq_lem_1390, one_mul]
  have hu : aux_sym_2010 0 (HahnSeries.single 1 1 * τ) := by
    have := of_laurent_complex_lem_4 (laurent_of_complex_lem 1 1) h2; rwa [add_neg_cancel] at this
  have aux_sym_6589 : aux_sym_2010 0 (HahnSeries.single (-1) 1 * σ) := by
    have := of_laurent_complex_lem_4 (laurent_of_complex_lem (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := of_laurent_complex_lem_4 hu (of_laurent_complex_lem_3 aux_sym_6589)
  rw [add_zero] at hw
  have key : τ * aux_sym_1508 σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * aux_sym_1508 (HahnSeries.single (-1) 1 * σ) := by
    calc τ * aux_sym_1508 σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          aux_sym_1508 (HahnSeries.single (-1) 1 * σ)) := by rw [laurent_complex_eq_lem_7, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          aux_sym_1508 (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, laurent_complex_eq_lem_7]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma laurent_coeff_eq_lem_5 (h : auxDef_8378 μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * aux_sym_1508 (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  coeff_eq_of_laurent_complex_lem_4 _ _ (laurent_lem_10 h) (h (-1) _ (laurent_of_complex_lem (-1) 1)).1
    (by rw [← map_mul Φ, laurent_complex_eq_lem_7, map_one Φ])

lemma laurent_coeff_eq_zero_lem (h : auxDef_8378 μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * aux_sym_1508 (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      aux_sym_1508 (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [laurent_complex_eq_lem_4, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← aux_decl_49 h, complex_coeff_eq_of_laurent_lem_3]; norm_num

lemma aux_eq_lem_16517 (h : auxDef_8378 μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * aux_sym_1508 (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := aux_decl_758 z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      aux_sym_1508 (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [laurent_complex_eq_lem_2 k (z.coeff k), eq_of_complex_lem_259, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [laurent_coeff_eq_lem_5 h, HahnSeries.coeff_single_same]
    · rw [laurent_coeff_eq_zero_lem h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := of_laurent_complex_lem_4 (h 0 t ht).1 (laurent_lem_2 h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma aux_lem_21654 {g : ℕ} {C C' : AuxStruct209 ℂ g} (hI : C.AuxNs199 C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ aux_sym_4531 C.ring) : Φ ω * aux_sym_1508 (Φ (HahnSeries.single 1 1)) ∈ aux_sym_4531 C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := of_laurent_complex_lem_4 (hI.1 0 ω hω.1).1 (laurent_lem_2 hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨aux_sym_3129, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) aux_sym_3129) = Φ aux_sym_3129 := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, aux_eq_lem_16517 hI.1]
    exact hω.2 aux_sym_3129 hy0

end change

section aux_sym_5632
variable {g : ℕ} {C : AuxStruct209 ℂ g}

lemma mem_of_complex_lem_20 (C : AuxStruct209 ℂ g) : (Set.ofPred (· ∈ C.aux_sym_7455)).Finite := C.aux_sym_7455.finite_toSet

lemma aux_lem_335 (hV : C.AuxNs91) : (mem_of_complex_lem_20 C).toFinset.card = g := by
  have e : (mem_of_complex_lem_20 C).toFinset = C.aux_sym_7455 := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma card_lt_lem_18 (hV : C.AuxNs91) (a : Fin g) : a.1 < (mem_of_complex_lem_20 C).toFinset.card := by
  rw [aux_lem_335 hV]; exact a.2

lemma aux_sym_5745 (hV : C.AuxNs91) (a : Fin g) : aux_sym_233 C a ∈ C.aux_sym_7455 :=
  Nat.nth_mem_of_lt_card (mem_of_complex_lem_20 C) (card_lt_lem_18 hV a)

lemma aux_lem_9304 (hV : C.AuxNs91) : StrictMono (aux_sym_233 C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (mem_of_complex_lem_20 C) hab (card_lt_lem_18 hV b)

lemma aux_sym_6711 (hV : C.AuxNs91) {a b : Fin g} (h : aux_sym_233 C a = aux_sym_233 C b) : a = b :=
  (aux_lem_9304 hV).injective h

lemma aux_eq_lem_671 (hV : C.AuxNs91) : Set.range (aux_sym_233 C) = C.aux_sym_7455 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact aux_sym_5745 hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.aux_sym_7455) '' Set.Iio (mem_of_complex_lem_20 C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← aux_lem_335 hV]; exact hn⟩, rfl⟩

lemma aux_le_lem_6250 (hV : C.AuxNs91) (a : Fin g) : 1 ≤ aux_sym_233 C a := (hV.range _ (aux_sym_5745 hV a)).1

lemma sum_eq_lem_812 (hV : C.AuxNs91) : ∑ a, aux_sym_233 C a = ∑ i ∈ C.aux_sym_7455, i := by
  have h_step_5657 : Finset.univ.image (aux_sym_233 C) = C.aux_sym_7455 := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, aux_eq_lem_671 hV]
  rw [← h_step_5657, Finset.sum_image (fun a _ b _ h => aux_sym_6711 hV h)]

lemma coeff_eq_of_complex_lem_16 (C : AuxStruct209 ℂ g) (a : Fin g) (n : ℕ) : (aux_sym_36 C a).coeff (n : ℤ) =
    (if n + 1 = aux_sym_233 C a then 1 else 0) - (C.f (n + 1)).coeff (-(aux_sym_233 C a : ℤ)) := by
  rw [aux_sym_36, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma of_complex_lem_524 (C : AuxStruct209 ℂ g) (a : Fin g) : aux_sym_2010 0 (aux_sym_36 C a) := fun m hm => by
  rw [aux_sym_36, PowerSeries.coeff_coe, if_pos hm]

lemma aux_sym_10092 (hV : C.AuxNs91) (a b : Fin g) :
    (aux_sym_36 C a).coeff ((aux_sym_233 C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, aux_sym_233 C b = n + 1 := ⟨aux_sym_233 C b - 1, by have := aux_le_lem_6250 hV b; omega⟩
  have hz := hV.zero _ (aux_sym_5745 hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, coeff_eq_of_complex_lem_16, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (aux_sym_6711 hV h.symm)), if_neg hab]

lemma aux_eq_lem_13953 (hV : C.AuxNs91) {ω : ℂ⸨X⸩} (hω : aux_sym_2010 0 ω) {j : ℕ} (hj : j ∉ C.aux_sym_7455) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) * (C.f j).coeff (-(aux_sym_233 C a : ℤ)) := by
  have ht : aux_sym_2010 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(aux_sym_233 C a : ℤ)) ((C.f j).coeff (-(aux_sym_233 C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.aux_sym_7455
    · obtain ⟨b, rfl⟩ : ∃ b, aux_sym_233 C b = i := by
        rw [← Set.mem_range, aux_eq_lem_671 hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(aux_sym_233 C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : aux_sym_233 C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply aux_sym_6711 hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.aux_sym_8234 j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = aux_sym_233 C a := by omega
          rw [this]; exact aux_sym_5745 hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(aux_sym_233 C a : ℤ)) ((C.f j).coeff (-(aux_sym_233 C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(aux_sym_233 C a : ℤ)) ((C.f j).coeff (-(aux_sym_233 C a : ℤ))))) * ω := by ring
  have h_step_50472 := of_laurent_complex_lem_4 ht hω
  rw [hsplit, HahnSeries.coeff_add, h_step_50472 (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(aux_sym_233 C a : ℤ) = (aux_sym_233 C a : ℤ) - 1 by ring]

lemma submodule_lem_11 (hV : C.AuxNs91) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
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

lemma submodule_complex_mem_of_laurent_lem (hV : C.AuxNs91) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, laurent_eq_of_complex_lem_2, mul_one]
    rw [laurent_alg_hom_eq_lem_7, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact submodule_lem_11 hV hx hy

lemma aux_lem_1295 (hV : C.AuxNs91) {ω : ℂ⸨X⸩} (hω : aux_sym_2010 0 ω) (hc : ∀ j ∉ C.aux_sym_7455, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) * (C.f j).coeff (-(aux_sym_233 C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := submodule_complex_mem_of_laurent_lem hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.aux_sym_7455
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [aux_eq_lem_13953 hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma coeff_sum_mem_of_laurent_lem (hV : C.AuxNs91) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) • aux_sym_36 C a).coeff (m : ℤ) =
      if m + 1 ∈ C.aux_sym_7455 then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(aux_sym_233 C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, coeff_eq_of_complex_lem_16]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, aux_sym_233 C b = m + 1 := by
      rw [← Set.mem_range, aux_eq_lem_671 hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (aux_sym_6711 hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact aux_sym_5745 hV a))]; ring

lemma aux_iff_lem_2001 (hV : C.AuxNs91) (ω : ℂ⸨X⸩) :
    ω ∈ aux_sym_4531 C.ring ↔ ω = ∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) • aux_sym_36 C a := by
  have hvb : aux_sym_2010 0 (∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) • aux_sym_36 C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, of_complex_lem_524 C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_sum_mem_of_laurent_lem hV]
      split_ifs with h
      · rfl
      · have e := aux_eq_lem_13953 hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((aux_sym_233 C a : ℤ) - 1) • aux_sym_36 C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : aux_sym_2010 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => aux_lem_1295 hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h_step_32107
    · have e1 : ∀ a, (C.f 0).coeff (-(aux_sym_233 C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := aux_le_lem_6250 hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [coeff_sum_mem_of_laurent_lem hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end aux_sym_5632

end AuxNs2561


theorem AuxNs2561 : auxDef_11177 := by
  intro _ g C hV
  refine ⟨fun a b => AuxNs2561.aux_sym_10092 hV a b, fun ω => AuxNs2561.aux_iff_lem_2001 hV ω,
    ⟨AuxNs2561.sum_eq_lem_812 hV, AuxNs2561.aux_lem_9304 hV, AuxNs2561.aux_eq_lem_671 hV⟩,
    fun C' μ Φ hI => ⟨AuxNs2561.aux_decl_49 hI.1, fun ω hω => AuxNs2561.aux_lem_21654 hI hω⟩⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
