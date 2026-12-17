import Proofs.NumberField.NumberFieldPlaceMvpoly135
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

section

noncomputable section
namespace aux_sym_5167.AuxNs3002.AuxNs85
open aux_sym_5167.AuxNs3002 Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
  MeasureTheory Matrix
open scoped nonZeroDivisors Classical

def numberFieldPlaceIdealDef_4 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def AuxNs4653 : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ numberFieldPlaceIdealDef_4 w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        exp (∑ᶠ w, (e w : ℝ) * log (numberFieldPlaceIdealDef_4 w))

end aux_sym_5167.AuxNs3002.AuxNs85

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs3002.AuxNs85
open NumberField IsDedekindDomain Real
open scoped nonZeroDivisors

namespace AuxNs4653

variable {K : Type} [Field K] [NumberField K]

theorem exp_lem_65 (v : HeightOneSpectrum (𝓞 K)) {u : K} (hu : u ≠ 0) :
    v.valuation K u =
      WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ u)) := by
  classical
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ u
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu
  have h_step_26873 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu) h_step_26873,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ (nonZeroDivisors.coe_ne_zero d), ← WithZero.exp_sub]
  congr 1
  ring

theorem eq_of_place_lem_11 (w : FinitePlace K) {a : K} (ha : a ≠ 0) :
    w a = numberFieldPlaceIdealDef_4 w ^ (-FractionalIdeal.count K w.maximalIdeal
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', exp_lem_65 _ ha,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have aux_sym_5417 : ∀ n : ℤ, Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := n))) = n :=
    fun _ => rfl
  rw [aux_sym_5417]
  simp [numberFieldPlaceIdealDef_4]

theorem aux_le_lem_8414 {X : FractionalIdeal (𝓞 K)⁰ K} (hX : X ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ FractionalIdeal.count K v X) : X ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hX]
  have aux_sym_5406 : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v X =
        ((v.asIdeal ^ (FractionalIdeal.count K v X).toNat : Ideal (𝓞 K)) :
            FractionalIdeal (𝓞 K)⁰ K) := by
    intro v
    rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast, Int.toNat_of_nonneg (h v)]
  simp_rw [aux_sym_5406]
  rw [← FractionalIdeal.coeIdeal_finprod (𝓞 K)⁰ K (le_refl _)]
  exact FractionalIdeal.coeIdeal_le_one

theorem aux_iff_lem_277 {J : FractionalIdeal (𝓞 K)⁰ K} (aux_sym_5952 : J ≠ 0) {a : K} (ha : a ≠ 0) :
    a ∈ J ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v J ≤ FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
  have hA : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  refine ⟨fun h v => FractionalIdeal.count_mono K v hA h, fun h => ?_⟩
  have hX : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ ≠ 0 := mul_ne_zero hA (inv_ne_zero aux_sym_5952)
  have hle := aux_le_lem_8414 hX fun v => by
    rw [FractionalIdeal.count_mul K v hA (inv_ne_zero aux_sym_5952), FractionalIdeal.count_inv]
    linarith [h v]
  calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ * J := by
        rw [inv_mul_cancel_right₀ aux_sym_5952]
    _ ≤ 1 * J := mul_le_mul_left hle J
    _ = J := one_mul J

def placeFinsetProdDef_2 (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ w ∈ T, Units.mk0 (w.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr w.maximalIdeal.ne_bot) ^ e w

open Classical in
theorem mem_of_place_finset_lem_2 (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ)
    (w₀ : FinitePlace K) :
    FractionalIdeal.count K w₀.maximalIdeal (placeFinsetProdDef_2 T e : FractionalIdeal (𝓞 K)⁰ K) =
      if w₀ ∈ T then e w₀ else 0 := by
  classical
  rw [placeFinsetProdDef_2, Units.coe_prod, FractionalIdeal.count_prod K _ _ _ fun w _ => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_ne_zero _ (Units.ne_zero _)]
  simp_rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, FinitePlace.maximalIdeal_inj]
  simp

theorem prod_mem_of_place_finset_lem (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal.absNorm (placeFinsetProdDef_2 T e : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ w ∈ T, numberFieldPlaceIdealDef_4 w ^ e w := by
  rw [placeFinsetProdDef_2, Units.coe_prod, map_prod, Rat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_zpow, Rat.cast_natCast, numberFieldPlaceIdealDef_4]

theorem lt_of_place_lem_10 (w : FinitePlace K) : 1 < numberFieldPlaceIdealDef_4 w := by
  rw [numberFieldPlaceIdealDef_4]
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

end AuxNs4653

open AuxNs4653 in
theorem aux_lem_24380 : AuxNs4653 := by
  intro K _ _ e he
  classical
  have h_step_40890 : ∀ w, FractionalIdeal.count K w.maximalIdeal
      (placeFinsetProdDef_2 he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) = e w := by
    intro w
    rw [mem_of_place_finset_lem_2]
    split_ifs with h
    · rfl
    · exact (by simpa using h : e w = 0).symm
  refine ⟨placeFinsetProdDef_2 he.toFinset e, fun a => ?_, ?_⟩
  · change _ ↔ ∀ w : FinitePlace K, w a ≤ numberFieldPlaceIdealDef_4 w ^ (-e w)
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [FractionalIdeal.zero_mem, map_zero, true_iff]
      exact fun w => (zpow_pos ((zero_lt_one).trans (lt_of_place_lem_10 w)) _).le
    rw [aux_iff_lem_277 (Units.ne_zero _) ha]
    have key : ∀ w : FinitePlace K, w a ≤ numberFieldPlaceIdealDef_4 w ^ (-e w) ↔
        FractionalIdeal.count K w.maximalIdeal
            (placeFinsetProdDef_2 he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) ≤
          FractionalIdeal.count K w.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
      intro w
      rw [eq_of_place_lem_11 w ha, zpow_le_zpow_iff_right₀ (lt_of_place_lem_10 w), h_step_40890, neg_le_neg_iff]
    simp_rw [key]
    refine ⟨fun h w => h _, fun h v => ?_⟩
    have aux_sym_6589 := h (FinitePlace.mk v)
    rwa [FinitePlace.maximalIdeal_mk] at aux_sym_6589
  · rw [prod_mem_of_place_finset_lem, finsum_eq_sum_of_support_subset _ (s := he.toFinset) fun w hw => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hw
      simpa using hw.1, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hpos : 0 < numberFieldPlaceIdealDef_4 w := (zero_lt_one).trans (lt_of_place_lem_10 w)
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]

end aux_sym_5167.AuxNs3002.AuxNs85

end

end
