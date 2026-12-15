module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs1194
variable {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R R' : ℝ}

theorem computable_exists_lem_38 (hy : ConvexMeasureNs1194 y δ R) : y.ConvexMeasureNs78 R :=
  ⟨fun _ ha => top_unique (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem convex_measure_le_lem_4340 (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.ConvexMeasureNs78 R) : ConvexMeasureNs1194 y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem convex_measure_lt_lem_136 (hy : ConvexMeasureNs1194 y δ R) (h : R ≤ R') : ConvexMeasureNs1194 y δ R' :=
  convex_measure_le_lem_4340 hy.1 ⟨fun a ha => (computable_exists_lem_38 hy).low a (by linarith), fun a ha => (computable_exists_lem_38 hy).high a (by linarith)⟩

theorem abs_lt_lem_430 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 y δ (⌊R / δ⌋₊ * δ) := by
  have hN : R < (⌊R / δ⌋₊ + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  refine ⟨hy.1, top_unique ?_, fun a ha => ?_⟩
  · calc ⊤ = y.step (δ * ⌈-R / δ⌉) := by rw [← hy.1 (-R), hy.2.1]
      _ ≤ _ := y.anti ?_
    have c : -(⌊R / δ⌋₊ : ℝ) ≤ ⌈-R / δ⌉ := by
      exact_mod_cast (Int.le_ceil_iff (z := -(⌊R / δ⌋₊ : ℤ))).2 (by push_cast; rw [lt_div_iff₀ hδ]; linarith)
    linarith [mul_le_mul_of_nonneg_left c hδ.le]
  · have c : (⌊R / δ⌋₊ : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have c' : (⌊R / δ⌋₊ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.add_one_le_iff.2 c
    rw [hy.1 a]
    exact hy.2.2 _ (by linarith [mul_le_mul_of_nonneg_left c' hδ.le])

theorem convex_measure_eq_lem_52 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h | h
  · exact .inl ((computable_exists_lem_38 hy).low a h)
  rcases le_or_gt a R with h' | h'
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;>
      exact (div_le_div_iff_of_pos_right hδ).2 (by linarith)
  · exact .inr (.inl (hy.2.2 a h'))

theorem convex_measure_prop_lem_10 {L' : Type} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (hy : ConvexMeasureNs1194 y δ R) :
    ConvexMeasureNs1194 (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) δ R :=
  ⟨fun a => by rw [FilteredRingGrading.convex_measure_eq_lem_466, FilteredRingGrading.convex_measure_eq_lem_466, ← hy.1 a], by rw [FilteredRingGrading.convex_measure_eq_lem_466, hy.2.1, ht],
    fun a ha => by rw [FilteredRingGrading.convex_measure_eq_lem_466, hy.2.2 a ha]; exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [core_arithmetic_eq_lem_15176, CoreArithmeticExtendNs4.val_bot])⟩
end ConvexMeasureNs1194

namespace FilteredRingGrading
variable {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R : ℝ}

theorem convex_measure_prop_lem_984 (hδ : 0 < δ) (hR : y.ConvexMeasureNs78 R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    ConvexMeasureNs1194 ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) δ (R + 2 * δ) := by
  have e : ∀ a, ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by
    rw [convex_measure_eq_zero_lem_412, convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
  refine ⟨fun a => by rw [e, e, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast],
    (e _).trans (hR.low _ ?_), fun a ha => (e a).trans (hR.high _ ?_)⟩
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-(R + 2 * δ) / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    linarith [hθ.2]
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    linarith [hθ.1]

theorem integral_exists_lem_4 (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.convex_measure_prop_lem δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hy
  have gi := integrable_eq_lem_136 hy χ h₀ h₁
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun θ => δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (y.step (θ + δ * i)) :=
    ⟨_, rfl⟩
  have F : ∀ θ ∈ Icc 0 δ, ∫ a, χ ((y.convex_measure_prop_lem δ θ hδ).step a) = G θ := fun θ hθ => by
    have c := fun a : ℝ => mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    have c' := fun a : ℝ => mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    simp only [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at c c'
    calc ∫ a, χ ((y.convex_measure_prop_lem δ θ hδ).step a) = ∫ a, (fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) (a - θ) := by
          simp only [convex_measure_eq_lem_5548]
      _ = ∫ t, χ (y.step (θ + δ * ⌈t / δ⌉)) := integral_sub_right_eq_self (fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) θ
      _ = G θ := by
          rw [sum_integral_mem_lem_2 (f := fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) hδ (r := K)
            (fun a => by simp only [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast])
            (fun a ha => by rw [hR.low _ (by linarith [c a, hθ.2]), h₁])
            (fun a ha => by rw [hR.high _ (by linarith [c' a, hθ.1]), h₀]), hG]
          simp only [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
  have matrix_linear_exists_of_deriv_nat_deg_lem : ∀ N : ℕ, ∑ i ∈ Finset.Ioc (-(K : ℤ)) (-K + N), ∫ x in (δ * i)..(δ + δ * i), χ (y.step x) =
      ∫ x in (δ * (-(K : ℤ) + 1 : ℤ))..(δ * (-(K : ℤ) + N + 1 : ℤ)), χ (y.step x) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have e : Finset.Ioc (-(K : ℤ)) (-K + (N + 1 : ℕ)) = insert (-(K : ℤ) + N + 1) (Finset.Ioc (-(K : ℤ)) (-K + N)) := by
        ext i
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm, ih,
        intervalIntegral.integral_add_adjacent_intervals gi.intervalIntegrable gi.intervalIntegrable]
      congr 1
      push_cast
      ring
  have ArtinGaloisNs1534 : Integrable G := by
    rw [hG]; exact (integrable_finsetSum _ fun i _ => gi.comp_add_right _).const_mul δ
  have avg : ∫ θ in (0)..δ, G θ = δ * ∫ a, χ (y.step a) := by
    have supp : ∫ x in (δ * (-(K : ℤ) + 1 : ℤ))..(δ * (K + 1 : ℤ)), χ (y.step x) = ∫ a, χ (y.step a) := by
      refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hn
      rcases not_and_or.1 hn with h' | h'
      · have := not_lt.1 h'
        push_cast at this
        exact hx (by rw [hR.low x (by linarith), h₁])
      · have := not_le.1 h'
        push_cast at this
        exact hx (by rw [hR.high x (by linarith), h₀])
    have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
    have := matrix_linear_exists_of_deriv_nat_deg_lem (2 * K)
    rw [e₁] at this
    simp only [hG]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => (gi.comp_add_right _).intervalIntegrable, ← supp, ← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_comp_add_right (fun x => χ (y.step x)), zero_add]
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  have pos : 0 < ∫ θ in (0)..δ, (G θ - ∫ a, χ (y.step a)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (ArtinGaloisNs1534.intervalIntegrable.sub intervalIntegrable_const)
      (fun θ hθ => sub_pos.2 ((F θ ⟨hθ.1.le, hθ.2.le⟩) ▸ H θ ⟨hθ.1.le, hθ.2⟩)) hδ
  rw [intervalIntegral.integral_sub ArtinGaloisNs1534.intervalIntegrable intervalIntegrable_const, avg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at pos
  linarith
end FilteredRingGrading

namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem log_sum_le_of_prime_lem_36 (hδ : 0 < δ) (hR : δ ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R)
    (hz : ConvexMeasureNs1194 z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.suppSumDef ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.IsInjProdExistsPred hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz χ h₀ w c hw e he hχ
  have hy' := hy.abs_lt_lem_430 hδ
  have hz' := hz.abs_lt_lem_430 hδ
  rw [hy'.sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl, hz'.sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').sum_integral_mem_lem_10 hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end ConvexMeasureNs62
end PlacedTensorLiouville
