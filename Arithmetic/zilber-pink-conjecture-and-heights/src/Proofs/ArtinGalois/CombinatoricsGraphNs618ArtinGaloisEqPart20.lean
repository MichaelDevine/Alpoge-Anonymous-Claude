module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart7
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumMem656

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2854
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_1936 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogSumLePred artinGaloisDef_1328 := by
  classical
  obtain ⟨cF, hcF, hG⟩ := ArtinGaloisNs1896.log_sum_le_lem_166 (h := h)
  obtain ⟨matrixDef_284, hcR, hR⟩ := ArtinGaloisNs1896.log_sum_le_lem_194 (h := h)
  refine ⟨5 * matrixDef_284 + 8 * cF + 1, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have h_le_hyp_14300 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.convex_measure_eq_lem_120 (0, 1) with hF
  have IsArtinGaloisExistsPred252 : h.ConvexMeasureReductionNs2 F := ArtinGaloisNs1896.sum_eq_lem_236 E h₀
  have h_step_hyp_48996 : ConvexMeasureNs2026.ConvexMeasureNs836 F (m * sg) := ArtinGaloisNs1896.sum_prop_lem_40 E h₀ hm
  set g : ℤ → ℝ := fun j => h.sumDef_304 (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => h.sumDef_304 (ArtinGaloisNs1896.polyDef_126 E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => h.sumDef_304 (ArtinGaloisNs1896.polyDef_126 E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), h.sumDef_304 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with IsConvexMeasureExistsPred82
  set w : ℤ → ℝ := fun j => ConvexMeasureNs826.matrixLinearDef_900 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set h_log_eq_hyp_12 := Real.log (24 * (sg : ℝ)) with h_le_hyp_14632
  have h_eq_hyp_4292 : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := ArtinGaloisNs1896.log_sum_le_lem_14 hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - matrixDef_284 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - matrixDef_284 * sg * h_log_eq_hyp_12 ≤
      a (n + 1) := fun n => hR hk E h₀ hW n
  have hD : h.height_2 F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j :=
    ArtinGaloisNs1896.sum_mem_lem_972 IsArtinGaloisExistsPred252 h_step_hyp_48996
  have h_sum_hyp_6 : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, sum_eq_lem_288, sum_mem_lem_656, core_arithmetic_eq_lem_12214]
    symm
    apply sum_mem_lem_786
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact ArtinGaloisNs1896.artin_galois_eq_zero_lem_800 h_step_hyp_48996 x (by push_cast at hx ⊢; omega)
  have h_sum_mem_hyp_38 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.height_2 (E.z v) := by
    simp only [IsConvexMeasureExistsPred82]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [ArtinGaloisNs1896.sum_mem_lem_972 (E.fin v) (hm v), neg_neg]
    set integralDef_28 : ℤ → ℝ := fun x => h.sumDef_304 ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.sumDef_304 ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), integralDef_28 (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => integralDef_28 (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, sum_eq_lem_288, sum_mem_lem_656, core_arithmetic_eq_lem_12214]
    symm
    apply sum_mem_lem_786
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact ArtinGaloisNs1896.artin_galois_eq_zero_lem_800 (hm v) x (by push_cast at hx ⊢; omega)
  have h_finrank_sum_mem_hyp : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [ArtinGaloisNs1896.core_arithmetic_eq_lem_18552 E hm, h.artin_galois_eq_zero_lem_414]
  have polynomial_rings_eq_lem_496 : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.artin_galois_le_lem_2254 _ (ArtinGaloisNs1896.sum_eq_lem_1818 E s _ _)
  have h_sum_mem_hyp_126 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← h_sum_hyp_6]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := h_eq_hyp_4292 (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have h_sum_mem_hyp_14 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      matrixDef_284 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (matrixDef_284 * sg * h_log_eq_hyp_12) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        matrixDef_284 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - matrixDef_284 * sg * h_log_eq_hyp_12 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have h_sum_mem_hyp_104 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := sum_le_lem_722 w (fun j => ConvexMeasureNs826.matrix_le_lem_220 _) (fun j => ArtinGaloisNs1896.artin_galois_le_lem_3508 _) (-(m : ℤ) - 3)
      (2 * m + 3)
    calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
          apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
      _ ≤ 5 := h5
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have h_le_hyp_14632 : 0 ≤ h_log_eq_hyp_12 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast h_le_hyp_14300
    linarith
  have hc1 : c1 ≤ 4 * sg * h_log_eq_hyp_12 := log_le_lem_742 h_le_hyp_14300
  have h_le_hyp_2504 : 0 ≤ (sg : ℝ) * h_log_eq_hyp_12 := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_14632
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have h_step_hyp_25706 : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * h_log_eq_hyp_12)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hcF) (Nat.cast_nonneg _)
  have h_step_hyp_53464 : matrixDef_284 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ matrixDef_284 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left h_sum_mem_hyp_104 (by positivity)
  have matrix_linear_eq_zero_lem_508 : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * h_log_eq_hyp_12) := mul_nonneg (by positivity) h_le_hyp_2504
  have h_le_hyp_2628 : 5 * matrixDef_284 * ((sg : ℝ) ^ 2 * L2) ≤ artinGaloisDef_1328 * ((sg : ℝ) ^ 2 * L2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have polynomial_rings_eq_lem_148 : (2 * matrixDef_284 + 8 * cF) * ((m + 2) * ((sg : ℝ) * h_log_eq_hyp_12)) ≤ artinGaloisDef_1328 * ((m + 2) * ((sg : ℝ) * h_log_eq_hyp_12)) :=
    mul_le_mul_of_nonneg_right (by linarith) matrix_linear_eq_zero_lem_508
  rw [hD]
  push_cast at h_step_hyp_25706 h_sum_mem_hyp_126 h_sum_mem_hyp_14 ⊢
  nlinarith [h_sum_mem_hyp_126, h_sum_mem_hyp_14, h_finrank_sum_mem_hyp, ha0, polynomial_rings_eq_lem_496, h_sum_mem_hyp_38, h_step_hyp_25706, h_step_hyp_53464, h_le_hyp_2504, h_le_hyp_2628, polynomial_rings_eq_lem_148]

end ArtinGaloisNs2854
end AnalyticZeroFree.Field
