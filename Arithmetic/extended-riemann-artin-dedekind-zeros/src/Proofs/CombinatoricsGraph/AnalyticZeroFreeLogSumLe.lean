module

public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixInjSum
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumProd20
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart20
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart7
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart69
public import Proofs.MatrixLinear.AnalyticZeroFreeElementsMatrixEq1254
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic298

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem log_sum_le_lem_96 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1))
    {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit} (hW : CoreArithmeticNs3414 E s W) {m : ℕ}
    (hm : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (m * s v)) :
    d.D (E.convex_measure_eq_lem_120 (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
      80 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) := by
  classical
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have h_le_hyp_14300 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.convex_measure_eq_lem_120 (0, 1) with hF
  have IsArtinGaloisExistsPred252 : A.ConvexMeasureReductionNs2 F := sum_eq_lem_236 E
  have h_step_hyp_48996 : ConvexMeasureNs2026.ConvexMeasureNs836 F (m * sg) := sum_prop_lem_40 E h₀ hm
  set g : ℤ → ℝ := fun j => d.deg (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => d.deg (polyDef_126 E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => d.deg (polyDef_126 E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with IsConvexMeasureExistsPred82
  set w : ℤ → ℝ := fun j => ConvexMeasureNs826.matrixLinearDef_900 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set h_log_eq_hyp_12 := Real.log (24 * (sg : ℝ)) with h_le_hyp_14632
  have h_eq_hyp_4292 : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := log_sum_le_lem_14 d E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - 12 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - 36 * sg * h_log_eq_hyp_12 ≤
      a (n + 1) := fun n => log_sum_le_lem_194 d hk E h₀ hW n
  have hD : d.D F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := sum_mem_lem_128 d IsArtinGaloisExistsPred252 h_step_hyp_48996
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
      exact core_arithmetic_eq_zero_lem_526 d h_step_hyp_48996 x (by push_cast at hx ⊢; omega)
  have h_sum_mem_hyp_38 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, d.D (E.z v) := by
    simp only [IsConvexMeasureExistsPred82]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [sum_mem_lem_128 d (E.fin v) (hm v), neg_neg]
    set integralDef_28 : ℤ → ℝ := fun x => d.deg ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        d.deg ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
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
      exact core_arithmetic_eq_zero_lem_526 d (hm v) x (by push_cast at hx ⊢; omega)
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
    rw [core_arithmetic_eq_lem_18552 E hm, d.matrix_log_prime_eq_zero_lem]
  have polynomial_rings_eq_lem_496 : b ((m + 3 : ℕ) : ℤ) ≤ 0 := d.nonpos _ (sum_eq_lem_1818 E s _ _)
  have h_sum_mem_hyp_126 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * c1 ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← h_sum_hyp_6]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := h_eq_hyp_4292 (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have h_sum_mem_hyp_14 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (36 * sg * h_log_eq_hyp_12) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        12 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - 36 * sg * h_log_eq_hyp_12 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have h_sum_mem_hyp_104 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h := sum_le_lem_722 w (fun j => ConvexMeasureNs826.matrix_le_lem_220 _) (fun j => ?_) (-(m : ℤ) - 3) (2 * m + 3)
    · calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
            apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
        _ ≤ 5 := h
    · calc w j ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) := ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top
        _ = 1 := by rw [ConvexMeasureNs328.card_eq_lem_38 A Unit]; simp
  have hL2 : 0 ≤ L2 := by
    rcases Nat.eq_zero_or_pos E.H with h | h
    · simp [hL2, h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ E.H := by exact_mod_cast h
      linarith
  have h_le_hyp_14632 : 0 ≤ h_log_eq_hyp_12 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast h_le_hyp_14300
    linarith
  have hc1 : c1 ≤ 4 * sg * h_log_eq_hyp_12 := log_le_lem_742 h_le_hyp_14300
  have h_le_hyp_2504 : 0 ≤ (sg : ℝ) * h_log_eq_hyp_12 := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_14632
  have h_step_hyp_25706 : ((2 * m + 4 : ℕ) : ℝ) * c1 ≤ ((2 * m + 4 : ℕ) : ℝ) * (4 * sg * h_log_eq_hyp_12) :=
    mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg _)
  have h_step_hyp_53464 : 12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ 12 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left h_sum_mem_hyp_104 (by positivity)
  rw [hD]
  push_cast at h_step_hyp_25706 h_sum_mem_hyp_126 h_sum_mem_hyp_14 ⊢
  nlinarith [h_sum_mem_hyp_126, h_sum_mem_hyp_14, h_finrank_sum_mem_hyp, ha0, polynomial_rings_eq_lem_496, h_sum_mem_hyp_38, h_step_hyp_25706, h_step_hyp_53464, h_le_hyp_2504]

end AnalyticZeroFree
