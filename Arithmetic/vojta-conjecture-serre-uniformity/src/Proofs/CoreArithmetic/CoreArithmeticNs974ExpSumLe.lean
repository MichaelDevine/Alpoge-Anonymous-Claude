module

public import Proofs.CoreArithmetic.CoreArithmeticNs974ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2668CoreArithmeticMem

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752 CoreArithmeticNs2668
open Flat (PolynomialRingsNs1990)

theorem exp_sum_le_lem_36 {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G) (h : G ≤ g)
    (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) : ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hsplit (x : ℝ) : Real.exp (x / G) = Real.exp (x / g) * Real.exp (x * (1 / G - 1 / g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) ≤ ∑ i, Real.exp (γ i / g) * Real.exp (Γ * (1 / G - 1 / g)) :=
        sum_le_sum fun i _ => by
          rw [hsplit]
          gcongr
          exact hle i
    _ ≤ Real.exp (Γ / G) := by
        rw [← sum_mul, hsplit Γ]
        gcongr

theorem exp_sum_le_of_inj_lem (F : Flat) (a : CoreArithmeticNs3752) {M ι : Type} [DecidableEq M] [Fintype ι] (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ PolynomialRingsNs1990 fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0) (he : Function.Injective e) :
    ∑ i, Real.exp ((a.IsCoreArithmeticEqPred1516 fun x => if c v₀ (x v₀) = e i then a.T x else 0).IsMatrixDetNeZeroPred8 F / G) ≤
      Real.exp (a.IsMatrixDetNeZeroPred8 F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa using (Real.exp_pos _).le
  set T : ι → (∀ v, a.X v) → ℚ := fun i x => if c v₀ (x v₀) = e i then a.T x else 0
  rw [← convex_measure_eq_lem_3028 F] at h
  have hg := hG.trans_le h
  have h1 := log_exp_sum_le_lem_4 F.toLogPlacedTensorCost T a.y S hT hg i₀ fun v x => a.wt v x.1
  have hp (z : ∀ v, a.X v × ι) (hz : coreArithmeticDef_1034 S i₀ T z ≠ 0) (v : a.V) :
      if v ∈ S then c v (z v).1 = e (z v).2 else (z v).2 = i₀ := by
    rw [core_arithmetic_mem_lem_980 h₀] at hz
    obtain ⟨⟨h2, h3⟩, h4⟩ := ite_ne_right_iff.1 hz
    obtain ⟨h5, core_arithmetic_eq_lem_23628⟩ := ite_ne_right_iff.1 h4
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [h2 v core_arithmetic_eq_lem_15176, ← h5]
      exact hc _ core_arithmetic_eq_lem_23628 v core_arithmetic_eq_lem_15176 v₀ h₀
    · exact h3 v core_arithmetic_eq_lem_15176
  have h2 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).core_arithmetic_le_lem_1722 (core_arithmetic_ne_zero_lem_142 ⟨v₀, h₀⟩ (hT i₀))
    (fun v x => if v ∈ S then c v x.1 = e x.2 else x.2 = i₀) (fun _ x => x.1) (T := a.T) (fun z hz => ?_) hp a.wt
  · have h3 := h1.trans h2
    rw [← le_div_iff₀' hg, Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)] at h3
    have h4 := mul_le_mul_of_nonneg_right (exp_sum_le_lem_36 hG h h3) (Real.exp_pos (a.polynomial_rings_lt_lem_158 / G)).le
    rw [sum_mul] at h4
    simp only [IsMatrixDetNeZeroPred8, add_div, Real.exp_add]
    exact h4
  · have hS (v) (core_arithmetic_eq_lem_15176 : v ∈ S) : c v (z v).1 = e (z v).2 := (ite_eq_left core_arithmetic_eq_lem_15176).mp (hz v)
    rw [core_arithmetic_mem_lem_980 h₀]
    by_cases h0 : a.T (fun v => (z v).1) = 0
    · simp only [T, h0, ite_self]
    · rw [ite_eq_left ⟨fun u hu => he ((hS u hu).symm.trans ((hc _ h0 u hu v₀ h₀).trans (hS v₀ h₀))),
        fun u hu => (ite_eq_right hu).mp (hz u)⟩]
      exact ite_eq_left (hS v₀ h₀)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
