module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart28
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart18
public import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Lift
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 CoreArithmeticNs176
section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]
  [SMulCommClass convexMeasureDef_312 ℝ≥0 X]
end Cone
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}
private theorem convex_measure_le_lem_2456 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_4070 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1404 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 30 * c + 19 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (S : Subgroup convexMeasureDef_312) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (IsAbsMemPred4 S v) ≤ 2 * s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 w) (IsAbsMemPred4 S (A.primeDef_126 p.1 v)) ≤ 2 * s.convexMeasureDef_126 c) := by
  obtain ⟨C', h_step_hyp_24334, hC'⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1316 hA h₀ (5 * c + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B core_arithmetic_eq_lem_15176 hR hB
  clear h_le_hyp_4588 h_step_hyp_24334
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have abs_sum_le_lem_246 : norm_integral_eq_of_measurable_lem v ≤ R := (core_arithmetic_eq_lem_15176.range.abs_le_lem_2132 A.mass).1
  have small := convex_measure_le_lem_2456 hl ((convex_measure_eq_zero_lem_728 v).trans abs_sum_le_lem_246) hR low
  have h_le_hyp_8912 : s.convexMeasureDef_126 c ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le c)
  have h_step_hyp_59644 : s.convexMeasureDef_126 (5 * c + 2) ≤ s.convexMeasureDef_126 c := anti (by omega)
  obtain ⟨θ, hθ, h_mem_hyp_4152⟩ := ConvexMeasureNs2124.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v) ^ 2)
    (fun θ p => dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ (A.primeDef_126 p.1 v)) N) (IsAbsMemPred4 S (A.primeDef_126 p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (convex_measure_le_lem_3490 S abs_sum_le_lem_246 hN) (pos c)
    (ConvexMeasureNs2124.core_arithmetic_eq_lem_180 le_rfl fun p => convex_measure_le_lem_3490 S ((convex_measure_eq_lem_1674 p.1 v).2.trans_le abs_sum_le_lem_246) hN)
  have rat : ∀ i < N, IsRat d (IsConvexMeasureLePred50 θ v i) R B := fun i hi => by
    rw [IsConvexMeasureLePred50, dite_eq_left hi]
    exact core_arithmetic_eq_lem_15176.g hA _
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem, h_step_hyp_38958⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (h_step_hyp_38958.core_arithmetic_eq_lem_264 h_mem_hyp_4152).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v) ≤ s.convexMeasureDef_126 c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) h_le_hyp_8912).trans small))
    linarith [dist_triangle w (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v)]
  · simp only [convex_measure_eq_lem_2388] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.primeDef_126 p.1 w) (convexMeasureDef_132 (IsConvexMeasureLePred50 θ (A.primeDef_126 p.1 v)) N) (IsAbsMemPred4 S (A.primeDef_126 p.1 v))]
end PlacedTensorLiouville.MatrixLinearNs370.Lift
