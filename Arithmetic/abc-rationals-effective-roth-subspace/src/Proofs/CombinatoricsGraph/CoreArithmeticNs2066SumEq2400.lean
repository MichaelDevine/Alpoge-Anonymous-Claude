import Proofs.CombinatoricsGraph.CoreArithmeticNs2066SumMem376
import Proofs.CombinatoricsGraph.ExplicitBoundsPrimeLePred32
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

variable {A : MatrixLinearNs110} {σ : Type} [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem sum_eq_lem_2400 (d : ConvexMeasureNs62 A) (F : MatrixLinearNs2816 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.convexMeasureDef_222.z v) = k * d.D y := by
  have h v : d.D (F.convexMeasureDef_222.z v) = d.D y := by
    have e := d.convex_measure_eq_lem_2552 (F.translation v)⁻¹ (F.convexMeasureDef_222.fin v)
    rw [F.prop_fld_1264] at e ⊢
    rw [show A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem combinatorics_graph_eq_lem_3904 (F : MatrixLinearNs2816 Z α γ y ρ k N H π') :
    (F.convexMeasureDef_222.PolynomialRingsNs1248 : ℝ) = k * ρ := by
  change ((∑ v, F.convexMeasureDef_222.R v : ℕ) : ℝ) = _
  simp [F.witt_subspace_eq_lem_1032]

private theorem exp_abs_le_of_log_lem {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def IsLogLePred82 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ}
        (S : CoreArithmeticNs1672 d n) (s : ℤ × ℤ) (T : ℝ),
    F.MatrixLinearNs106 s → 2 * H < S.val_fld_3292 → ht s + Real.log (H + 1) ≤ T →
    S.CoreArithmeticNs3990 (4 * (k * ρ) * F.matrixLinearDef_434 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.primeDef_126 P (F.IsAbsExistsPred8 s))
          (primeDef_4 (K := AlgebraicClosure (ZMod P)) P (fun v => zmodZmodDef_250 (N v : ZMod P))
        (fun v => A.primeDef_126 P (F.convexMeasureDef_222.z v)) (zmodZmodDef_250 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem combinatorics_graph_eq_lem_1558 : IsLogLePred82 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, coreArithmeticDef_2740⟩ hH hT
  obtain ⟨IsSumPrimeExistsPred2, prime_sum_le_lem_24, h_step_hyp_14694, abelian_heights_eq_lem_3072⟩ := S.finrank_lt_lem_104.goodReduction F.convexMeasureDef_222
  have h_eq_hyp_1778 := combinatorics_graph_eq_lem_3904 F
  have hbound := exp_abs_le_of_log_lem hs₂ hT
  have h_abs_hyp_78 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have h_mem_hyp_1006 v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := combinatorics_graph_lt_lem_480 S IsSumPrimeExistsPred2 (2 * (k * ρ) * F.matrixLinearDef_434 S) S.η prime_sum_le_lem_24
    S.val_fld_6058 fun t => (h_step_hyp_14694 t).trans_eq <| by
      rw [h_eq_hyp_1778, sum_eq_lem_2400, F.convex_measure_eq_lem_4866, MatrixLinearNs2816.matrixLinearDef_434]
  obtain ⟨B₂, hB₂, h₂⟩ := prime_card_le_lem_4 S s.2 T hs₂ (by exact_mod_cast h_abs_hyp_78)
  obtain ⟨B₃, h_not_hyp_12, h₃⟩ := card_sum_le_lem_12 S Finset.univ (2 * T) _ fun v _ =>
    prime_card_le_lem_4 S (s.1 - N v * s.2) T (sub_ne_zero.2 (coreArithmeticDef_2740 v)) (by exact_mod_cast h_mem_hyp_1006 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at h_not_hyp_12
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.matrixLinearDef_434 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have h_step_hyp_41356 := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have h_zmod_ne_zero_hyp_10 v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have h_le_hyp_4142 := (S.log_le_fld_32 P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have sum_ne_zero_of_abs_lem := CoreArithmeticNs1622.core_arithmetic_prop_of_prime_inj_lem F.convexMeasureDef_222 F.prop_fld_570 P (b := 4 * (k * ρ) * S.η)
    (fun E' h_step_hyp_26672 hoff => ((abelian_heights_eq_lem_3072 P E' h_step_hyp_26672).2 s hoff).trans <| by rw [h_eq_hyp_1778]; gcongr) hinj hunit
    h_zmod_ne_zero_hyp_10
  exact ⟨hdvd, hinj, h_zmod_ne_zero_hyp_10, Real.le_sqrt_of_sq_le sum_ne_zero_of_abs_lem⟩

end ExplicitBounds.CoreArithmeticNs2066
