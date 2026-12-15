module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardLe1168
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart24
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

def IsLogPrimeZmodLePred {q : ℕ} (P Ω v : ℕ) (X : towerBound → ZMod q) : towerBound → ZMod P × ZMod v :=
  mvpoly_poly_eq_lem_28 (matrixLinearDef_666 P (core_arithmetic_iff_lem_206 X)) (zmodZmodDef_194 Ω v X)

variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem card_le_of_log_prime_lem_2 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {val_fld_2002 z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ val_fld_2002)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).nu_2 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s)) Chain2.o ^ 2 ≤
      val_fld_2002 ^ 2 * Fintype.card σ * z := by
  have hI : CombinatoricsGraphNs454 fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α) := combinatorics_graph_eq_of_zmod_lem_82 (P : ℕ) hX
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 (X α) := (convex_measure_iff_lem_316.1 hX).1
  rw [(w.A.pl P).abs_eq_zero_lem_38, combinatorics_graph_eq_lem_3636 (combinatorics_graph_eq_zero_lem_106 (A := w.A) hI.1 s), ← convex_measure_eq_zero_lem_266,
    convex_measure_eq_lem_2882 w.A.toConvexMeasureNs210 ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) ≤ H (X α) :=
      log_card_sum_le_lem_82 (h_det_hyp_82 α).1 (fun ω ω' h => by simp [IsLogPrimeZmodLePred, mvpoly_poly_eq_lem_28, matrixLinearDef_666, core_arithmetic_iff_lem_206, zmodZmodDef_194, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := log_card_sum_le_lem_20 (h_det_hyp_82 α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, val_fld_2002 ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have h_ne_zero_hyp_280 := log_le_lem_1278 (IsLogPrimeZmodLePred P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ val_fld_2002 ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (IsLogPrimeZmodLePred P (Ω α) (v α) (X α))
            ≤ val_fld_2002 ^ 2 * H (IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss h_ne_zero_hyp_280
          _ ≤ val_fld_2002 ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = val_fld_2002 ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem log_sum_le_of_prime_zmod_lem (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).nu_2 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s)) := by
  have hI : CombinatoricsGraphNs454 fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α) := combinatorics_graph_eq_of_zmod_lem_82 (P : ℕ) hX
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 (X α) := (convex_measure_iff_lem_316.1 hX).1
  have h_step_hyp_58730 : CombinatoricsGraphNs454 fun α => zmodZmodDef_194 (Ω α) (v α) (X α) :=
    core_arithmetic_eq_lem_23552 hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω) =
      core_arithmetic_prop_lem_1546 Finset.univ fun β => (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω β) (v β) (X β)) :=
    (zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_58730 h_step_hyp_58730.1).symm
  have h_step_hyp_5806 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [← zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_58730 h_step_hyp_58730.1]
    exact combinatorics_graph_eq_zero_lem_106 h_step_hyp_58730.1 1
  have h_eq_hyp_322 : ∀ α, Real.log (v α) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsLogPrimeZmodLePred P (Ω α) (v α) (X α))) := by
    intro α
    rw [h_step_hyp_47076, convex_measure_eq_lem_500]
    refine le_trans ?_ (abs_sum_le_lem_160 _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, convex_measure_eq_lem_470 (Z' := zmodZmodDef_194 (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        log_card_eq_lem_12 (combinatorics_graph_prop_of_zmod_lem_44 (hq α) (h_det_hyp_82 α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, convex_measure_eq_lem_500]
      exact combinatorics_graph_eq_zero_lem_356 w.A.toConvexMeasureNs210 hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).convex_measure_eq_lem_1024 r 0 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)
    ((w.A.pl P).nu_2 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s))
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have core_arithmetic_prop_lem_3428 := ((w.A.pl P).convex_measure_eq_zero_lem_526 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)
    (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s)).1
  rw [combinatorics_graph_eq_lem_3636 h_step_hyp_5806, combinatorics_graph_eq_lem_3636 (combinatorics_graph_eq_zero_lem_106 (A := w.A) hI.1 s)] at core_arithmetic_prop_lem_3428
  refine le_trans ?_ core_arithmetic_prop_lem_3428
  unfold coreArithmeticDef_1216
  refine le_trans ?_ (abs_sum_le_lem_160 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [convex_measure_eq_lem_5064]
  exact mul_le_mul_of_nonneg_left (h_eq_hyp_322 α) (s α).2

theorem combinatorics_graph_le_of_prime_zmod_lem {X : ∀ α, towerBound → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (val_fld_2002 : ℝ≥0)
    (hst : s = val_fld_2002 • t) (y : w.A.M.F) {K : ℝ}
    (hK : tensorLiouvilleDef_126 (w.A.primeDef_126 P y).matrix_linear_eq_lem_3254 (w.A.primeDef_126 P (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) t)).matrix_linear_eq_lem_3254
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).nu_2 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s)) ≤
      val_fld_2002 * K + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have hs : coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s =
      val_fld_2002 • coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) t := by
    rw [hst, convex_measure_eq_lem_4372]
  rw [hs]
  calc _ ≤ val_fld_2002 * tensorLiouvilleDef_126 (w.A.primeDef_126 P y).matrix_linear_eq_lem_3254
          (w.A.primeDef_126 P (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) t)).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
        core_arithmetic_le_lem_2422 (core_arithmetic_eq_lem_22242 w.A) P y _ val_fld_2002
    _ ≤ val_fld_2002 * K + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by gcongr

theorem combinatorics_graph_prop_of_log_prime_lem_4 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (val_fld_2002 : ℝ≥0) (hst : s = val_fld_2002 • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_le_hyp_10768 : τ ≤ 1 / 4) (hnorm : ∀ α, norm_integral_eq_of_measurable_lem (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : towerBound → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvpolyPolyDef_12 (X α) (κ ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : towerBound → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
    (h_step_hyp_22042 : ∀ α, tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).nu_2 (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        val_fld_2002 * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * coreArithmeticDef_620 (2 * τ) T))) +
        2 * norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)).matrix_linear_eq_lem_3254 := by
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 (X α) := (convex_measure_iff_lem_316.1 hX).1
  have hI : CombinatoricsGraphNs454 fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α) := combinatorics_graph_eq_of_zmod_lem_82 (P : ℕ) hX
  have h_step_hyp_58730 : CombinatoricsGraphNs454 fun α => zmodZmodDef_194 (Ω α) (v α) (X α) :=
    core_arithmetic_eq_lem_23552 hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := combinatorics_graph_prop_of_log_prime_lem_14 w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ h_le_hyp_10768 hnorm hshift hpos h_step_hyp_22042
  have hy0 : (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, AnalyticZeroFree.artin_galois_eq_zero_lem_582, FilteredRingGrading.integral_le_lem_12, ← zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_58730 h_step_hyp_58730.1,
      combinatorics_graph_eq_zero_lem_106 h_step_hyp_58730.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (h_det_hyp_82 α)]
    simp
  have hK := combinatorics_graph_le_of_prime_zmod_lem w (X := X) P s t val_fld_2002 hst
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * coreArithmeticDef_620 (2 * τ) T))) (by
      rw [← PlacedTensorLiouville.MatrixLinearNs370.Lift.core_arithmetic_eq_zero_lem_838, ← PlacedTensorLiouville.MatrixLinearNs370.Lift.core_arithmetic_eq_zero_lem_838, combinatorics_graph_eq_lem_3636 hy0, combinatorics_graph_eq_lem_3636 (combinatorics_graph_eq_zero_lem_106 (A := w.A) hI.1 t),
        core_arithmetic_eq_of_prime_lem_82 w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = val_fld_2002 * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end AnalyticZeroFree
