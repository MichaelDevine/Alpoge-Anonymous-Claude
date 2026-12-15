module

public import Proofs.ConvexMeasure.CoreArithmeticNs202SumStruct18
public import Proofs.CombinatoricsGraph.CoreArithmeticNs202CombinatoricsGraphIff

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def absDef_406 {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def coreArithmeticDef_276 (CoreArithmeticNs2718 : ℕ → Type) (g : ∀ n, CoreArithmeticNs2718 n → ℕ → ℝ) (ρ : ∀ n, F → Option (CoreArithmeticNs2718 n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, absDef_406 (g n) (ρ n y) j

open scoped Classical in
noncomputable def absDef_236 (η : ℝ) (CoreArithmeticNs2718 : ℕ → Type) (g : ∀ n, CoreArithmeticNs2718 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (CoreArithmeticNs2718 n)) (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if convexMeasureDef_462 i = τ then coreArithmeticDef_2130 η (absDef_406 (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem sum_eq_lem_2564 {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, coreArithmeticDef_2130 η (ψ y) s u = coreArithmeticDef_2130 η (fun j => c * ∑ y, ψ y j) s u := by
  unfold coreArithmeticDef_2130
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_21842 (η : ℝ) (CoreArithmeticNs2718 : ℕ → Type) (g : ∀ n, CoreArithmeticNs2718 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (CoreArithmeticNs2718 n)) (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) (i : ι) :
    cardSumDef (absDef_236 η CoreArithmeticNs2718 g ρ convexMeasureDef_462 num start i) =
      mvpolyPolySuppDef_44 η (coreArithmeticDef_276 (G := G) CoreArithmeticNs2718 g ρ) convexMeasureDef_462 num start i := by
  classical
  funext τ u
  simp only [cardSumDef, absDef_236, mvpolyPolySuppDef_44, coreArithmeticDef_276, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact sum_eq_lem_2564 η _ _ _ _
  · simp

theorem sum_eq_lem_1340 (η : ℝ) (CoreArithmeticNs2718 : ℕ → Type) (g : ∀ n, CoreArithmeticNs2718 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (CoreArithmeticNs2718 n)) (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) :
    ∑ i, cardSumDef (absDef_236 η CoreArithmeticNs2718 g ρ convexMeasureDef_462 num start i) =
      supp_subset_lem_56 η (coreArithmeticDef_276 (G := G) CoreArithmeticNs2718 g ρ) convexMeasureDef_462 num start := by
  rw [sum_eq_lem_2558]
  exact Finset.sum_congr rfl fun i _ => core_arithmetic_eq_lem_21842 η CoreArithmeticNs2718 g ρ convexMeasureDef_462 num start i

theorem core_arithmetic_eq_of_log_inj_lem (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (CoreArithmeticNs2718 : ℕ → Type) (g : ∀ n, CoreArithmeticNs2718 n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (CoreArithmeticNs2718 n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    IsInjCardSumEqPred (fun matrixLinearDef_184 => ArtinDedekindLSeries.IsLogPrimeSumLtPred2 sh K0 T
        (sumDef_280 e (absDef_236 η CoreArithmeticNs2718 g ρ convexMeasureDef_462 num start) matrixLinearDef_184)) =
      ArtinDedekindLSeries.IsLogPrimeSumLtPred2 sh K0 T (supp_subset_lem_56 η (coreArithmeticDef_276 (G := G) CoreArithmeticNs2718 g ρ) convexMeasureDef_462 num start) := by
  classical
  have h_step_hyp_37246 : ∀ n (o : Option (CoreArithmeticNs2718 n)) (j : ℕ), β < ((j : ℝ) + 1) * η → absDef_406 (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have h_step_hyp_4716 : ∀ n (o : Option (CoreArithmeticNs2718 n)) (j : ℕ), |absDef_406 (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [absDef_406]
    | some t => exact hgb n t j
  have hX : ∀ i y, ArtinGaloisNs2378 (absDef_236 η CoreArithmeticNs2718 g ρ convexMeasureDef_462 num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold absDef_236
      split_ifs
      · exact measurable_abs_sum_le_lem _ _ _
      · exact measurable_const
    · unfold absDef_236
      split_ifs
      · exact abs_sum_le_lem_120 (Nat.cast_nonneg _) (h_step_hyp_4716 _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, absDef_236 η CoreArithmeticNs2718 g ρ convexMeasureDef_462 num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v core_arithmetic_eq_lem_15176 => ?_⟩
    unfold absDef_236 at core_arithmetic_eq_lem_15176
    split_ifs at core_arithmetic_eq_lem_15176
    · exact convex_measure_le_lem_3610 hη (h_step_hyp_37246 _ _) core_arithmetic_eq_lem_15176
    · exact absurd rfl core_arithmetic_eq_lem_15176
  rw [← sum_eq_lem_1340]
  exact sum_eq_of_log_inj_lem sh K0 T e he _ hX hβ hA

end ArtinDedekindLSeries.CoreArithmeticNs202
