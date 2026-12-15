module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1034Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2668PushCoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs2668CoreArithmetic436Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2668CoreArithmeticMemPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs2668
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section h_step_hyp_58824
variable (F : LogPlacedTensorCost P)

theorem convex_measure_eq_lem_7064 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (tensorKronecker S T) (fun v a => ws v a.1 + wt v a.2) =
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 S ws + (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt :=
  le_antisymm ((coreArithmeticDef_2422 F y).core_arithmetic_le_lem_1272 hS hT ws wt) (core_arithmetic_le_lem_1170 F y hS hT ws wt)

theorem core_arithmetic_le_of_poly_sum_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : CoreArithmeticNs682 A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 S ws ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt := CoreArithmeticNs2668.core_arithmetic_le_of_poly_sum_lem_2 F y A e h h0 hw

theorem log_exp_sum_le_lem_4 {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((coreArithmeticDef_2422 F y).IsAbsExistsPred88 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_1034 S m₀ T) wt := CoreArithmeticNs2668.log_exp_sum_le_lem_4 F y hT hg wt

theorem sum_eq_lem_214 {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (coreArithmeticDef_2422 F (y ∘ h)).IsAbsExistsPred88 T wt :=
  le_antisymm (sum_le_lem_1032 F h h0 y wt) (sum_le_lem_914 F h h0 y wt)

theorem log_card_le_lem_236 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (coreArithmeticDef_2422 F (Function.update y v q)).IsAbsExistsPred88 T wt ≤
      (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt + Real.log A.card * F.d (y v) q := by
  refine CoreArithmeticNs1488.core_arithmetic_le_lem_5426 _ h0 wt fun n τ hτ => ?_
  have h1 := (coreArithmeticDef_2422 F y).core_arithmetic_le_lem_1916 (fun _ a => a) wt T n τ hτ
  have h2 := F.move (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((core_arithmetic_ne_zero_lem_434 hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [core_arithmetic_eq_lem_6898] at h1 ⊢
  linarith

theorem log_card_le_lem_310 {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (coreArithmeticDef_2422 F y).IsAbsExistsPred88 (coreArithmeticDef_2098 S q c T) (fun v a => wt v a.1) ≤ (coreArithmeticDef_2422 F y).IsAbsExistsPred88 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  CoreArithmeticNs2668.log_card_le_lem_310 F h0 y wt hS hc q

end h_step_hyp_58824

section flat
variable (F : Flat)

theorem convex_measure_eq_of_convex_lem_4 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → EuclideanPlaneR2) × (∀ v, X v → ℝ) => (coreArithmeticDef_2422 F.toLogPlacedTensorCost p.1).IsAbsExistsPred88 T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => CoreArithmeticNs1488.core_arithmetic_le_lem_5426 _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((coreArithmeticDef_2422 F.toLogPlacedTensorCost p.1).core_arithmetic_le_lem_1916 (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((coreArithmeticDef_2422 F.toLogPlacedTensorCost q.1).core_arithmetic_le_lem_1916 (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.convex_measure_eq_of_convex_lem (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : IsSumEqPred24 (a • p + b • q).2 τ = a * IsSumEqPred24 p.2 τ + b * IsSumEqPred24 q.2 τ := by
    simp [IsSumEqPred24, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [core_arithmetic_eq_lem_6898, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem convex_measure_eq_lem_6514 {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlaneR2) (wt : ∀ v, X v → ℝ) (c : EuclideanPlaneR2) :
    (coreArithmeticDef_2422 F.toLogPlacedTensorCost fun v => y v + c).IsAbsExistsPred88 T wt = (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (core_arithmetic_eq_lem_4396 R fun v => y v + c) = F.val (core_arithmetic_eq_lem_4396 R y) :=
    F.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 R y) c
  simp only [CoreArithmeticNs1488.IsAbsExistsPred88, core_arithmetic_eq_lem_6898, h]

theorem convex_measure_eq_lem_6720 (hF : F.WittSubspaceNs908) {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlaneR2) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (coreArithmeticDef_2422 F.toLogPlacedTensorCost fun v => t • y v).IsAbsExistsPred88 T (fun v a => t * wt v a) = t * (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (core_arithmetic_eq_lem_4396 R fun v => t • y v) + IsSumEqPred24 (fun v a => t * wt v a) τ) / n =
        t * ((F.val (core_arithmetic_eq_lem_4396 R y) + IsSumEqPred24 wt τ) / n) := by
    have h1 : F.val (core_arithmetic_eq_lem_4396 R fun v => t • y v) = t * F.val (core_arithmetic_eq_lem_4396 R y) := hF (core_arithmetic_eq_lem_4396 R y) t ht
    have h2 : IsSumEqPred24 (fun v a => t * wt v a) τ = t * IsSumEqPred24 wt τ := by simp only [IsSumEqPred24, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [CoreArithmeticNs1488.IsAbsExistsPred88, core_arithmetic_eq_lem_6898, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end PlacedTensorLiouville.LiouvilleMeasureExtraction
