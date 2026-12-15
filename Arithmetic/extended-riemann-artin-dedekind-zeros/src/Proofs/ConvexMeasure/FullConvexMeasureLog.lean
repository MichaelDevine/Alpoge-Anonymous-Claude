module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2202CombinatoricsGraphLe
public import Proofs.ConvexMeasure.ConvexMeasureNs692ZmodNePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs498ZmodZmodLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEqPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem convex_measure_prop_of_log_prime_lem_6 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ)
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : PolynomialRingsNs52.WittSubspaceNs42 y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P))
    (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (ε + ConvexMeasureNs1482.tendstoDef sc 1) fun P =>
      ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (yp P E)) ≤ ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 1 := by
  classical
  obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := sum_eq_zero_of_submodule_card_lem ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : towerBound => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : towerBound → ∀ α, ZMod (q α) := fun o => (Z o).1 with combinatoricsGraphDef_90
  set X : towerBound → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_mem_hyp_2866
  have h_log_hyp_334 : MatrixLinearNs1134 fun o => (A o, X o) := IsConvexMeasureExistsPred82
  have hX : MatrixLinearNs1134 X := convex_measure_eq_lem_7358 h_log_hyp_334
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs692.zmod_ne_of_prime_lem_8 h_submodule_mem_hyp_62 hy)
    (ConvexMeasureNs2202.convex_measure_le_lem_1858 hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl ?_
  rintro P h_step_hyp_36616 ⟨hg, hr⟩ E hE
  obtain ⟨-, IsPolynomialRingsLePred180, IsArtinGaloisExistsPred496, h_step_hyp_336, -, h_step_hyp_42726, -⟩ := ConvexMeasureNs498.zmod_ne_lem_54 ((P : ℕ) ^ sc.n) h_log_hyp_334
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have matrix_linear_iff_lem_194 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    nlinarith [hq α]
  have h_step_hyp_24154 : MatrixLinearNs1134 IsArtinGaloisExistsPred496 := convex_measure_eq_lem_7358 h_step_hyp_336
  have hd := hg X hX IsArtinGaloisExistsPred496 h_step_hyp_24154 fun α => (h_step_hyp_42726 α).trans (matrix_linear_iff_lem_194 α)
  rw [ConvexMeasureNs506.convex_measure_eq_lem_6944 (h_submodule_mem_hyp_62 P) hE h_step_hyp_24154]
  have h0 : (w.core P).convexMeasureDef_4 0 = 0 := by
    simpa [core_arithmetic_prop_lem_1546] using AnalyticZeroFree.convex_measure_eq_lem_4208 (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : norm_integral_eq_of_measurable_lem (absDef_564 (yp P IsArtinGaloisExistsPred496)) = norm_integral_eq_of_measurable_lem (absDef_564 ((w.core P).convexMeasureDef_4 (yp P IsArtinGaloisExistsPred496))) := by
    rw [← AnalyticZeroFree.convex_measure_eq_lem_2288]
    unfold norm_integral_eq_of_measurable_lem
    rw [← h0, (w.core P).convex_measure_eq_lem_1636.dist_eq]
  rw [hn]
  have hl := ConvexMeasureNs1908.convex_measure_le_lem_900 ((w.core P).convexMeasureDef_4 (yp P IsArtinGaloisExistsPred496)) (w.A.primeDef_126 P (y.Y X))
  rw [dist_comm] at hd
  linarith

end ArtinDedekindLSeries.Full
