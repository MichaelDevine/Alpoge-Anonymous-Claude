module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart4
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticPrimePart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable (w : CombinatoricsGraphNs232)

theorem tendstoCardNcardDef (hI : IsArtinGaloisEqPred1330 w.A) {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.A.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32) (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → (IsAbelianHeightsLtPred32 X).integrable_integral_eq_of_tendsto_lem = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε') (hζ : ∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 X) ≤ ζ)
    (t : Nat.Primes → (towerBound → Γ × h_step_hyp_2262) → w.A.M.F) (ht : ∀ P, ConvexMeasureStruct116 (t P))
    (htp : ∀ P E, MatrixLinearNs1134 E → CoreArithmeticNs3832 w.A (t P E))
    (r : (P : Nat.Primes) → (towerBound → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, MatrixLinearNs1134 G → (r P G).integrable_integral_eq_of_tendsto_lem = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ P), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      γ P ≤ (w.A.pl P).b (IsAbelianHeightsLtPred32 X) ((w.A.pl P).nu_2 (t P (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r P G)))
    (h_lt_hyp_82 : ∀ P ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ P), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      norm_integral_eq_of_measurable_lem (t P (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ norm_integral_eq_of_measurable_lem (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) (ν : MatrixLinearNs110.ConvexMeasureNs w.A) (hν : ν.supp = Ps)
    (h_lt_hyp_1986 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))) :
    let S : ℝ := N * (R + 2)
    let matrix_linear_le_lem_536 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + matrix_linear_le_lem_536) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.logSumDef_14 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + matrix_linear_le_lem_536 := by
  intro S matrix_linear_le_lem_536
  obtain ⟨h_step_hyp_61630, h_finite_hyp_74⟩ := (convex_measure_iff_lem_316 (E := fun i => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_finite_hyp_74.disjoint_exists_lem_48
  have hU' : MatrixLinearNs1134 fun ω i => (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i) ω, convex_measure_eq_lem_1760 g (h_step_hyp_18274 i) ω) := hU.convex_measure_eq_lem_1760 g
  have h_mem_hyp_4140 : ∀ P ∈ Ps, (ConvexMeasureNs118.move ν g).n P =
      (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i)) (convex_measure_eq_lem_1760 g (h_step_hyp_18274 i)))) := by
    intro P hP
    show g • ν.n P = _
    rw [h_lt_hyp_1986 P hP, ← ((w.A.convex_measure_eq_lem_3856 P g _ 0 (ν.n P)).1), ← ConvexMeasureNs210.convex_measure_eq_lem_14, abs_eq_lem_178]
    congr 2
    funext i
    exact (ht P).eqv g _ (h_step_hyp_61630 i)
  obtain ⟨y', h_step_hyp_57738, h_step_hyp_39178, h_step_hyp_46788⟩ := core_arithmetic_prop_of_prime_lem_50 w hI Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hR hδ hδ1 hy₀ hζ t ht htp r hr hr0 γ ϱ
    hγ h_lt_hyp_82 hN (fun i => convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i)) (fun i => convex_measure_eq_lem_1760 g (h_step_hyp_18274 i)) hU' I hIn hId (ConvexMeasureNs118.move ν g) hν h_mem_hyp_4140
  refine ⟨g⁻¹ • y', IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_57738 g⁻¹, ?_, ?_⟩
  · have hB : g • core_arithmetic_prop_lem_1546 Finset.univ (fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) = core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i)) := by
      rw [abs_eq_lem_178]
      congr 1
      funext i
      exact h_coeff_hyp_82 g (CombinatoricsGraphNs270 i) (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_step_hyp_39178
  · have hfin : w.A.ConvexMeasureReductionNs2 (g⁻¹ • y') := (IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_57738 g⁻¹).fin
    rw [← ConvexMeasureNs118.convex_measure_mem_lem_360 w.d ν g hfin, ← ConvexMeasureNs210.convex_measure_eq_lem_14, smul_inv_smul]
    exact h_step_hyp_46788

end AnalyticZeroFree
