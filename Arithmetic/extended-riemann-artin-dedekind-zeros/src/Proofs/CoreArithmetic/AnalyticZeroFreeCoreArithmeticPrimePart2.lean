module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisLePart3
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGalois2476
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMovePart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable (w : CombinatoricsGraphNs232)

theorem core_arithmetic_prop_of_prime_lem_50 (hI : IsArtinGaloisEqPred1330 w.A) {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (Θ : Nat.Primes → Type)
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
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
    (I : Fin N → Finset CombinatoricsGraphNs16) (hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : MatrixLinearNs110.ConvexMeasureNs w.A) (hν : ν.supp = Ps)
    (h_lt_hyp_1986 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t P (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))) :
    let S : ℝ := N * (R + 2)
    let matrix_linear_le_lem_536 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + matrix_linear_le_lem_536) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.logSumDef_14 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + matrix_linear_le_lem_536 := by
  obtain ⟨y, x, h_lt_hyp_1714, hy, hyb, hb, hx0, hxb, hxn, h_step_hyp_49714⟩ := artin_galois_prop_lem_2476 w hI Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_lt_hyp_82 hN CombinatoricsGraphNs270 h_step_hyp_18274 hU I hIn hId ν h_lt_hyp_1986
  exact artin_galois_prop_lem_2884 w hN Ps ν hν hR hδ hδ1 γ ϱ h_lt_hyp_1714 _ y hy hyb hb x hx0 hxb hxn h_step_hyp_49714

end AnalyticZeroFree
