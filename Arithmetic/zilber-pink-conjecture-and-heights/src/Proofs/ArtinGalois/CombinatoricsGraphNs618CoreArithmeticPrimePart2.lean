module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart31
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2476
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMovePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem core_arithmetic_prop_of_prime_lem_50 (hI : IsArtinGaloisEqPred1330 w.toConvexMeasureReductionNs) {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (Θ : CoreArithmeticNs226 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (CoreArithmeticNs226 L))
    (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.W.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32) (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε' ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ δ) (hζ : ∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 X) ≤ ζ)
    (t : CoreArithmeticNs226 L → (towerBound → Γ × h_step_hyp_2262) → w.W.M.F) (ht : ∀ p, ConvexMeasureStruct116 (t p))
    (htp : ∀ p E, MatrixLinearNs1134 E → CoreArithmeticNs3832 w.toConvexMeasureReductionNs (t p E))
    (r : (p : CoreArithmeticNs226 L) → (towerBound → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, MatrixLinearNs1134 G → ConvexMeasureConeNs14 (r p G)) (γ ϱ : CoreArithmeticNs226 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ p), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      γ p ≤ (w.norm_iff_lem p).b (IsAbelianHeightsLtPred32 X) ((w.norm_iff_lem p).nu_2 (t p (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r p G)))
    (h_lt_hyp_82 : ∀ p ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ p), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      norm_integral_eq_of_measurable_lem (t p (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm_integral_eq_of_measurable_lem (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
    (I : Fin N → Finset CombinatoricsGraphNs16) (hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.ConvexMeasureNs) (hν : ν.supp = Ps)
    (h_lt_hyp_1986 : ∀ p ∈ Ps, ν.n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))) :
    let S : ℝ := N * (R + 2)
    let matrix_linear_le_lem_536 : ℝ := N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + matrix_linear_le_lem_536) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' + 5 * N * δ ∧
      w.logSumDef_14 ν y ≤ N * D - ∑ p ∈ Ps, w.galoisLogCardDef p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + matrix_linear_le_lem_536 := by
  intro S matrix_linear_le_lem_536
  obtain ⟨y, x, h_lt_hyp_1714, hy, -, hyb, hb, hx0, hxb, hxn, h_step_hyp_49714⟩ := artin_galois_prop_lem_2476 w hI Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_lt_hyp_82 hN CombinatoricsGraphNs270 h_step_hyp_18274 hU I hIn hId ν h_lt_hyp_1986
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_7788 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have h_step_hyp_3238 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have h_le_hyp_10414 : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have h_le_hyp_10866 : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg h_le_hyp_7788 hδ.le; linarith
  have h_step_hyp_7144 : dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, h_step_hyp_3238]; exact hyb
  have h_step_hyp_18494 : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.norm_iff_lem p).b (y i) ((w.norm_iff_lem p).nu_2 (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right h_le_hyp_10866 (h_lt_hyp_1714 p hp)
    linarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_6104, h_ideal_eq_hyp_44⟩ := artin_galois_prop_lem_2884 w hN Ps ν hν hR hδ hδ1 γ ϱ h_lt_hyp_1714 _ y hy h_step_hyp_7144 hb x hx0 h_step_hyp_18494 hxn h_step_hyp_49714
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, h_step_hyp_3238]; ring
    linarith
  · refine h_ideal_eq_hyp_44.trans ?_
    have h_abs_hyp_36 : ∀ p ∈ Ps, w.galoisLogCardDef p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.galoisLogCardDef p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.galoisLogCardDef p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have h_poly_hyp_34 := h_lt_hyp_1714 p hp
      have h_sqrt_le_hyp_16 : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le h_poly_hyp_34
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * h_step_hyp_3238
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum h_abs_hyp_36
    linarith

end AnalyticZeroFree.Field.Quantitative
