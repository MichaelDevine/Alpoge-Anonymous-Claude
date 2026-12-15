module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs3832
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {A : MatrixLinearNs110}

theorem CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 {u : A.M.F} (h : CoreArithmeticNs3832 A u) : u.integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).1

theorem CoreArithmeticNs3832.smul {u : A.M.F} (h : CoreArithmeticNs3832 A u) (t : ℝ≥0) : CoreArithmeticNs3832 A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, ?_⟩
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact A.toConvexMeasureNs210.integral_ne_zero_lem_4
  · refine ⟨x.tensorLiouvilleDef_6 t, ?_, A.toConvexMeasureNs210.scale t x ht hx⟩
    obtain ⟨I, h_eq_hyp_9140⟩ := hx
    exact ⟨I, h_eq_hyp_9140.tensorLiouvilleDef_6 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem core_arithmetic_eq_lem_18084 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) : CoreArithmeticNs3832 A (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) := by
  exact ⟨_, convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82, rfl⟩

theorem core_arithmetic_eq_lem_6630 (B : WittSubspaceNs122) : CoreArithmeticNs3832 A (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) := by
  have hg : ConvexMeasureNs1526 B.g.1 := B.g.2
  exact ⟨(ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1, (convex_measure_eq_lem_3806 B.I).move hg, (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_816 B.g (convex_measure_eq_lem_3806 B.I)).symm⟩

theorem CoreArithmeticNs3832.prime_spectrum_ideal_norm_ideal_le_lem_2 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : CoreArithmeticNs3832 A u) (h' : CoreArithmeticNs3832 A u') :
    dist ((A.pl ℓ).nu_2 u) ((A.pl ℓ).nu_2 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', core_arithmetic_eq_zero_lem_808 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).1, core_arithmetic_eq_zero_lem_808 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx').1]

theorem CoreArithmeticNs3832.core_arithmetic_eq_of_prime_lem_50 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : CoreArithmeticNs3832 A u)
    (h' : CoreArithmeticNs3832 A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).nu_2 (t • u)) ((A.pl ℓ).nu_2 (t • u')) = t * dist u u' := by
  rw [(h.smul t).prime_spectrum_ideal_norm_ideal_le_lem_2 hI ℓ (h'.smul t), CoreArithmeticNs3666.convex_measure_eq_zero_lem]

end AnalyticZeroFree
