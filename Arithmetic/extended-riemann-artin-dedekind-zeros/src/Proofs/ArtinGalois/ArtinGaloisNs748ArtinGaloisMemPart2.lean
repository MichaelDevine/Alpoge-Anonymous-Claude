module

public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEqPart3
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEqPart4
public import Proofs.ArtinGalois.ArtinGaloisNs748Drop
public import Proofs.ArtinGalois.ArtinGaloisNs748ConeArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs748MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs748IdealExists

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem artin_galois_mem_lem_174 (hℓ : ∀ i, norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ ρ / 2 ∧ norm_integral_eq_of_measurable_lem (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ConvexMeasurePermNs h.toExt ρ y ∧ ConvexMeasurePermNs h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → norm_integral_eq_of_measurable_lem z ≤ ρ / 2 → norm_integral_eq_of_measurable_lem x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = norm_integral_eq_of_measurable_lem z := by
      unfold norm_integral_eq_of_measurable_lem
      conv_lhs => rw [← convex_measure_eq_zero_lem_972 (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : norm_integral_eq_of_measurable_lem x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace ConvexMeasureNs30

structure CoreArithmeticNs190 (U : ConvexMeasureNs30 h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  coreArithmeticDef_1080 : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  matrix_linear_eq_zero_lem_1342 : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem mvpoly_poly_val_le_lem (U : ConvexMeasureNs30 h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ ρ / 2 ∧ norm_integral_eq_of_measurable_lem (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.CoreArithmeticNs190 γ) : Indep U.s.prodDef_4 (AbsVariant h.toExt ℓ o) A ρ γ :=
  ⟨artin_galois_mem_lem_174 hℓ ho, U.abs_eq_lem_14 hb.sup, U.matrix_linear_eq_zero_lem_1342 hb.matrix_linear_eq_zero_lem_1342, U.coreArithmeticDef_1080 hb.coreArithmeticDef_1080, U.drop hb.drop, U.core_arithmetic_prop_lem_12 hb.sub,
    U.ideal_exists_lem hρ hb.strip⟩

end ConvexMeasureNs30

end ArtinDedekindLSeries.ArtinGaloisNs748
