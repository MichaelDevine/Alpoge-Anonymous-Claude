module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs128
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}

theorem artin_galois_le_of_prime_lem_32 (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) (m : 𝓞 L) (polynomial_rings_exists_lem_126 : D.MatrixLinearNs2022.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.MatrixLinearNs2022.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o) ≤ sc.τ / 4)
    (h₁ : card_abs_prod_le_lem (fun o => V₁ o ≠ D.MatrixLinearNs2022.V none o + m * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x)
    (hx' : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₁ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x') :
    dist (w.primeDef_126 p x') (w.primeDef_126 p x) ≤ 2 * D.artinGaloisDef_346 := by
  have hz : p.1.ι (D.MatrixLinearNs2022.τ • m) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul D.c₀) := by
    rw [hm0, D.val_fld_3358, _root_.smul_zero, map_zero]
  have h_step_hyp_21172 : p.1.ι (D.MatrixLinearNs2022.τ • (0 : 𝓞 L)) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul D.c₀) := by
    rw [D.val_fld_3358]
  have hum : ∀ v', D.MatrixLinearNs2022.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.prop_fld_2258 v' (h ▸ polynomial_rings_exists_lem_126)
  have hu0 : ∀ v', D.MatrixLinearNs2022.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.prop_fld_1922 v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have infPlaceFinPlaceDiscrDef : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.artin_galois_prop_of_log_lem_6 m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.artin_galois_prop_of_log_lem_6 0 hu0 infPlaceFinPlaceDiscrDef D.c₀ h_step_hyp_21172 V₀ h_step_hyp_53970 (by simpa using h₀) x hx
  calc dist (w.primeDef_126 p x') (w.primeDef_126 p x)
      ≤ dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 (D.IsConvexMeasureExistsPred2 D.c₀)) (w.primeDef_126 p x') + dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 (D.IsConvexMeasureExistsPred2 D.c₀)) (w.primeDef_126 p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.artinGaloisDef_346 + D.artinGaloisDef_346 := add_le_add e₁ e₀
    _ = 2 * D.artinGaloisDef_346 := by ring

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs128
