import Proofs.CombinatoricsGraph.PCombinatoricsGraphNs978

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g M : ℕ} {w w' : complexAnalyticDef_90 g → ℝ} {f f' : complexAnalyticDef_90 g → ℂ} {n n' a b c : ℤ} {F F' : complexAnalyticDef_90 g → ArtinGaloisNs1088 g} {v : complexAnalyticDef_90 g}

namespace EuclideanPlaneR2

variable (tm : TM)
include tm

theorem disjointDef {D H Ψ : complexAnalyticDef_90 g → ArtinGaloisNs1088 g} (hD : CombinatoricsGraphNs978 (-15) 0 (-1) D) (hH : CombinatoricsGraphNs978 (-14) (-1) (-1) H) (hΨ : CombinatoricsGraphNs978 (-15) 0 0 Ψ) :
    (∀ v ∈ ConvexMeasureNs1340 g, (1 + D v).det ≠ 0) ∧ ∀ i j, WittSubspaceNs282 (fun _ => 4) fun v : complexAnalyticDef_90 g =>
      ((fromBlocks 1 (sym v) 0 1 : AbelianHeightsNs14 g ℂ) * (fromBlocks 1 0 (H v) 1 : AbelianHeightsNs14 g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : AbelianHeightsNs14 g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : AbelianHeightsNs14 g ℂ)) i j := by
  have N := (combinatorics_graph_le_lem_1456 g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : CombinatoricsGraphNs978 (-1) 0 0 D) i j
  have A' : CombinatoricsGraphNs978 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ polynomial_rings_eq_lem_2 g by linarith
  have τ : CombinatoricsGraphNs978 3 0 1 (sym (g := g)) := .matrix_linear_eq_lem_192 tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : CombinatoricsGraphNs978 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, core_arithmetic_eq_lem_16472 _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : CombinatoricsGraphNs978 (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : CombinatoricsGraphNs978 (-10) 0 0 _)
  have U : CombinatoricsGraphNs978 (-10) 0 (-1) _ := τ.mul tm hH
  have H' : CombinatoricsGraphNs978 (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : CombinatoricsGraphNs978 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : CombinatoricsGraphNs978 0 0 0 _ := (((τ.mul tm hD.T : CombinatoricsGraphNs978 (-4) 0 0 _).core_arithmetic_prop_lem_12 tm (hΨ.le tm) : CombinatoricsGraphNs978 (-3) 0 0 _).core_arithmetic_prop_lem_12 tm (U.mul tm σ) :
    CombinatoricsGraphNs978 (-2) 0 0 _).add tm ((R.le tm : CombinatoricsGraphNs978 (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : CombinatoricsGraphNs978 0 0 0 _ := H'.mul tm A'
  have c₄ : CombinatoricsGraphNs978 0 0 0 _ := (((hD.T.up' tm).le tm : CombinatoricsGraphNs978 (-7) 0 0 _).core_arithmetic_prop_lem_12 tm ((hH.mul tm σ : CombinatoricsGraphNs978 (-9) (-1) 0 _).up' tm) :
    CombinatoricsGraphNs978 (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ ConvexMeasureNs1340 g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v core_arithmetic_eq_lem_15176 S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v core_arithmetic_eq_lem_15176))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v core_arithmetic_eq_lem_15176 => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v core_arithmetic_eq_lem_15176 (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : ArtinGaloisNs1088 g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v core_arithmetic_eq_lem_15176 => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v core_arithmetic_eq_lem_15176 (_ + _), transpose_add, transpose_one]
    noncomm_ring

end EuclideanPlaneR2
end CoreArithmeticNs1418.P
