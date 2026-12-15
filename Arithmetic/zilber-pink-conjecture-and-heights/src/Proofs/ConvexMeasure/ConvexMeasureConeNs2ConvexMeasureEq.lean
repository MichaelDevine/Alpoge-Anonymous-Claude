module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618

import Proofs.ConvexMeasure.CombinatoricsGraphNs618PolynomialRingsNs2238

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (smul)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace ConvexMeasureNs1798

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)

variable {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}

include h hG

theorem Lift.convex_measure_eq_lem_2030 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (s) :
    MatrixLinearNs606 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s) ∧
    O.matrixLinearDef_1292 (convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s) =
      O.Z.F γ (absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) s) ⊞₂
        ϱ • (O.G' (matrix_linear_exists_lem g 0) ⊞₂ O.G' (matrix_linear_exists_lem g 1)) :=
  ConvexMeasureNs450.convex_measure_eq_lem_6490 h hG hq g s

theorem Lift.card_eq_of_zmod_lem_22 (hq : O.Lift ϱ γ q) (g : MatrixLinearNs806 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.matrixLinearDef_1292 (zmodDef_6 p C (convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (matrix_linear_exists_lem g 0) ⊞₂ O.G' (matrix_linear_exists_lem g 1)) ⊞₂
        zmodDef_6 p C (fun v => O.Z.F γ (absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) v)) s := by
  rw [convex_measure_eq_lem_5090]
  exact (ConvexMeasureNs450.card_mem_of_zmod_lem h hG hq g C s).2

variable {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem convex_measure_eq_lem_2234 (hq : O.Lift ϱ γ q) {σ : convexMeasureDef_312} (h1 : convex_measure_eq_lem_1760 σ E₁ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0))
    (h2 : convex_measure_eq_lem_1760 σ E₂ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1)) (v) :
    σ • convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      ConvexMeasureNs450.zmodDef_82 q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [ConvexMeasureNs450.matrix_linear_eq_of_zmod_lem_132 hq.convex_measure_eq_lem_1910.eqv (matrix_linear_le_lem_282 h hG O ϱ).convex_measure_eq_lem_1910.eqv hE σ v, h1, h2]

theorem Lift.convex_measure_eq_of_zmod_lem_328 (hq : O.Lift ϱ γ q) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, ConvexMeasureConeNs2 Z (y v)) (s) :
    zmodDef_6 p C (fun v => convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      zmodDef_6 p C (convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ zmodDef_6 p C y s := by
  obtain ⟨σ, h1, h2, I, hI, h_step_hyp_10612⟩ := ConvexMeasureNs450.matrix_linear_eq_of_zmod_lem_86 hE IsConvexMeasureExistsPred82
  have hoff : ∀ v ∈ C, MatrixLinearNs1824 p j (σ • y v) := fun v core_arithmetic_eq_lem_15176 =>
    ⟨I, ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (ConvexMeasureConeNs2.smul (hy v core_arithmetic_eq_lem_15176) σ) hI, h_step_hyp_10612⟩
  apply MulAction.injective σ
  dsimp only
  rw [abs_mem_of_zmod_lem_2, convex_measure_eq_lem_3814, abs_mem_of_zmod_lem_2, abs_mem_of_zmod_lem_2]
  simp only [convex_measure_eq_lem_3814, convex_measure_eq_lem_2234 h hG hE hq h1 h2]
  exact ConvexMeasureNs450.split h hG hq C hoff s

theorem Lift.convex_measure_eq_of_card_lem_6 (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (zmodDef_6 p C (convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ ⊞₂
        zmodDef_230 D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, ConvexMeasureConeNs14 (zmodDef_6 p C (convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • zmodDef_30 W (j + 1) ![E₁, E₂]) := by
  have hy := matrix_linear_le_lem_282 h hG O ϱ
  refine (card_integral_le_of_zmod_lem h hq.convex_measure_ne_zero_lem_166 hq.convex_measure_eq_lem_1910.eqv hy.convex_measure_eq_lem_1910.eqv hq.sum_ne_zero_of_abs_lem hy.sum_ne_zero_of_abs_lem hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := ConvexMeasureNs450.convex_measure_eq_lem_6604 hE
  have hc := (integrable_lin_indep_eq_zero_of_zmod_lem C).choose_spec.2.2 _ O.Z _ _
    (ConvexMeasureNs450.lin_indep_zmod_eq_lem_8 (1 : MatrixLinearNs806 p j)) γ hq.convex_measure_ne_zero_lem_166 s
  rw [schemes_curves_eq_lem_2 O h hG] at hc
  rw [← ConvexMeasureNs450.zmod_eq_lem_660 σ, abs_mem_of_zmod_lem_2, funext (convex_measure_eq_lem_2234 h hG hE hq h1 h2),
    ConvexMeasureNs450.convex_measure_eq_lem_3802 h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.convex_measure_prop_of_exp_card_lem_14 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (absDef_16 η) ≤ C.card * α) (s) :
    let PolynomialRingsNs2238 : ℝ≥0 → ConvexMeasureNs1340 W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • convexMeasureDef_462 (PolynomialRingsNs2238 α) (G.up (j + 1)) E₁ E₂ v
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ^ 2 =
      C.card ^ 2 * norm_integral_eq_of_measurable_lem (x s) ^ 2 - 2 * C.card * α * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) +
      (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (zmodDef_6 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • zmodDef_6 p C x s)
      (convexMeasureDef_462 (PolynomialRingsNs2238 (α - (C.card : ℝ≥0)⁻¹)) (PolynomialRingsNs2238 (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * absDef_16 η) / C.card := by
  intro PolynomialRingsNs2238 c x
  obtain ⟨σ, h1, h2⟩ := ConvexMeasureNs450.convex_measure_eq_lem_6604 (j := j) hE
  have val_fld_5610 : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have h_le_hyp_10430 := (matrix_linear_le_lem_282 h hG O c).convex_measure_eq_lem_1910.eqv
  have eA := ((ConvexMeasureNs450.convex_measure_prop_lem_1590 h hG hG' hα).smul h hG c).convex_measure_eq_lem_1910.eqv
  have hx : ∀ v, σ • x v = ConvexMeasureNs450.zmodDef_82 (fun E => c • ConvexMeasureNs450.PolynomialRingsNs2238 G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = convexMeasureDef_462 _ _ (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1)) v
    rw [← h1, ← h2, ← ConvexMeasureNs450.matrix_linear_eq_of_zmod_lem_132 eA h_le_hyp_10430 hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, convexMeasureDef_462, convex_measure_eq_lem_5054, PolynomialRingsNs2238]
  have hH : σ • zmodDef_6 p C x s = zmodDef_6 p C (ConvexMeasureNs450.zmodDef_82 (fun E => c • ConvexMeasureNs450.PolynomialRingsNs2238 G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [abs_mem_of_zmod_lem_2, funext hx]
  obtain ⟨matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, mvpoly_poly_eq_lem_1066⟩ := ConvexMeasureNs450.convex_measure_prop_of_exp_card_lem_10 h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← ConvexMeasureNs450.zmod_eq_lem_660 σ (zmodDef_6 p C x s), hH, ← ConvexMeasureNs450.zmod_eq_lem_660 σ (x s), hx]; exact matrix_linear_eq_lem_13958
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact artin_galois_le_lem_2990
  · rw [← dist_smul σ, smul_comm σ _ (zmodDef_6 p C x s), hH,
      ConvexMeasureNs450.matrix_linear_eq_of_zmod_lem_132 (ConvexMeasureNs450.convex_measure_prop_lem_1590 h hG hG' (tsub_le_self.trans hα)).convex_measure_eq_lem_1910.eqv
        (ConvexMeasureNs450.convex_measure_prop_lem_1590 h hG hG' val_fld_5610).convex_measure_eq_lem_1910.eqv hE σ s, h1, h2]
    exact mvpoly_poly_eq_lem_1066

set_option linter.unusedVariables false in
theorem Lift.convex_measure_prop_of_card_lem_26 (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) E₁ E₂
    dist (zmodDef_6 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(absDef_16 η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := ConvexMeasureNs450.convex_measure_eq_lem_6604 (j := j) hE
  have hΦ := convex_measure_eq_lem_2234 h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, abs_mem_of_zmod_lem_2, funext hΦ, hΦ]
  exact ConvexMeasureNs450.convex_measure_prop_of_zmod_lem_16 h hG hq 1 C s

end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
