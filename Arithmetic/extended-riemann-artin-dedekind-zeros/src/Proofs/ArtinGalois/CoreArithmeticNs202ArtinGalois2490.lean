module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGaloisNs2992
public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGaloisCard
public import Proofs.ConvexMeasure.CoreArithmeticNs202ExpEq48
public import Proofs.ArtinGalois.ArtinGaloisNs1418ArtinGalois1640

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem artin_galois_prop_lem_2490 {w : CombinatoricsGraphNs232 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : CoreArithmeticNs3364} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (matrix_eq_zero_lem_168 : ArtinGaloisNs408 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    ArtinGaloisNs408 w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := matrix_eq_zero_lem_168 X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def IsExpNeZeroPred4 (h η : ℝ) (K s h_step_hyp_10282 : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - h_step_hyp_10282 : ℤ) : ℝ) * η)

theorem artin_galois_eq_lem_8434 {K s h_step_hyp_10282 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (hs : s + h_step_hyp_10282 ≤ K) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K s (matrixLinearDef_60 h_step_hyp_10282 G))) h η =
      AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 G) (IsExpNeZeroPred4 h η K s h_step_hyp_10282) η := by
  have e : matrixLinearDef_60 h_step_hyp_10282 G = fun j : ℕ => G ((h_step_hyp_10282 : ℤ) - 1 - j) := rfl
  rw [e, convex_measure_eq_lem_2908 K s h_step_hyp_10282 G hG hs, IsExpNeZeroPred4, ← exp_eq_lem_48 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 G) hh hη]
  rfl

theorem artin_galois_prop_lem_1186 (D : ArtinGaloisNs2992 F) (e : ι → F) (num start : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L))
    {K h_step_hyp_10282 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282)
    (hs : ∀ k, start k + h_step_hyp_10282 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K (start k) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 ⟨k, a, r, ν⟩ τ'))) h η =
      AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ'))
        (IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282) η := by
  have hG : ∀ i, IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < h_step_hyp_10282 := by
    intro i hi
    rcases ν with t | t
    · simp only [IsAbsPropPred20] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have matrix_eq_zero_lem_168 : absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 ⟨k, a, r, ν⟩ τ' =
      matrixLinearDef_60 h_step_hyp_10282 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ') := by
    rcases ν with t | t
    · simp only [absDef_286, IsAbsPropPred20]
      split_ifs <;> rfl
    · rfl
  rw [matrix_eq_zero_lem_168]
  exact artin_galois_eq_lem_8434 hh hη _ hG (hs k)

def artinGaloisDef_1302 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.MatrixLinearNs650 (num b.1)) ⊕ Fin (D.MatrixLinearNs2072 (num b.1))) ≃ ArtinGaloisStruct242 D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem artin_galois_prop_lem_2472 {w : CombinatoricsGraphNs232 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : CoreArithmeticNs3364} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (prop_fld_1970 : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a' α), ArtinGaloisNs408 w J' R D ε) (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α)) :
    ArtinGaloisNs408 w J R D ε := by
  subst prop_fld_1970
  exact hP J

theorem artin_galois_prop_lem_2494 (D : ArtinGaloisNs2992 F) (e : ι → F) (num start : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L))
    {K h_step_hyp_10282 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282)
    (hs : ∀ k, start k + h_step_hyp_10282 ≤ K) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (q : ℕ) [NeZero q] {R ε : ℝ}
    (idealDerivDef_2 : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)), w.PolynomialRingsNs1196 sc ((fun _ => q) ν)
        fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ'))
          (IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282) η,
      ArtinGaloisNs408 w J R (idealDerivDef_2 k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (ArtinGaloisStruct242 D num) : ℝ) ≤ sc.T) (prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : ArtinGaloisStruct242 D num, w.PolynomialRingsNs1196 sc ((fun _ => q) n) fun τ' =>
      AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K (start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ'))) h η) :
    ArtinGaloisNs408 w J (2 * w.artinGaloisDef_1328 * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * idealDerivDef_2 k + w.artinGaloisDef_1328 * sc.T ^ 3)
      (4 * w.artinGaloisDef_1328 * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      ArtinGaloisNs408 w (fun ν : Fin (D.MatrixLinearNs650 (num b.1)) ⊕ Fin (D.MatrixLinearNs2072 (num b.1)) => J (artinGaloisDef_1302 D num ⟨b, ν⟩)) R (idealDerivDef_2 b.1) ε := by
    rintro ⟨k, x, r⟩
    refine artin_galois_prop_lem_2472 L (a' := fun ν τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22
      (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ')) (IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282) η) ?_ (hcol k) _
    funext ν τ'
    exact artin_galois_prop_lem_1186 L D e num start convexMeasureDef_462 hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.MatrixLinearNs650 (num b.1)) ⊕ Fin (D.MatrixLinearNs2072 (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (artinGaloisDef_1302 D num)]
    exact hN
  have hS := artin_galois_prop_of_card_lem_10 w (fun b ν => J (artinGaloisDef_1302 D num ⟨b, ν⟩)) (fun b => idealDerivDef_2 b.1) hR hε hRT hN' prop_fld_2202 hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), idealDerivDef_2 b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * idealDerivDef_2 k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact ArtinGaloisNs1418.artin_galois_prop_lem_1640 (artinGaloisDef_1302 D num) J hS

end ArtinDedekindLSeries.CoreArithmeticNs202
