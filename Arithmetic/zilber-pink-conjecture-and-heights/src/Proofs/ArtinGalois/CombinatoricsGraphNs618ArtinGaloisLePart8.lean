module

public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1540
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdealPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1678
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_le_lem_1814 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_le_lem_1180 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_1814 _ _ _

private theorem card_le_lem_508 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : CoreArithmeticNs226 L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := ArtinGaloisNs2858.IdealNormIdealInjStruct K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem artin_galois_prop_lem_2204 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α))) t)
      (coreArithmeticDef_1216 (w.A.res p.1.P) (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, h_finrank_hyp_70⟩ := card_le_lem_508 K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans h_finrank_hyp_70
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one val_fld_2864]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith [sc.artin_galois_le_lem_1846]
    linarith [sc.tot_deg_le_lem_36, sc.artin_galois_le_lem_1846]
  have hτ1 : sc.τ ≤ 1 := sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) h_ideal_eq_hyp_18)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.val_fld_4476.1
  have h_eq_hyp_9734 : ∀ {Δ : Type} (Z : towerBound → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z IsConvexMeasureExistsPred82 => hV.convex_measure_eq_lem_7476 fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact IsConvexMeasureExistsPred82 o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold coreArithmeticDef_1216
  refine (sum_le_lem_1180 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : towerBound → p.1.ι.range := fun o => ⟨artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : towerBound → p.1.ι.range := fun o => ⟨artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o,
    ⟨w.artinGaloisDef_1058 1 (X (pos α)) o + w.artinGaloisDef_1058 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α))) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z₁ :=
    convex_measure_eq_lem_5488 (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z₂ :=
    convex_measure_eq_lem_5488 (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : card_abs_prod_le_lem (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => artinGaloisDef_854 p (IsArtinGaloisPropPred70 w X pos W (pos α)) o ≠ artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact artin_galois_prop_lem_1540 hG α
  refine convex_measure_le_of_log_card_lem_4 _ (h_eq_hyp_9734 Z₁ fun o o' hX hW => ?_) (h_eq_hyp_9734 Z₂ fun o o' hX hW => ?_) hpr hτ2 diff_on_diff_exists_lem_8
  · have hs : IsArtinGaloisPropPred70 w X pos W (pos α) o = IsArtinGaloisPropPred70 w X pos W (pos α) o' := by
      unfold IsArtinGaloisPropPred70
      split
      · simp only [CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058, hs]
  · apply Subtype.ext
    simp only [Z₂, artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058, hX, hW]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1678
