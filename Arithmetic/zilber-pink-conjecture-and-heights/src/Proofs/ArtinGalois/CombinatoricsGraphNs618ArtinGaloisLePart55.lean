module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart90

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs830
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_870 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem artin_galois_le_lem_3718 (g : CoreArithmeticNs2422) (n iA artinGaloisDef_970 j i : ℕ) : (IsGaloisLePred g n iA artinGaloisDef_970 j).f i ≤ 1 := by
  unfold IsGaloisLePred
  split_ifs
  · simp only [CoreArithmeticNs2422.convexMeasureDef_346]
    split_ifs <;> omega
  · simp [artinGaloisDef_420]

theorem artin_galois_le_lem_2802 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : IsArtinGaloisLePred68 n iL f j i ≤ f i := by
  unfold IsArtinGaloisLePred68
  split_ifs <;> omega

theorem artin_galois_prop_lem_1568 {g : CoreArithmeticNs2422} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (iA artinGaloisDef_970 : κ → ℕ)
    (S : κ → WittSubspaceNs8 g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : ConvexMeasureNs1910 n (absDef_386 (Ps := Ps) g σ n iA artinGaloisDef_970 S (Sum.inr x, τ')) := by
  simp only [absDef_386]
  split_ifs with hσ
  · exact artin_galois_le_lem_870 n
  · refine WittSubspaceNs8.measurable_lt_lem_22 _ fun i => ?_
    have h1 := artin_galois_le_lem_3718 g n (iA x.2.1) (artinGaloisDef_970 x.2.1) (x.2.2.1 + 1) i
    have h2 := (artin_galois_le_lem_2802 n (logDef_60 g (iA x.2.1) (artinGaloisDef_310 x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [IsConvexMeasureLePred18, artinGaloisDef_316, artinGaloisDef_420]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem artin_galois_prop_lem_368 {g : CoreArithmeticNs2422} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (iA artinGaloisDef_970 : κ → ℕ)
    (S : κ → WittSubspaceNs8 g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (coreArithmeticDef_1476 g T).CoreArithmeticNs2604 (absDef_386 (Ps := Ps) g σ n iA artinGaloisDef_970 S (Sum.inr x, τ')) := by
  simp only [absDef_386]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact artin_galois_eq_lem_9096 (WittSubspaceNs8.convex_measure_le_lem_3280 _)

theorem artin_galois_prop_lem_3104 {g : CoreArithmeticNs2422} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (iA artinGaloisDef_970 : κ → ℕ)
    (S : κ → WittSubspaceNs8 g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    absDef_386 (Ps := Ps) g σ n iA artinGaloisDef_970 S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [absDef_386]
  split_ifs with hσ
  · simp
  · exact WittSubspaceNs8.convex_measure_le_lem_1214 _ m μ

theorem artin_galois_prop_lem_1698 {g : CoreArithmeticNs2422} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (iA artinGaloisDef_970 : κ → ℕ)
    (S : κ → WittSubspaceNs8 g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    absDef_386 (Ps := Ps) g σ n iA artinGaloisDef_970 S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [absDef_386, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := artin_galois_eq_zero_lem_622 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 (p : CoreArithmeticNs226 L))) (S α) (hS α) τ'
    funext m μ
    simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs830
