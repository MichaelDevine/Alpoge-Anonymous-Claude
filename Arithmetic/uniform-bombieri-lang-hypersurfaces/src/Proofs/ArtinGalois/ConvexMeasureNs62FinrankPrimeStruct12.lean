module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeights192
public import Proofs.AbelianHeights.CorollariesMatrixZmodExists

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def FinrankPrimeStruct12 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W →
    p.Prime → B (finrank ℚ F) < p → IsMatrixZmodExistsPred4 W p

def FinrankStruct136 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : SchemesCurvesStruct92 W) (m : ℕ),
    W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W → finrank ℚ F ≤ m → (∀ σ, schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def IsArtinGaloisNeZeroPred4 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ IsAbelianHeightsExistsPred52 W ∧ IntermediateField.adjoin ℚ {jInv W} = ⊤ ∧ IsAbelianHeightsExistsPred46 W p

def IsFinrankPrimeExistsPred : Prop :=
  ∀ B, FinrankStruct136 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ IsMatrixZmodExistsPred4 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ IsArtinGaloisNeZeroPred4 V p

def IsArtinGaloisEqPred308 : Prop :=
  PrimeProdZmodStruct → AbelianHeightsStruct228 → IsMatrixPrimeCardExistsPred4 → IsMatrixDetPrimeExistsPred4 → IsFinrankPrimeExistsPred

def DiscrFinrankAbsStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (naturalRadical (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def IsDiscrFinrankPrimeLePred2 : Prop :=
  ∀ B, FinrankStruct136 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    IsArtinGaloisNeZeroPred4 W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (naturalRadical (discr F).natAbs) ≤ log (6 * p) + d * IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def IsPrimeMonoNeZeroPred : Prop :=
  IsFinrankPrimeExistsPred → DiscrFinrankAbsStruct2 → IsDiscrFinrankPrimeLePred2 → PrimeStruct60 → PrimeStruct44 →
    FinrankPrimeStruct (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      IsAbelianHeightsExistsPred46 W p →
        ¬ IsMatrixZmodExistsPred4 W p ∧ IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ ArtinGaloisNs1958 d (1 / 6) (A d)) → FinrankStruct136 B →
      FinrankPrimeStruct12 fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def IsMatrixZmodMatrixEqZeroPred (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, CoreArithmeticNs3616 X τ₁ τ₂ → SchemesCurvesNs516 ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def IsAnalyticOrderDetMatrixNePred (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → IsMatrixZmodMatrixEqZeroPred ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def IsPrimeZmodExistsPred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, ConvexMeasureNs256 t N A r b β n m R ∧ IsAnalyticOrderDetMatrixNePred t R

def PrimeSpectrumMatrixDetStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = discrMatrixDef (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = absZmodDef_24 k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → IsMatrixZmodMatrixEqZeroPred ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ 0 ≤ valPrimeSpectrumDef_6 w (j 0) ∧ 0 < g w ∧ g w ≤ valPrimeSpectrumDef_6 w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < valPrimeSpectrumDef_6 w (j 0 - c) → g w ≤ valPrimeSpectrumDef_6 w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def IsMatrixZmodEqPred2 : Prop := IsPrimeZmodExistsPred16 → PrimeSpectrumMatrixDetStruct4

def IsZmodMatrixZmodExistsPred (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def IsMatrixDetPrimeExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), MatrixLinearNs2686 J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ IsZmodMatrixZmodExistsPred φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ IsZmodMatrixZmodExistsPred α → 1 ≤ m → m ≤ d → IsZmodMatrixZmodExistsPred (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  galois_finrank_exists_lem_2 : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = discrMatrixDef (τ a)
  prop_fld_1828 : ∀ a k v, ι (ξ a k v) = absZmodDef_24 k p v (τ a)
  core_arithmetic_eq_lem_24226 : ∀ a, MatrixLinearNs2686 (J a)
  core_arithmetic_eq_lem_24108 : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  prop_fld_830 : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def IsLinearRecurrenceLtPred6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    IsArtinGaloisNeZeroPred4 W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def IsFinrankMatrixPrimeExistsPred : Prop :=
  ∀ B, FinrankStruct136 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    IsArtinGaloisNeZeroPred4 W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valPrimeSpectrumDef_6 w (6 * p * M : L) = 0 →
        0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ IsZmodMatrixZmodExistsPred (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ IsZmodMatrixZmodExistsPred ((Y.adjugate * f.S s a) ^ (6 * m))

def PrimeSpectrumGaloisDiscrStruct : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def IsArtinGaloisEqPred1800 : Prop :=
  IsLinearRecurrenceLtPred6 → PrimeSpectrumGaloisDiscrStruct → IsFinrankMatrixPrimeExistsPred → IsMatrixDetPrimeExistsPred → PrimeSpectrumMatrixDetStruct4 → IsDiscrFinrankPrimeLePred2

end Corollaries.ConvexMeasureNs62
