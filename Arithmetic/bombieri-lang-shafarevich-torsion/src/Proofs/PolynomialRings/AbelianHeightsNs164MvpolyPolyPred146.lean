module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
open NumberField IsDedekindDomain Module
open scoped Nat

def IsMvpolyPolyPropPred146 {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (mvpolyPolyDef_804 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → CoreArithmeticNs3768 g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    mvpolyPolyDef_894 hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) /
      mvpolyPolyDef_894 hM ρ (a 0) ∈ O) ∧
    IsChart w' O fun i => (mvpolyPolyDef_894 hM ρ (a i.succ) / mvpolyPolyDef_894 hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def CombinatoricsGraphNs168 : Prop := IsAbelianHeightsEqPred334 →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CoreArithmeticNs3768 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (m m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → IsMvpolyPolyPropPred224 hM ρ y m₀ N₁ →
    m.sum_eq_lem_32 = algebraMap L (mvpolyPolyDef_804 hM ρ) a • m₀.sum_eq_lem_32 →
    (∀ x : mvpolyPolyDef_804 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (mvpolyPolyDef_804 hM ρ) K'] (j : L →+* L'),
      IsCompositum j (algebraMap L (mvpolyPolyDef_804 hM ρ)) (algebraMap L' K')
        (algebraMap (mvpolyPolyDef_804 hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), IsMvpolyPolyPropPred146 hM ρ δ K' w' →
      ∀ c ∈ smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def AbelianHeightsNs50 : Prop := IsPrimeSpectrumValIffPred → IsPrimeSpectrumExistsPred2 → SchemesCurvesNs658 →
  MatrixLinearNs1212 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (IsMatrixLinearLtPred38 hM)) ≠ 0 → IsMvpolyPolyPropPred12 hM ρ δ →
    (∀ x : mvpolyPolyDef_804 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → mvpolyPolyDef_804 hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      Eventually2 L (mvpolyPolyDef_804 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (mvpolyPolyDef_804 hM ρ) K').comp (algebraMap L (mvpolyPolyDef_804 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace L L' _ _ _ _ j.toAlgebra w w') →
          IsMvpolyPolyPropPred146 hM ρ δ K' w'

def ArtinGaloisNs2570 : Prop := IsPrimeSpectrumExistsPred2 → MatrixLinearNs1212 → IsAbelianHeightsLtPred42 → IsPadicValEqPred → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (IsMatrixLinearLtPred38 hM)) ≠ 0 → IsMvpolyPolyPropPred12 hM ρ δ →
    (∀ x : mvpolyPolyDef_804 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → mvpolyPolyDef_804 hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      Eventually2 L (mvpolyPolyDef_804 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (mvpolyPolyDef_804 hM ρ) K').comp (algebraMap L (mvpolyPolyDef_804 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' →
          IsMvpolyPolyPropPred146 hM ρ δ K' w'

def PrimeSpectrumStruct28 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  Eventually2 L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlace L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, Eventually2 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  Eventually2 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
