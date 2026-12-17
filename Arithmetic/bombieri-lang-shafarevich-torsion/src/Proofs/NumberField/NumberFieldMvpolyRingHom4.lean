module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
open NumberField IsDedekindDomain Module
open scoped Nat

def numberFieldMvpolyAlgHomDef_12 {g M : ℕ} {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (δ : ℕ) {L' : Type} [Field L']
    [NumberField L'] (K' : Type) [Field K'] [Algebra L' K'] [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∃ (a : Fin (g + 1) → aux_sym_10374 g M → L') (u₀ : Fin g → L') (r : ℕ)
    (O : Subalgebra (𝓞 L') K'),
    r ^ g ∣ δ ! ^ (6 * g) ∧ (∀ j c, w'.valuation L' (a j c) ≤ 1) ∧
    mvpolyAlgHomSumDef hM ρ (a 0) ≠ (0 : K') ∧
    (∀ c, algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) /
      mvpolyAlgHomSumDef hM ρ (a 0) ∈ O) ∧
    AuxStruct170 w' O fun i => (mvpolyAlgHomSumDef hM ρ (a i.succ) / mvpolyAlgHomSumDef hM ρ (a 0) -
      algebraMap L' K' (u₀ i)) / r

def AuxNs1271 : Prop := numberFieldAlgHomDef_9 →
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : aux_sym_10374 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (m m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (a : L) (N₁ δ : ℕ),
    y ≠ 0 → numberFieldKaehlerMvpolyDef hM ρ y m₀ N₁ →
    m.aux_sym_198 = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • m₀.aux_sym_198 →
    (∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
      [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'] (j : L →+* L'),
      IsCompositumInternal j (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (algebraMap L' K')
        (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K') →
      ∀ w' : HeightOneSpectrum (𝓞 L'), numberFieldMvpolyAlgHomDef_12 hM ρ δ K' w' →
      ∀ c ∈ smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K'), ∃ b,
        w'.valuation L' (c * j (a * (N₁ * δ ! ^ (6 * g) : ℕ))) ≤ w'.valuation L' (j (y b)) ^ 2

def AuxNs764 : Prop := intermediateFieldNumberFieldAlgHomDef_3 → intermediateFieldNumberFieldAlgHomDef_5 → AuxNs4709 →
  AuxNs3081 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (aux_sym_5276 hM)) ≠ 0 → intermediateFieldMvpolyFinrankDef hM ρ δ →
    (∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsTranscendenceBasis L x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      AuxNs50 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K').comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w') →
          numberFieldMvpolyAlgHomDef_12 hM ρ δ K' w'

def AuxNs5624 : Prop := intermediateFieldNumberFieldAlgHomDef_5 → AuxNs3081 → auxDef_12518 → auxDef_13264 → ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (δ : ℕ),
    ρ (.X (aux_sym_5276 hM)) ≠ 0 → intermediateFieldMvpolyFinrankDef hM ρ δ →
    (∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    (∃ x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsTranscendenceBasis L x) →
    ∀ w : HeightOneSpectrum (𝓞 L),
      AuxNs50 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
        (algebraMap L' K').comp j =
          (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K').comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) →
        ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w' →
          numberFieldMvpolyAlgHomDef_12 hM ρ δ K' w'

def numberFieldRingHomAlgHomDef_19 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'],
    (L →+* L') → HeightOneSpectrum (𝓞 L') → Prop) (S : Finset (HeightOneSpectrum (𝓞 L))),
  AuxNs50 L K (fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w') →
      P L' K' j w') →
  (∀ w ∈ S, AuxNs50 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') →
  AuxNs50 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
    ∀ w' : HeightOneSpectrum (𝓞 L'), P L' K' j w'

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
