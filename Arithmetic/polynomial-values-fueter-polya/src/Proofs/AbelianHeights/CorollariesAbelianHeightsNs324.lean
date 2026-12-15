module
public import Proofs.AbelianHeights.CorollariesSumNeZero
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module AbcStatement AbelianHeightsNs338

namespace AbelianHeightsNs166

section ArtinGaloisNs2148

variable {F : Type} [Field F] [NumberField F]

def AbelianHeightsNs324 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def core_arithmetic_eq_lem_1110 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def primeSpectrumDef_54 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, AbelianHeightsNs324 S (x i)) ∧ ∑ i, a i * x i = 1 ∧ IsSumNeZeroPred20 fun i => a i * x i}

open scoped Classical in
def IsPrimeValAbsExistsPred2 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def IsPrimeSpectrumIdealNormIdealExistsPred30 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def primeSpectrumDef_56 {n : ℕ} (MatrixLinearNs1282 : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, AbelianHeightsNs324 MatrixLinearNs1282 (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ logHeightDef_6 t ∧ logHeightDef_6 t ≤ κ * V}

end ArtinGaloisNs2148

def IsSumExistsPred108 {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def abelianHeightsDef_828 (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def IsSumNeZeroPred8 {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def IsAbelianHeightsExistsPred204 {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def sumDef_260 (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => abelianHeightsDef_828 m).filter fun x => ∑ j, x j = 0 ∧ ¬ IsAbelianHeightsExistsPred204 x

def cardDef_104 (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def abelianHeightsDef_504 (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => abelianHeightsDef_828 m).filter fun x => x 0 = z ∧ IsSumNeZeroPred8 x .univ

open scoped Classical in
def abelianHeightsDef_734 {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => abelianHeightsDef_828 m).filter fun x => ∀ b ∈ P.parts, IsSumNeZeroPred8 x b

def IsPrimeSpectrumCardNcardLePred (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (primeSpectrumDef_54 S a).Finite ∧ ((primeSpectrumDef_54 S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end AbelianHeightsNs166

open AbelianHeightsNs166

def AbelianHeightsStruct96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, IsPrimeSpectrumCardNcardLePred F n η C

def IsCardExistsPred8 : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((sumDef_260 l m).card : ℝ) ≤ C * ((abelianHeightsDef_828 m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def IsAbelianHeightsEqPred480 : Prop := IsAbelianHeightsExistsPred142 → AbelianHeightsStruct96

def IsAbelianHeightsEqPred706 : Prop := IsAbelianHeightsExistsPred142 → IsCardExistsPred8

namespace AbelianHeightsNs166

def PrimeSpectrumStruct30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (MatrixLinearNs1282 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → core_arithmetic_eq_lem_1110 MatrixLinearNs1282 ≤ κ * V →
      IsSumExistsPred108 (primeSpectrumDef_56 (n := n) MatrixLinearNs1282 V κ) B

def IsAbelianHeightsEqPred1050 : Prop := IsAbelianHeightsExistsPred142 → PrimeSpectrumStruct30

def IsCardSumExistsPred12 : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (convexMeasureDef_462 : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, convexMeasureDef_462 x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def IsSumExistsPred18 : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def AbelianHeightsStruct216 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    IsPrimeSpectrumIdealNormIdealExistsPred18 t ≤ 2 * n * logHeightDef_6 t

def PrimeSpectrumStruct38 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, AbelianHeightsNs324 S (x i)) →
      IsPrimeSpectrumIdealNormIdealExistsPred18 (fun i => a i * x i) =
        IsPrimeSpectrumIdealNormIdealExistsPred30 S a + core_arithmetic_eq_lem_1110 (IsPrimeValAbsExistsPred2 S fun i => a i * x i)

def AbsStruct44 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | logHeightDef_6 t ≤ H}.Finite

def PrimeSpectrumAbsStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      core_arithmetic_eq_lem_1110 U ≤ (2 + 1 / β) * V →
      IsSumExistsPred108 {x | x ∈ primeSpectrumDef_54 S a ∧
        V ≤ core_arithmetic_eq_lem_1110 (IsPrimeValAbsExistsPred2 S fun i => a i * x i) ∧
        IsPrimeValAbsExistsPred2 S (fun i => a i * x i) ⊆ U} B

def IsAbelianHeightsEqPred450 : Prop :=
  IsAbelianHeightsExistsPred12 → PrimeSpectrumStruct30 → AbelianHeightsStruct216 → PrimeSpectrumStruct38 → AbsStruct44 → PrimeSpectrumAbsStruct2

def PrimeSpectrumCardNcardStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, IsPrimeSpectrumCardNcardLePred F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ primeSpectrumDef_54 S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ primeSpectrumDef_54 S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def IsAbelianHeightsEqPred140 : Prop :=
  PrimeSpectrumAbsStruct2 → IsCardSumExistsPred12 → IsSumExistsPred18 → PrimeSpectrumCardNcardStruct → AbelianHeightsStruct96

def SumStruct148 : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, IsSumNeZeroPred8 x b

def IsCardSumNeZeroPred6 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def IsCardMemPred2 : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ IsSumNeZeroPred8 x b

def IsCardLePred118 : Prop :=
  ∀ m : ℕ, 0 < m → (abelianHeightsDef_828 m).Nonempty → 2 ^ cardDef_104 m ≤ (abelianHeightsDef_828 m).card

def PrimeSpectrumFinrankCardStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * cardDef_104 m ∧
      ∀ z ∈ abelianHeightsDef_828 m, ∀ w ∈ abelianHeightsDef_828 m, AbelianHeightsNs324 S (φ z / φ w)

def IsCardExistsPred74 : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((abelianHeightsDef_504 k m z).card : ℝ) ≤ C * ((abelianHeightsDef_828 m).card : ℝ) ^ e

def IsAbelianHeightsEqPred132 : Prop := AbelianHeightsStruct96 → IsCardLePred118 → PrimeSpectrumFinrankCardStruct → IsCardExistsPred74

def IsCardExistsPred40 : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((abelianHeightsDef_734 P m).card : ℝ) ≤ C * ((abelianHeightsDef_828 m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def IsAbelianHeightsEqPred570 : Prop := IsCardExistsPred74 → IsCardExistsPred40

def IsAbelianHeightsEqPred634 : Prop :=
  SumStruct148 → IsCardSumNeZeroPred6 → IsCardMemPred2 → IsCardExistsPred40 →
    IsCardExistsPred8

end AbelianHeightsNs166

end Corollaries
