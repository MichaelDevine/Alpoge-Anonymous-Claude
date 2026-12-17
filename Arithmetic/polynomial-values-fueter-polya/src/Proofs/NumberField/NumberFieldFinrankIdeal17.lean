module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation15
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Height IsDedekindDomain Real Module aux_sym_4157 AuxNs4048

namespace AuxNs1947

section AuxNs4657

variable {F : Type} [Field F] [NumberField F]

def AuxNs3809 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def aux_sym_739 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def finsetSumDef_122 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, AuxNs3809 S (x i)) ∧ ∑ i, a i * x i = 1 ∧ finsetSumDef_78 fun i => a i * x i}

open scoped Classical in
def auxDef_10676 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def auxDef_7581 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def finsetSumDef_127 {n : ℕ} (aux_sym_4990 : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, AuxNs3809 aux_sym_4990 (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ numberFieldFinrankDef_90 t ∧ numberFieldFinrankDef_90 t ≤ κ * V}

end AuxNs4657

def sumDef_191 {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def normFinsetDef (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def finsetSumDef_38 {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def auxDef_9624 {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def finsetSumDef_57 (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => normFinsetDef m).filter fun x => ∑ j, x j = 0 ∧ ¬ auxDef_9624 x

def cardDef_139 (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def finsetDef_257 (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => normFinsetDef m).filter fun x => x 0 = z ∧ finsetSumDef_38 x .univ

open scoped Classical in
def finsetDef_395 {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => normFinsetDef m).filter fun x => ∀ b ∈ P.parts, finsetSumDef_38 x b

def numberFieldFinsetCardDef_12 (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (finsetSumDef_122 S a).Finite ∧ ((finsetSumDef_122 S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end AuxNs1947

open AuxNs1947

def numberFieldDef_74 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, numberFieldFinsetCardDef_12 F n η C

def cardDef_8 : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((finsetSumDef_57 l m).card : ℝ) ≤ C * ((normFinsetDef m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def auxDef_5579 : Prop := auxDef_7018 → numberFieldDef_74

def auxDef_8239 : Prop := auxDef_7018 → cardDef_8

namespace AuxNs1947

def numberFieldFinsetDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (aux_sym_4990 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → aux_sym_739 aux_sym_4990 ≤ κ * V →
      sumDef_191 (finsetSumDef_127 (n := n) aux_sym_4990 V κ) B

def auxDef_12733 : Prop := auxDef_7018 → numberFieldFinsetDef_10

def finsetCardSumDef_18 : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (aux_sym_5829 : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, aux_sym_5829 x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def finsetSumDef_9 : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def numberFieldDef_199 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    aux_decl_614 t ≤ 2 * n * numberFieldFinrankDef_90 t

def numberFieldFinsetDef_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, AuxNs3809 S (x i)) →
      aux_decl_614 (fun i => a i * x i) =
        auxDef_7581 S a + aux_sym_739 (auxDef_10676 S fun i => a i * x i)

def numberFieldDef_85 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | numberFieldFinrankDef_90 t ≤ H}.Finite

def numberFieldFinsetDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      aux_sym_739 U ≤ (2 + 1 / β) * V →
      sumDef_191 {x | x ∈ finsetSumDef_122 S a ∧
        V ≤ aux_sym_739 (auxDef_10676 S fun i => a i * x i) ∧
        auxDef_10676 S (fun i => a i * x i) ⊆ U} B

def auxDef_5318 : Prop :=
  auxDef_990 → numberFieldFinsetDef_10 → numberFieldDef_199 → numberFieldFinsetDef_14 → numberFieldDef_85 → numberFieldFinsetDef_5

def numberFieldFinsetCardDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, numberFieldFinsetCardDef_12 F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ finsetSumDef_122 S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ finsetSumDef_122 S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def auxDef_1732 : Prop :=
  numberFieldFinsetDef_5 → finsetCardSumDef_18 → finsetSumDef_9 → numberFieldFinsetCardDef_5 → numberFieldDef_74

def finsetSumDef_138 : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, finsetSumDef_38 x b

def normFinsetCardDef_2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def normFinsetCardDef : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ finsetSumDef_38 x b

def cardDef_130 : Prop :=
  ∀ m : ℕ, 0 < m → (normFinsetDef m).Nonempty → 2 ^ cardDef_139 m ≤ (normFinsetDef m).card

def numberFieldFinrankRingHomDef_40 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * cardDef_139 m ∧
      ∀ z ∈ normFinsetDef m, ∀ w ∈ normFinsetDef m, AuxNs3809 S (φ z / φ w)

def cardDef_72 : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((finsetDef_257 k m z).card : ℝ) ≤ C * ((normFinsetDef m).card : ℝ) ^ e

def auxDef_1653 : Prop := numberFieldDef_74 → cardDef_130 → numberFieldFinrankRingHomDef_40 → cardDef_72

def finsetCardDef_21 : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((finsetDef_395 P m).card : ℝ) ≤ C * ((normFinsetDef m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def auxDef_6707 : Prop := cardDef_72 → finsetCardDef_21

def auxDef_7345 : Prop :=
  finsetSumDef_138 → normFinsetCardDef_2 → normFinsetCardDef → finsetCardDef_21 →
    cardDef_8

end AuxNs1947

end AuxNs3019
