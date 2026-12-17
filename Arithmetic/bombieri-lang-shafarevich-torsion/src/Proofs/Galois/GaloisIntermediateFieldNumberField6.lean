module
public import Proofs.NumberField.NumberFieldFinrankPrime
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace AuxNs5023.AuxNs1361
open NumberField Module IsDedekindDomain

open Classical in
def numberFieldAlgHomMultisetDef (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def auxDef_13038 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def numberFieldDef_184 {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def AuxNs3995 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def AuxNs2566 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, auxDef_13038 w σ ∧ numberFieldAlgHomMultisetDef K σ ≠ 0

def AuxNs4824 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → auxDef_13038 w σ →
    (p : ℤ) ^ numberFieldAlgHomMultisetDef K σ ∣ discr K

def primeDef_108 : Prop := ∀ (K : SubfieldsInternal) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def AuxNs3424 : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    numberFieldDef_184 m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def AuxNs1854 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def AuxNs5796 : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ numberFieldDef_184 m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def AuxNs6271 : Prop := AuxNs3995 → AuxNs5536 → finrankPrimeDef_2
def AuxNs6514 : Prop := finrankPrimeDef_2 → finrankDef_65 ∧ AuxNs3583
def AuxNs607 : Prop := AuxNs2566 → AuxNs4824 → primeDef_108
def AuxNs6386 : Prop := primeDef_108 → finrankPrimeDef_2 → finrankDef_37
def AuxNs626 : Prop := AuxNs3424 → AuxNs1854 → finrankPrimeDef_2 → AuxNs5796
def AuxNs806 : Prop := AuxNs5796 → numberFieldFinrankCardDef_5

theorem aux_lem_28438 (core : AuxNs5536) (dvd : AuxNs3995) (aux_sym_8187 : AuxNs2566) (le : AuxNs4824) (root : AuxNs3424)
    (roots : AuxNs1854) (aux_sym_6812 : AuxNs6271) (multiplicity : AuxNs6514) (index : AuxNs607)
    (h_step_29756 : AuxNs6386) (classes : AuxNs626) (torsion : AuxNs806) :
    finrankPrimeDef_2 ∧ finrankDef_65 ∧ AuxNs3583 ∧ finrankDef_37 ∧ numberFieldFinrankCardDef_5 :=
  have h := aux_sym_6812 dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, h_step_29756 (index aux_sym_8187 le) h, torsion (classes root roots h)⟩

end AuxNs5023.AuxNs1361
