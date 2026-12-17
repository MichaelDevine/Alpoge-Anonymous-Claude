module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

@[expose] public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437

def finsetDef_452 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → auxDef_7772 ι B),
    (AuxNs3712 n c → AuxNs3712 (n + 1) (finsetCardSumDef_6 c)) ∧
    (AuxNs4429 μ c → AuxNs4429 μ (finsetCardSumDef_6 c))

def finsetDef_278 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → auxDef_7772 ι B),
    finsetCardSumDef_6 (finsetCardCoeffDef vertex c) + finsetCardCoeffDef vertex (finsetCardSumDef_6 c) = c

def finsetCoeffDef_2 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → auxDef_7772 ι B),
    AuxNs3712 n c → AuxNs4429 μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    AuxNs3712 (n - 1) (finsetCardCoeffDef (auxDef_11437 i₀) c) ∧
      AuxNs4429 μ (finsetCardCoeffDef (auxDef_11437 i₀) c)

def finsetCardDef_7 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → auxDef_7772 ι B),
    AuxNs3712 n c → AuxNs4429 μ c → finsetCardSumDef_6 c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, AuxNs3712 (n - 1) b ∧ AuxNs4429 μ b ∧ finsetCardSumDef_6 b = c

def auxDef_12530 : Prop :=
  finsetDef_278.{u} → finsetCoeffDef_2.{u} → finsetCardDef_7.{u}

def auxDef_14035 : Prop :=
  finsetDef_125.{u} → finsetDef_452.{u} → finsetDef_136.{u} → finsetDef_57.{u} →
    finsetDef_280.{u} → finsetDef_363.{u} → finsetCardDef_7.{u} → cardDef_22.{u}

end aux_sym_5167.aux_sym_6953.AuxNs41
