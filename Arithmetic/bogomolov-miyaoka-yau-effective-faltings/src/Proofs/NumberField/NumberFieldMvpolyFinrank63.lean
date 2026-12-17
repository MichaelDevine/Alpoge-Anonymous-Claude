module
public import Proofs.NumberField.NumberFieldPlaceMvpoly45

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs333
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def auxDef_1055 (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def auxDef_6344 (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def auxDef_952 (M g : ℕ) : ℕ := auxDef_6344 (M + 1) (auxDef_6344 M g)

def AuxNs3754 : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def AuxNs5583 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def mvpolyAevalDef_2 : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ auxDef_1055 (card ι) g) ∧ ∑ i, h i * f i = 1

def mvpolyAevalDef_79 {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def AuxNs1504 : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, aux_sym_388 g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), aux_sym_388 (auxDef_6344 M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, aux_sym_388 (auxDef_6344 M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (mvpolyAevalDef_79 Y c' ↔ mvpolyAevalDef_79 Y c)

def sumDef_136 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [NumberField F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, aux_sym_388 g (Y i)) →
  mvpolyAevalDef_79 Y (algebraMap F (AlgebraicClosure F) ∘ c) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (y : ι → E), Module.finrank F E ≤ auxDef_6344 M g ^ M ∧ (∀ l, ht (y l) ≤ auxDef_6344 M g ^ 3 * (1 + ∑ j, ht (c j))) ∧
      ∀ i, aeval (Sum.elim (algebraMap F E ∘ c) y) (Y i) = 0

def AuxNs228 : Prop := ∀ (σ γ ι κ κ' : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Fintype κ'] (M g : ℕ)
  (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card γ ≤ M → card ι ≤ M →
  (∀ i, aux_sym_388 g (V i)) → (∀ i, aux_sym_388 g (Y i)) →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), AlgebraicIndependent ℚ t →
    (∀ i, aeval (Sum.elim t c) (V i) = 0) → mvpolyAevalDef_79 Y c) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), (∀ i, aeval (Sum.elim t c) (V i) = 0) →
    aux_sym_6190 (auxDef_952 M g) t ∨ mvpolyAevalDef_79 Y c

def auxDef_4709 : Prop := AuxNs3754 → AuxNs5583 → mvpolyAevalDef_2
def auxDef_5096 : Prop := mvpolyAevalDef_2 → AuxNs1504
def auxDef_4901 : Prop := AuxNs1504 → sumDef_136
def auxDef_4231 : Prop := AuxNs1504 → AuxNs228

end aux_sym_5167.AuxNs333
