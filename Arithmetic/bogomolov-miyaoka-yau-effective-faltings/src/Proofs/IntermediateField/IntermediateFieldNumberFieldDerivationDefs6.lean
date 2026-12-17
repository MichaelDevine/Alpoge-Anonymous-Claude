module
public import Proofs.NumberField.NumberFieldMvpolyAlgHom19
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace69

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField MvPolynomial Pointwise

structure AuxNs1802 : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : AuxNs70 ρ
  ω : AuxNs3590 ρ
  G : ω.AuxNs4382
  spanning : ω.aux_decl_392
  closed : ω.aux_sym_223
  E : Type
  [aux_le_lem_4503 : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] AuxNs1802.field AuxNs1802.numberField AuxNs1802.aux_le_lem_4503 AuxNs1802.algebra AuxNs1802.closure

def AuxNs53 {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def polyDef_65 (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def auxDef_824 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def algHomDef_112 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace AuxNs1802
variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def aux_sym_47 (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.AuxStruct13 S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.AuxStruct13 S.E →+ S.G.AuxStruct13 K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def derivationDef_128 (D : Derivation S.E K K) (P : S.G.AuxStruct13 K) (a : Fin S.ω.g) : K :=
  S.G.aux_sym_198 S.homogeneous a (D.restrictScalars S.k) P

def AuxNs48 (P : S.G.AuxStruct13 K) : Prop :=
  ∃ o ξ, S.ω.auxDef_5983 o ξ ∧ P.AuxNs346 ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def aux_sym_2671 (P : S.G.AuxStruct13 K) : Set (S.G.AuxStruct13 S.E) := {p | P.AuxNs3351 S.E p}

def aux_sym_9847 (P : S.G.AuxStruct13 K) : AddSubgroup (S.G.AuxStruct13 S.E) := AddAction.stabilizer (S.G.AuxStruct13 S.E) (S.aux_sym_2671 P)

def mvpolyAevalDef_87 (A : Set (S.G.AuxStruct13 S.E)) (δ : S.G.AuxStruct13 K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def auxDef_7163 (P : S.G.AuxStruct13 K) (A : Set (S.G.AuxStruct13 S.E)) : Prop := A ⊆ S.aux_sym_2671 P ∧ S.mvpolyAevalDef_87 A P

def AuxNs5559 (P : S.G.AuxStruct13 K) (δ : S.G.AuxStruct13 L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.derivationDef_128 D δ a = 0

def AuxNs3413 (H₀ H : AddSubgroup (S.G.AuxStruct13 S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ AuxNs53 H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.AuxStruct13 K₀), S.AuxNs48 Z ∧ S.aux_sym_2671 Z = H₀

def AuxNs294 (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.AuxStruct13 S.E) : Prop := ∃ x, p.AuxNs346 x ∧ S.AuxNs294 O x

def AuxNs56 (O : ValuationSubring S.E) (p q : S.G.AuxStruct13 S.E) : Prop :=
  ∃ x y, p.AuxNs346 x ∧ q.AuxNs346 y ∧ S.AuxNs294 O x ∧ ∀ l, O.valuation (x l - y l) < 1

def AuxNs6688 (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.AuxStruct13 S.E) x y, p.AuxNs346 x → q.AuxNs346 y → S.AuxNs294 O x → S.AuxNs294 O y →
      ∃ j, S.AuxNs294 O fun l => aeval (Sum.elim x y) (S.G.law j l)

end AuxNs1802
end AuxNs3019.AuxNs3294
