import Proofs.Scheme.SchemeGaloisIntermediateFieldDefs
import Proofs.Scheme.SchemeNumberFieldKaehler8
import Proofs.NumberField.NumberFieldPlaceMvpoly104
import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def aux_sym_211 : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def ringHomDef_175 [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, AuxStruct46 O d (B i) (θ i)) ∧
  (∀ W, AuxNs4698 O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), AuxNs6240 O (aux_sym_211 O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → AuxNs6466 O d B θ ch fun i => h i

end

def schemeNumberFieldDerivationDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart2 t U θ → ∃ B θ', AuxStruct46 O d B θ' ∧ (B : Set C.field) = e '' aux_decl_58 U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ aux_decl_58 U, AuxNs5534 y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ aux_decl_58 U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def numberFieldDerivationDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → schemeLocalRingFinsetDef C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), ringHomDef_175 O d B θ ch s

def submoduleLinIndepFinsetDef : Prop := auxDef_10119 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), ringHomDef_175 O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, aux_sym_8954 d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, AuxNs146 O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → AuxNs6466 O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def placeAlgHomFinsetDef_2 : Prop := numberFieldDerivationAlgHomDef_2 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : AuxNs1909 F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ aux_sym_2928 aux_sym_7787 K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.AuxNs243 F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  ringHomDef_175 O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (aux_sym_2928 aux_sym_7787 K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ auxDef_4647 C X (aux_sym_2928 aux_sym_7787 K) l ν m

def placeFinsetSumDef : Prop := aux_sym_3661.ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n) (X : Frame aux_sym_7787 K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ aux_sym_2928 aux_sym_7787 K → (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → P.AuxNs243 F X.x →
    schemeLocalRingFinsetDef C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (aux_sym_2928 aux_sym_7787 K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        auxDef_4647 P X (aux_sym_2928 aux_sym_7787 K) l ν m

end aux_sym_5167.AuxNs6225.Scheme
