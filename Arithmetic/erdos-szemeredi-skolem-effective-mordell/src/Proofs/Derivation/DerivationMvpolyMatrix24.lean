module
public import Proofs.Derivation.DerivationMvpolyPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def derivationLinIndepCardDef_2 (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  auxDef_4738 r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.AuxNs1374 a' X L 6 ∧ 𝒢.AuxNs220 a X L ξ ∧ 𝒢.AuxNs74 X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.aux_sym_8954 X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ aux_sym_7846 v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.aux_sym_6674 u y).row ∧ auxDef_11208 a y (ξ ∘ I) ξ

def derivationMvpolyAlgHomDef_3 (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : AuxNs175 O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, aux_sym_388 b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.aux_sym_7087 D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.aux_sym_7087 (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))

def derivationPrimeDef (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.aux_sym_6674 u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.aux_sym_6674 v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.aux_sym_6674 u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1

def derivationPrimeDef_4 (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.aux_sym_6674 u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.aux_sym_6674 v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.aux_sym_6674 u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ

def derivationMvpolyLinIndepDef_4 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.derivationLinIndepCardDef_2 a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, aux_sym_388 (auxDef_4738 r a) (τ l)) ∧ 𝒢.AuxNs220 (2 * auxDef_4738 r a) X (L + aux_sym_4185 a' 1) f ∧
        LinearIndependent F (𝒢.aux_sym_6674 u f).row ∧ 𝒢.derivationMvpolyAlgHomDef_3 (auxDef_4738 r a) y (ξ ∘ I) ξ v f

def derivationMvpolyLinIndepDef_2 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.derivationLinIndepCardDef_2 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, aux_sym_388 (auxDef_4738 r a) (τ l)) → 𝒢.AuxNs220 (2 * auxDef_4738 r a) X (L + aux_sym_4185 a' 1) f →
    LinearIndependent F (𝒢.aux_sym_6674 u f).row → 𝒢.derivationMvpolyAlgHomDef_3 (auxDef_4738 r a) y (ξ ∘ I) ξ v f →
      𝒢.derivationPrimeDef a' (X ^ size (L + aux_sym_4185 a' 6)) ξ f v u

def derivationMvpolyLinIndepDef_3 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.derivationLinIndepCardDef_2 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, aux_sym_388 (auxDef_4738 r a) (τ l)) → 𝒢.AuxNs220 (2 * auxDef_4738 r a) X (L + aux_sym_4185 a' 1) f →
    LinearIndependent F (𝒢.aux_sym_6674 u f).row → 𝒢.derivationMvpolyAlgHomDef_3 (auxDef_4738 r a) y (ξ ∘ I) ξ v f →
      𝒢.derivationPrimeDef_4 a' ξ f v u

def auxDef_3438 : Prop := AuxNs289.derivationAlgHomDef_37 → derivationMvpolyLogDef → sumDef_148 → derivationMatrixDetDef → auxDef_95 → derivationMvpolyLinIndepDef_4
def auxDef_13960 : Prop := AuxNs289.derivationAlgHomDef_37 → auxDef_5383 → derivationMvpolyLogDef → sumDef_148 → derivationMatrixDetDef →
  cardDef_125 → algHomPrimeDef_3 → derivationMvpolyLinIndepDef_2
def auxDef_11233 : Prop := AuxNs289.derivationAlgHomDef_37 → auxDef_5383 → derivationMvpolyLogDef → sumDef_148 → derivationMatrixDetDef →
  algHomPrimeDef_3 → derivationMvpolyLinIndepDef_3
def auxDef_10082 : Prop := derivationMvpolyLinIndepDef_4 → derivationMvpolyLinIndepDef_2 → derivationMvpolyLinIndepDef_3 → auxDef_12666

end aux_sym_5167.V.AuxNs1303
