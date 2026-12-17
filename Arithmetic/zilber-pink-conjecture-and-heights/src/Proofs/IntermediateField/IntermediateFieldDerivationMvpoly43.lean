import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly26
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open MvPolynomial

def ringHomDef_13 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : aux_sym_4464 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ AuxNs400 S X (X ^ C) T ξ ev N
def mvpolyRingHomAevalDef_8 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : aux_sym_4464 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ AuxNs400 S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, aux_sym_4958 Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def derivationMvpolyFinsetDef_2 : Prop := ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → aux_sym_4240 T u X (2 ^ X) → aux_sym_377 T u ≤ X →
    aux_sym_4958 q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    aux_sym_4240 T (aux_sym_3635 T u ^ (2 * Λ.card) * aux_sym_687 δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def intermediateFieldMvpolyFinrankDef_3 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (aux_sym_2706 : IntermediateField (AuxNs187 T) L) (B : Finset (aux_sym_2706 →ₐ[AuxNs187 T] L)),
    aux_sym_2706 = IntermediateField.adjoin (AuxNs187 T) (Set.range x) → Module.finrank (AuxNs187 T) aux_sym_2706 = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, aux_sym_4240 T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    AuxNs163 T aux_sym_2706 (T 0 * aeval T J) → Over (aux_sym_1037 T) (X 0) O → aux_sym_305 O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : aux_sym_2706, ψ ≠ 0 ∧ aux_sym_4240 T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end aux_sym_9078.aux_sym_3096
