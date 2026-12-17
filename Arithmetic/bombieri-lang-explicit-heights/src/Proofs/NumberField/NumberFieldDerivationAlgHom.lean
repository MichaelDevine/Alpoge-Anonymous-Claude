module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
open NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs289 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open Fintype (card)

def derivationDef_7 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  aux_sym_7846 D (Function.update τ b f) / aux_sym_7846 D τ

def auxDef_5839 {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def auxDef_12939 : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.AuxStruct302 g c → aux_sym_7846 D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, aux_sym_9536 (G g) E.y f → auxDef_5839 O strict (derivationDef_7 D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → aux_sym_9536 g E.y x → auxDef_5839 O strict (derivationDef_7 D τ b x) x

def AuxNs6476 : Prop := ∀ (E : AuxNs1828) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.AuxStruct302 g c → aux_sym_7846 D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, aux_sym_9536 (G g) E.y f →
    auxDef_5839 O strict (algebraMap E.K _ (derivationDef_7 D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → aux_sym_9536 g E.y x →
      auxDef_5839 O strict (algebraMap E.K _ (derivationDef_7 D τ b x)) (algebraMap E.K _ x)

def AuxNs3001 : Prop := ∀ (E : AuxNs1828) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, aux_sym_9536 g E.y (D a (E.y i))) → (∀ a, aux_sym_9536 g E.y (u a)) →
    aux_sym_9536 (G g) E.y (aux_sym_7846 D u) ∧ aux_sym_9536 (G g) E.y (aux_sym_7846 D u)⁻¹

def AuxNs4010 : Prop := ∀ (E : AuxNs1828) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.AuxStruct302 g c → s ≤ g → (∀ a i, aux_sym_9536 g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ aux_sym_9536 (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : AuxStruct13 E.K F)
  (w : AbsoluteValue F ℝ), auxDef_12161 (G g) E.y z → z.val (aux_sym_7846 D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ aux_sym_9536 (H g) E.y (τ a)) ∧ aux_sym_7846 D τ ≠ 0 ∧
      z.val (aux_sym_7846 D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, aux_sym_9536 (H g) E.y f →
        w (z.val (derivationDef_7 D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (derivationDef_7 D τ b f)) < 1)

def derivationDef_135 : Prop := ∀ (E : AuxNs1828) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.AuxStruct302 g c → s ≤ g →
  (∀ a i, aux_sym_9536 g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ aux_sym_9536 (H g) E.y (τ a)) → aux_sym_7846 D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 E.K F) (w : AbsoluteValue F ℝ), auxDef_12161 (G g) E.y z →
  z.val (aux_sym_7846 D τ) ≠ 0 → (∀ f ∈ gen c, aux_sym_9536 (H g) E.y f → w (z.val (derivationDef_7 D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (derivationDef_7 D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → aux_sym_9536 g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (derivationDef_7 D τ b x)) ≤ aux_decl_754 w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (derivationDef_7 D τ b x)) < 1)

def AuxNs5227 : Prop := ∀ G, auxDef_4300 G → auxDef_12939 G
def auxDef_13612 : Prop := derivationAlgHomDef_37 → ∀ G, auxDef_12939 G → AuxNs6476 G
def auxDef_6089 : Prop := ∀ G, aux_sym_8606 G → AuxNs32.AuxNs263 G → AuxNs3001 G^[4]
def auxDef_6121 : Prop := auxDef_9248 → ∀ G, aux_sym_8606 G → AuxNs32.AuxNs263 G → auxDef_3752 G → AuxNs3001 G^[4] → AuxNs4010 G^[12] G
def auxDef_7464 : Prop := ∀ G, aux_sym_8606 G → AuxNs32.AuxNs263 G → auxDef_3752 G → algHomDef_74 G → AuxNs6476 G →
  AuxNs3001 G^[4] → derivationDef_135 G^[12] G

def AuxNs3659 : Prop := AuxNs5227 → auxDef_13612 → auxDef_6089 → auxDef_6121 → auxDef_7464 → auxDef_10249

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
