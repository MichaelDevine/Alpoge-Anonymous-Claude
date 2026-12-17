import Proofs.Scheme.SchemeNumberFieldKaehler3
import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open Module AuxNs6291 AuxNs5946 AuxNs2369 Scheme IsLocalRing

set_option linter.unusedVariables false

def AuxNs203 {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def aux_sym_5890 : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), IsDualising2 δ → auxDef_4549 δ → AuxNs203 (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def AuxNs3584 (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure aux_decl_355 : Prop where
  patch : ∀ i, AuxStruct46 O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.AuxNs4698 O W → ∃ i, (B i : Set K) ⊆ W
  aux_sym_1508 : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring aux_sym_7787), AuxNs203 (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), AuxNs2369.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  aux_sym_6206 : ∀ i j, AuxNs3584 (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  aux_sym_7363 : ∀ W : ValuationSubring K, Scheme.AuxNs4698 O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ AuxNs3584 (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def auxDef_13546 (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F aux_sym_7787] [Algebra K₀ K]
    [Algebra aux_sym_7787 K] (_ : Frame aux_sym_7787 K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring aux_sym_7787),
    (O →+* Q) → Prop) : Prop := numberFieldDerivationAlgHomDef_2 fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring aux_sym_7787) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F aux_sym_7787 a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : aux_sym_7787) = algebraMap F aux_sym_7787 a) → p X d O Q ι

def aux_sym_5497 : Prop := auxDef_13546 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, AuxStruct46 O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : aux_sym_9762 aux_sym_7787 K) (π : B →+* Q),
    ∀ b : B, P.aux_decl_218 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra aux_sym_7787 K] (B : Set K₀)
    (Q : ValuationSubring aux_sym_7787) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap aux_sym_7787 K '' Q)

def AuxStruct286 : Prop := auxDef_13546 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, AuxStruct46 O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.AuxNs4698 O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : aux_sym_9762 aux_sym_7787 K, (∀ b ∈ B, P.aux_decl_218 0 (algebraMap K₀ K b)) → P.aux_decl_218 0 h) → ∃ (κ : aux_sym_7787)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap aux_sym_7787 K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap aux_sym_7787 K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap aux_sym_7787 K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : aux_sym_7787) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := auxDef_13546 fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  aux_decl_355 O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), AuxNs146 O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def auxDef_4096 : Prop := aux_sym_5890
def auxDef_13868 : Prop := AuxStruct70 → AuxNs2638 → aux_sym_5497
def auxDef_3791 : Prop := AuxStruct70 → AuxNs2638 → AuxStruct286
def auxDef_3559 : Prop := AuxStruct70 → AuxNs2638 → aux_sym_5497 → AuxStruct286 → Core

end aux_sym_5167.AuxNs6225.AuxNs99
