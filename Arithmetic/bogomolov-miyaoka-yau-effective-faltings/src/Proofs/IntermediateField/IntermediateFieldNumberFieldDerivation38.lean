module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs3151

def AuxNs1802.mvpolyIdealAevalDef_7 (S : AuxNs1802) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.AuxStruct13 S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def derivationMvpolyAevalDef_3 : Prop :=
  ∀ (S : AuxNs1802), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.intermediateFieldMvpolyAevalDef o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    AuxNs70 ρ₁ → S.mvpolyIdealAevalDef_7 ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      AuxNs332 ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def intermediateFieldNumberFieldMvpolyDef_14 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    aux_sym_6190 g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → aux_decl_970 p ≤ g → AuxNs302 (G g) θ (C (N : k) * p)

def intermediateFieldMvpolyOptionDef : Prop :=
  ∀ (S : AuxNs1802), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.intermediateFieldMvpolyAevalDef o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → aux_sym_6190 g (fun _ : Unit => θ) → m + n + S.r ≤ g → AuxNs70 ρ₁ →
    S.mvpolyIdealAevalDef_7 ρ₁ → (∀ i, AuxNs302 g θ (ρ₁ i)) → (∀ j l, ∃ q, aux_sym_388 g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.AuxStruct13 S.E) x y, P.AuxNs346 x → Q.AuxNs346 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).AuxNs346 fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : AuxNs3590 ρ₁) (G₁ : ω₁.AuxNs4382) (e : S.G.AuxStruct13 S.E ≃+ G₁.AuxStruct13 S.E), ω₁.aux_decl_392 ∧ ω₁.aux_sym_223 ∧
      (∀ b, ω₁.Λ b = ∅) ∧ AuxNs4373 (G g) θ ρ₁ ω₁ ∧ G₁.mvpolyOptionAevalDef_20 g θ ∧ ω₁.intermediateFieldMvpolyAevalDef o ζ ∧
      ∀ P x, (e P).AuxNs346 x ↔ P.AuxNs346 x

def AuxNs6821 : Prop := AuxNs2887 → numberFieldMvpolyDef_15 → derivationMvpolyAevalDef_3
def AuxNs6323 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs210 G → intermediateFieldNumberFieldMvpolyDef_14 G'
def AuxNs1304 : Prop := numberFieldMvpolyDef_15 → derivationMvpolyAevalDef_3 → ∀ G G', AuxNs156 1 G G' → AuxNs210 G → AuxNs1449 G →
  intermediateFieldNumberFieldMvpolyDef_14 G → intermediateFieldMvpolyOptionDef G'

end AuxNs3019.AuxNs3294
