import Proofs.WittVector.WittNumberFieldPlaceDefs7
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation88
import Proofs.NumberField.NumberFieldMvpolyPoly122

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs272 aux_sym_5167.V.AuxNs6735
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def AuxNs4380 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
    (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, aux_sym_388 g (A m l)) →
      (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, aux_sym_388 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0

def AuxNs5243 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, aux_sym_388 g (ρ i)) → aux_sym_388 g h → mvpolyFinsetAevalDef_14 T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, aux_sym_388 (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0

def auxDef_13261 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P →
      (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def numberFieldCardDef {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def AuxNs321 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, aux_sym_388 g (ρ i)) → mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
      AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      numberFieldCardDef c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ aux_sym_388 (G g) θ ∧ AuxNs4315 (G g) W ∧
          AuxNs4315 (G g) B ∧
      (∀ l, AuxNs4315 (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := aux_sym_636 c'' x θ
      mvpolyPolyEvalDef_14 c'' (x ∘ e) ϑ W = 0 ∧ mvpolyPolyCoeffDef c'' (x ∘ e) ϑ W ∧ mvpolyPolyEvalDef_14 c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, mvpolyPolyEvalDef_14 c'' (x ∘ e) ϑ B * x l = mvpolyPolyEvalDef_14 c'' (x ∘ e) ϑ (A l)

def AuxNs3634 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → AuxNs4315 g W → AuxNs4315 g b →
      mvpolyPolyEvalDef_14 c t ϑ W = 0 →
  mvpolyPolyCoeffDef c t ϑ W → mvpolyPolyEvalDef_14 c t ϑ b ≠ 0 →
      ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    aux_sym_388 (G g) q ∧ AuxNs4315 (G g) b' ∧ aux_sym_636 c t q ≠ 0 ∧ aux_sym_636 c t q =
        mvpolyPolyEvalDef_14 c t ϑ b' * mvpolyPolyEvalDef_14 c t ϑ b

def numberFieldMvpolyFinsetDef_5 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
  mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, aux_sym_388 g (num f) ∧ aux_sym_388 g (den f) ∧ aux_sym_636 c x (num f) ≠ 0 ∧ aux_sym_636 c x (den f) ≠ 0) →
    mvpolyDef_257 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : AuxNs400 γ' s Φ Unit) (c' : γ' → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), numberFieldCardDef c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      AuxNs91 (G g) 𝓜 (aux_decl_31 c') ∧ aux_decl_954 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          AuxNs1139 (aux_decl_31 c') c'' →
        aux_decl_954 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (aux_sym_636 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * aux_sym_636 (c'' ∘ j) (v' ∘ co) (den f) = aux_sym_636 (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, aux_sym_388 g h → aux_sym_636 c x h = 0 → aux_sym_636 (c'' ∘ j) (v' ∘ co) h = 0

def auxDef_6250 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs4380 G → AuxNs5243 a G'
def auxDef_11090 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs5666.AuxNs1919 G → numberFieldSumDef_3 G →
    auxDef_13261 a G'
def AuxNs1966 : Prop := ∀ a G G', AuxNs57 a G G' → numberFieldSumDef_3 G → AuxNs5243 a G →
    auxDef_13261 a G → AuxNs321 a G'
def auxDef_6690 : Prop := intermediateFieldMvpolyAlgHomDef → auxDef_8132 → mvpolyPolyDef_6 → ∀ a G G',
    AuxNs57 a G G' → numberFieldSumDef_3 G →
  AuxNs5243 a G → AuxNs321 a G → AuxNs3634 G → numberFieldMvpolyFinsetDef_5 a G'

end aux_sym_5167.V.AuxNs391
