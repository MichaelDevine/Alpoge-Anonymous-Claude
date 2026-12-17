import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.NumberField.NumberFieldPlaceMvpoly120
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly140

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial NumberField _root_.aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def AuxNs4380 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, aux_sym_388 g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, aux_sym_388 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def AuxNs5243 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, aux_sym_388 g (ρ i)) → aux_sym_388 g h → mvpolyFinsetAevalDef_14 T
      (fun i => AuxNs3157.AuxNs47.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, aux_sym_388 (G g) P ∧ AuxNs3157.AuxNs47.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (AuxNs3157.AuxNs47.subst p h)) fun t => x t)
          (AuxNs3157.AuxNs47.subst p P) = 0

def auxDef_13261 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def numberFieldCardDef {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def AuxNs321 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, aux_sym_388 g (ρ i)) → mvpolyFinsetAevalDef_14 (Finset.univ.map e)
      (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      numberFieldCardDef c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ aux_sym_388 (G g) θ ∧ AuxNs4315 (G g) W ∧
          AuxNs4315 (G g) B ∧
      (∀ l, AuxNs4315 (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := aux_sym_416 c'' x θ
      mvpolyPolyEvalDef_8 c'' (x ∘ e) ϑ W = 0 ∧ aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef c'' (x ∘ e) ϑ W ∧
          mvpolyPolyEvalDef_8 c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, mvpolyPolyEvalDef_8 c'' (x ∘ e) ϑ B * x l = mvpolyPolyEvalDef_8 c'' (x ∘ e) ϑ (A l)

def AuxNs3634 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → AuxNs4315 g W → AuxNs4315 g b →
      mvpolyPolyEvalDef_8 c t ϑ W = 0 →
  aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef c t ϑ W → mvpolyPolyEvalDef_8 c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), aux_sym_388 (G g) q ∧
        AuxNs4315 (G g) b' ∧ aux_sym_416 c t q ≠ 0 ∧ aux_sym_416 c t q =
            mvpolyPolyEvalDef_8 c t ϑ b' * mvpolyPolyEvalDef_8 c t ϑ b

def numberFieldMvpolyFinsetDef_5 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
  mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, aux_sym_388 g (num f) ∧ aux_sym_388 g (den f) ∧ aux_sym_416 c x (num f) ≠ 0 ∧ aux_sym_416 c x
      (den f) ≠ 0) →
    mvpolyDef_267 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : aux_sym_8528.AuxNs6735 γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), numberFieldCardDef c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      AuxNs91 (G g) 𝓜 (aux_sym_4781.AuxNs6735.aux_decl_31 c') ∧ AuxNs6637.auxDef_4822 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 c') c'' → AuxNs6637.auxDef_4822 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (aux_sym_416 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * aux_sym_416 (c'' ∘ j) (v' ∘ co) (den f) = aux_sym_416 (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, aux_sym_388 g h → aux_sym_416 c x h = 0 → aux_sym_416 (c'' ∘ j) (v' ∘ co) h = 0

def auxDef_6250 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs4380 G → AuxNs5243 a G'
def auxDef_11090 : Prop := ∀ a G G', AuxNs57 a G G' → aux_sym_5167.V.aux_sym_7037.AuxNs5666.AuxNs1919 G →
    aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G →
    auxDef_13261 a G'
def AuxNs1966 : Prop := ∀ a G G', AuxNs57 a G G' → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G →
    AuxNs5243 a G →
    auxDef_13261 a G → AuxNs321 a G'
def auxDef_6690 : Prop := AuxNs3157.AuxNs47.intermediateFieldMvpolyAlgHomDef → aux_sym_4781.AuxNs6735.auxDef_8132 →
    aux_sym_4781.AuxNs6735.mvpolyPolyDef_6 → ∀ a G G',
  AuxNs57 a G G' → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G → AuxNs5243 a G → AuxNs321 a G →
      AuxNs3634 G →
      numberFieldMvpolyFinsetDef_5 a G'

end aux_sym_4781.aux_sym_9190.AuxNs896
