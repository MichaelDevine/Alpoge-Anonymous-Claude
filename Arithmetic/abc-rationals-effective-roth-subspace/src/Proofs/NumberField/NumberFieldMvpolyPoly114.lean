import Proofs.NumberField.NumberFieldMvpolyPoly117

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial NumberField _root_.aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
  aux_sym_4781.AuxNs6735
open Fintype (card)

def numberFieldMvpolyAlgHomDef_13 : Prop := AuxNs3157.AuxNs47.intermediateFieldMvpolyAlgHomDef →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => AuxNs3157.AuxNs47.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : aux_sym_5167.V.AuxStruct13 K F),
        AuxNs3157.AuxNs245 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      mvpolyFinsetAevalDef_14 (Finset.univ.map e)
          (fun i => AuxNs3157.AuxNs47.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def numberFieldMvpolyAevalDef_5 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), aux_sym_388 g q → AuxNs3157.AuxNs47.subst c q ≠
      0 →
    aeval t (AuxNs3157.AuxNs47.subst c q) = 0 → mvpolyDef_267 g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def AuxNs4621 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → aux_sym_388 g θ →
      AuxNs4315 g W →
  AuxNs4315 g B → (∀ l, AuxNs4315 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, aux_sym_388 g (num f) ∧ aux_sym_388 g (den f) ∧ aux_sym_416 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    aux_sym_416 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_416 (algebraMap F K ∘ c) x θ) W = 0 →
  aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ c) (x ∘ e) (aux_sym_416 (algebraMap F K ∘ c) x θ) W
      →
  mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_416 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_416 (algebraMap F K ∘ c) x θ) B
      * x l =
    mvpolyPolyEvalDef_8 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_416 (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      AuxNs91 (G^[4] g) 𝓜 (aux_sym_4781.AuxNs6735.aux_decl_31 c) ∧ 𝓜.W = W ∧
      AuxNs6637.auxDef_4822 𝓜 (algebraMap F K ∘ c) (x ∘ e) (aux_sym_416 (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 c) c'' → AuxNs6637.auxDef_4822 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (aux_sym_416 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * aux_sym_416 c'' (v' ∘ co) (den f) = aux_sym_416 c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, aux_sym_416 (algebraMap F K ∘ c) x h = 0 → aux_sym_416 c'' (v' ∘ co) h = 0

def auxDef_3703 : Prop := aux_sym_4781.AuxNs6735.auxDef_8132 → aux_sym_4781.AuxNs6735.mvpolyPolyDef_6 → ∀ a
    G, AuxNs6762 a G →
    AuxNs3634 G → AuxNs4621 G

end aux_sym_4781.aux_sym_9190.aux_sym_2892
