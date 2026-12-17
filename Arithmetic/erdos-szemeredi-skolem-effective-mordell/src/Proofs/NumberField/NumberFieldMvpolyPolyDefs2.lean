module
public import Proofs.WittVector.WittMvpolyPoly38
public import Proofs.Derivation.DerivationRingHomZmod
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

structure aux_sym_3661 (𝒞 : Cone) (g : ℕ) where
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  D : (Fin g → E) → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  R : 𝒞.θ → E → E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  U : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ

attribute [instance] aux_sym_3661.fintype aux_sym_3661.decEq

def aux_decl_970 {σ F : Type} [Field F] [NumberField F] (ψ : MvPolynomial σ F) : ℝ :=
  logHeight fun m : ψ.support => ψ.coeff m

def aux_sym_368 {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} (H : E → Fin g → F) (D : ℕ) (A : ℝ) : Prop :=
  ∀ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 → Ψ.IsHomogeneous D → A ≤ aux_decl_970
    (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ : MvPolynomial (Fin (4 * g ^ 4) × E) F)

def aux_sym_3533 {θ τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] (y : θ → F) (v : τ → θ → F) (I : Option τ → θ) : F :=
  (Matrix.of fun s t : Option τ => s.elim y v (I t)).det

def aux_sym_4365 {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) (row : Fin k → E) : F :=
  (Matrix.of fun i j => N (row i) (col j)).det

def mvpolyIdealAlgHomDef_11 (p : ℕ) {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S)
    (δ : MvPolynomial ι ℤ → S) : Prop :=
  AuxNs60.AuxNs1965 p (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom 1 δ ∧ ∀ G ∈ I, δ G = 0

namespace aux_sym_3661
variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {S : Type} [CommRing S]

def aevalDef (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop := (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit (aeval x (𝓗.U α))

variable (𝒞) in
def AuxNs410 (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop := ∀ G ∈ 𝒞.I, ∑ l, v l * aeval x (pderiv l G) = 0

def aux_sym_71 (x : 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ) (v : 𝒞.θ ⊕ 𝒞.η → S) (e e' : 𝓗.E) : S :=
  ∑ c, aeval x (𝓗.R a e e' c) * v (.inl c)

def aux_sym_167 (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ : Fin g → 𝓗.E) (e : 𝓗.E) (j : Fin g) : S :=
  aeval x (𝓗.D (Function.update E₀ j e))

structure AuxNs302 (s : ℕ) : Prop where
  aux_sym_9480 : card (𝒞.θ ⊕ 𝒞.η) + card 𝒞.Φ + card 𝓗.E + g + 𝒞.k₁ ≤ s
  aux_sym_4531 : (∀ f, aux_sym_388 s (𝒞.W f)) ∧ (∀ E, aux_sym_388 s (𝓗.D E)) ∧ (∀ a e e' c, aux_sym_388 s (𝓗.R a e e' c)) ∧
    ∀ α, aux_sym_388 s (𝓗.U α)
  generated : AuxNs2876.AuxNs5196 s 𝒞.I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ AuxNs4315 s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I

def AuxNs263 : Prop := ∀ (F : Type) [Field F] [CharZero F] (x : 𝒞.θ ⊕ 𝒞.η → F), 𝓗.aevalDef x →
  (∀ E₀ E, aeval x (𝓗.D E₀) ^ g * aeval x (𝓗.D E) =
    aeval x (𝓗.D E₀) * (Matrix.of fun i j => 𝓗.aux_sym_167 x E₀ (E i) j).det) ∧
  (∀ E₀ i j, i ≠ j → 𝓗.aux_sym_167 x E₀ (E₀ i) j = 0) ∧ (∀ a e e', 𝓗.aux_sym_71 x a x e e' = 0) ∧
  ∀ v, AuxNs410 𝒞 x v → ∀ a e e', 𝓗.aux_sym_71 x a v e e' = 𝓗.aux_sym_71 x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.aux_sym_71 x a v e e' = x (.inl a) ^ 2 * 𝓗.aux_sym_71 x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.aux_sym_71 x a v e e' = ∑ j, 𝓗.aux_sym_167 x E₀ e j * 𝓗.aux_sym_71 x a v (E₀ j) e'

structure AuxNs1227 (k : Type) [Field k] where
  Label : Type
  const : Label → 𝒞.Φ → 𝓗.E → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k
  lin : Label → 𝒞.Φ → 𝓗.E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k

variable {𝓗} {k : Type} [Field k] (P : 𝓗.AuxNs1227 k) [Algebra k S]

def AuxNs1227.aux_sym_42 (x : 𝒞.θ ⊕ 𝒞.η → S) (ξ : 𝒞.θ → S) (l : P.Label) (f : 𝒞.Φ) (e : 𝓗.E) : S :=
  aeval x (P.const l f e) + ∑ c, aeval x (P.lin l f e c) * ξ c

structure AuxNs1227.AevalSumStruct (p : ℕ) (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop where
  euler : ∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0
  cross : ∀ δ, mvpolyIdealAlgHomDef_11 p 𝒞.I x δ → ∀ l f f' e, aeval x (𝒞.W f') ^ p * P.aux_sym_42 x (fun c => δ (X (.inl c))) l f e =
    aeval x (𝒞.W f) ^ p * P.aux_sym_42 x (fun c => δ (X (.inl c))) l f' e
  cramer : ∀ ξ l f e E₀, aeval x (𝓗.D E₀) ^ p * P.aux_sym_42 x ξ l f e =
    ∑ j, 𝓗.aux_sym_167 x E₀ e j ^ p * P.aux_sym_42 x ξ l f (E₀ j)
  flat : ∀ v, AuxNs410 𝒞 x v → ∀ a f E₀, IsUnit (x (.inl a) * aeval x (𝒞.W f * 𝓗.D E₀)) → ∀ z : 𝓗.E → S,
    (∀ e', ∑ e, z e * 𝓗.aux_sym_71 x a v e e' = 0) → ∀ l, ∑ e, ∑ c, z e ^ p * aeval x (P.lin l f e c) * v (.inl c) ^ p = 0

variable (𝓗)

def AuxNs4590 (b p₀ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∃ P : 𝓗.AuxNs1227 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * 𝒞.k₁ + b)) ∧
  (∀ (S : Type) [CommRing S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.aevalDef x → P.AevalSumStruct p x) ∧
  ∀ x : 𝒞.θ ⊕ 𝒞.η → aux_sym_4249.aux_sym_1256.aux_sym_7932 p, 𝓗.aevalDef x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
    LinearIndependent (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) fun j l => P.aux_sym_42 x ξ l f (E₀ j)

structure aux_sym_8606 (N s : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) : Prop where
  degree : finrank ℚ L' ≤ s
  base : ∀ a, x (.inl a) = algebraMap L L' (y a)
  one : y a₀ = 1
  isOpen : 𝓗.aevalDef x
  ne_zero : aeval x (𝓗.D E₀) ≠ 0 ∧ ∃ f, aeval x (𝒞.W f) ≠ 0
  injective : ∀ v, AuxNs410 𝒞 x v → v (.inl a₀) = 0 → (∀ e e', 𝓗.aux_sym_71 x a₀ v e e' = 0) → ∀ c, v (.inl c) = 0
  frames : (𝒞.k₁ - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤ logHeight (fun f => aeval x (𝒞.W f)) + s * finrank ℚ L'
  aux_sym_7300 : (g + 2 - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    logHeight (fun E => aeval x (𝓗.D E)) + s * finrank ℚ L'
  positive : ∀ D ≤ 2 * g ^ 3,
    aux_sym_368 (𝓗.aux_sym_167 x E₀) D ((D - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) - s * finrank ℚ L')
  aux_sym_7777 : logHeight (fun q : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)) ≤
    3 * logHeight (x ∘ .inl) + s * finrank ℚ L'
  discriminant : Real.log |(discr L' : ℝ)| ≤ s * (Real.log |(discr L : ℝ)| + logHeight y + 1)

end aux_sym_3661
end aux_sym_5167.aux_sym_6953.AuxNs6656
