module
public import Proofs.WittVector.WittNumberFieldPlace8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735
open MvPolynomial
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def aux_decl_31 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def optionDef_25 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def mvpolyPolyCoeffDef {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → mvpolyPolyEvalDef_14 c x ϑ a = 0 → ∀ k, aux_sym_636 c x (a.coeff k) = 0

def AuxNs145 {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * mvpolyPolyEvalDef_14 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.aux_sym_4184 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, aux_sym_636 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * aux_sym_636 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * aux_sym_636 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.aux_sym_4184 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.aux_sym_4184 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def intermediateFieldDef_27 : Prop := ∀ (X : AuxStruct16) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def intermediateFieldMvpolyPolyDef_4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ mvpolyPolyEvalDef_14 c x ϑ W = 0 ∧
      mvpolyPolyEvalDef_14 c x ϑ (Polynomial.derivative W) ≠ 0 ∧ mvpolyPolyCoeffDef c x ϑ W ∧
      ∀ y : K, ∃ q a, aux_sym_636 c x q ≠ 0 ∧ aux_sym_636 c x q * y = mvpolyPolyEvalDef_14 c x ϑ a

def auxDef_8132 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    AuxNs1139 (aux_decl_31 c) c' → ∀ f, aux_sym_636 c x f = 0 → aux_sym_636 c' x' f = 0

def mvpolyPolyDef_6 : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → mvpolyPolyCoeffDef c x ϑ W →
  mvpolyPolyEvalDef_14 c x ϑ W = 0 → (∀ f, aux_sym_636 c x dl * v f = mvpolyPolyEvalDef_14 c x ϑ (el f)) →
  (∀ f, aux_sym_636 c x f = 0 → aux_sym_636 c' x' f = 0) → IsUnit (aux_sym_636 c' x' dl) → mvpolyPolyEvalDef_14 c' x' Θ W = 0 →
  (∀ f, aux_sym_636 c' x' dl * v' f = mvpolyPolyEvalDef_14 c' x' Θ (el f)) →
    AuxNs1139 (aux_decl_31 (optionDef_25 c x ϑ v)) (optionDef_25 c' x' Θ v')

def auxDef_6305 : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  AuxNs1139 (aux_decl_31 (optionDef_25 c T ϑ v)) (optionDef_25 c' T' Θ v') → AuxNs145 𝓜 e c T ϑ v →
    AuxNs145 𝓜 e c' T' Θ v'

def mvpolyAevalDef_18 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def intermediateFieldMvpolyAevalDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, aux_sym_636 c x P' = q * aeval x P ∧ ∀ i, aux_sym_636 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def mvpolyOptionDef_21 : Prop := ∀ (X : AuxStruct16) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    aux_sym_7846 X.D η ≠ 0 → aux_sym_7846 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      aux_sym_636 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      aux_sym_636 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      aux_sym_636 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      aux_sym_7846 X.D η' * η' i₀ * aux_sym_636 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(aux_sym_7846 X.D η * η i₀ * aux_sym_636 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def matrixDetDef_24 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def AuxNs4274 : Prop := ∀ (X : AuxStruct16), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ aux_sym_7846 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, aux_sym_7846 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def auxDef_520 : Prop := ∀ (X : AuxStruct16), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : AuxNs400 γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), mvpolyPolyIdealDef_4 𝓜 (aux_decl_31 c) ∧ mvpolyPolyIdealDef_6 𝓜 (aux_decl_31 c) ∧
        aux_sym_636 c X.T 𝓜.dl ≠ 0 ∧ mvpolyPolyEvalDef_14 c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, aux_sym_636 c X.T 𝓜.dl * v f = mvpolyPolyEvalDef_14 c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.aux_sym_4184 β') * aux_sym_7846 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def auxDef_9566 : Prop := mvpolyAevalDef_18 → intermediateFieldMvpolyAevalDef_2 → mvpolyOptionDef_21

def auxDef_675 : Prop := matrixDetDef_24 → AuxNs4274

def AuxNs691 : Prop := intermediateFieldDef_27 → intermediateFieldMvpolyPolyDef_4 → auxDef_8132 → mvpolyPolyDef_6 →
  auxDef_6305 → mvpolyOptionDef_21 → AuxNs4274 → auxDef_520

def auxDef_395 : Prop := auxDef_520 → auxDef_4313

theorem aux_lem_3923 (finite : intermediateFieldDef_27) (generator : intermediateFieldMvpolyPolyDef_4) (free : auxDef_8132)
    (cover : mvpolyPolyDef_6) (identities : auxDef_6305) (separable : mvpolyAevalDef_18)
    (integral : intermediateFieldMvpolyAevalDef_2) (aux_sym_900 : matrixDetDef_24) (exchange : auxDef_9566) (tree : auxDef_675)
    (model : AuxNs691) (gate : auxDef_395) : auxDef_4313 :=
  gate (model finite generator free cover identities (exchange separable integral) (tree aux_sym_900))

end aux_sym_5167.V.AuxNs6735
