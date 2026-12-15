module
public import Proofs.WittSubspace.VAbelianHeights36

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def primePrimeDef {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def mvpolyPolyDef_278 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMvpolyPolyPropPred4 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → mvpolyPolyDef_1352 c x ϑ a = 0 → ∀ k, abelianHeightsDef_36 c x (a.coeff k) = 0

def ArtinGaloisHelpersNs {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.absDef_232 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, abelianHeightsDef_36 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * abelianHeightsDef_36 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * abelianHeightsDef_36 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.absDef_232 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.absDef_232 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def IsArtinGaloisEqPred900 : Prop := ∀ (X : PolynomialRingsNs44) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def MvpolyPolyDerivStruct28 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ mvpolyPolyDef_1352 c x ϑ W = 0 ∧
      mvpolyPolyDef_1352 c x ϑ (Polynomial.derivative W) ≠ 0 ∧ IsMvpolyPolyPropPred4 c x ϑ W ∧
      ∀ y : K, ∃ q a, abelianHeightsDef_36 c x q ≠ 0 ∧ abelianHeightsDef_36 c x q * y = mvpolyPolyDef_1352 c x ϑ a

def ArtinGaloisStruct378 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    MatrixLinearNs402 (primePrimeDef c) c' → ∀ f, abelianHeightsDef_36 c x f = 0 → abelianHeightsDef_36 c' x' f = 0

def IsMvpolyPolyEqZeroPred8 : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → IsMvpolyPolyPropPred4 c x ϑ W →
  mvpolyPolyDef_1352 c x ϑ W = 0 → (∀ f, abelianHeightsDef_36 c x dl * v f = mvpolyPolyDef_1352 c x ϑ (el f)) →
  (∀ f, abelianHeightsDef_36 c x f = 0 → abelianHeightsDef_36 c' x' f = 0) → IsUnit (abelianHeightsDef_36 c' x' dl) → mvpolyPolyDef_1352 c' x' Θ W = 0 →
  (∀ f, abelianHeightsDef_36 c' x' dl * v' f = mvpolyPolyDef_1352 c' x' Θ (el f)) →
    MatrixLinearNs402 (primePrimeDef (mvpolyPolyDef_278 c x ϑ v)) (mvpolyPolyDef_278 c' x' Θ v')

def IsArtinGaloisEqPred1004 : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  MatrixLinearNs402 (primePrimeDef (mvpolyPolyDef_278 c T ϑ v)) (mvpolyPolyDef_278 c' T' Θ v') → ArtinGaloisHelpersNs 𝓜 e c T ϑ v →
    ArtinGaloisHelpersNs 𝓜 e c' T' Θ v'

def MvpolyPolyDerivStruct8 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def MvpolyPolyDerivStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, abelianHeightsDef_36 c x P' = q * aeval x P ∧ ∀ i, abelianHeightsDef_36 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def IsDetDerivNatDegExistsPred : Prop := ∀ (X : PolynomialRingsNs44) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    abelianHeightsDef_608 X.D η ≠ 0 → abelianHeightsDef_608 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      abelianHeightsDef_608 X.D η' * η' i₀ * abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(abelianHeightsDef_608 X.D η * η i₀ * abelianHeightsDef_36 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def MatrixDetStruct20 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def WittSubspaceNs724 : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ abelianHeightsDef_608 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, abelianHeightsDef_608 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def IsConvexMeasureExistsPred10 : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ArtinGaloisNs80 γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), PolyDerivProdStruct 𝓜 (primePrimeDef c) ∧ IsPolyDerivMvpolyExistsPred 𝓜 (primePrimeDef c) ∧
        abelianHeightsDef_36 c X.T 𝓜.dl ≠ 0 ∧ mvpolyPolyDef_1352 c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, abelianHeightsDef_36 c X.T 𝓜.dl * v f = mvpolyPolyDef_1352 c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.absDef_232 β') * abelianHeightsDef_608 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def IsArtinGaloisEqPred1466 : Prop := MvpolyPolyDerivStruct8 → MvpolyPolyDerivStruct4 → IsDetDerivNatDegExistsPred

def IsArtinGaloisEqPred68 : Prop := MatrixDetStruct20 → WittSubspaceNs724

def ArtinGaloisNs198 : Prop := IsArtinGaloisEqPred900 → MvpolyPolyDerivStruct28 → ArtinGaloisStruct378 → IsMvpolyPolyEqZeroPred8 →
  IsArtinGaloisEqPred1004 → IsDetDerivNatDegExistsPred → WittSubspaceNs724 → IsConvexMeasureExistsPred10

def IsArtinGaloisEqPred22 : Prop := IsConvexMeasureExistsPred10 → IsWittSubspaceEqPred512

theorem artin_galois_prop_lem_364 (finite : IsArtinGaloisEqPred900) (generator : MvpolyPolyDerivStruct28) (free : ArtinGaloisStruct378)
    (cover : IsMvpolyPolyEqZeroPred8) (identities : IsArtinGaloisEqPred1004) (separable : MvpolyPolyDerivStruct8)
    (integral : MvpolyPolyDerivStruct4) (matrixDef_68 : MatrixDetStruct20) (exchange : IsArtinGaloisEqPred1466) (tree : IsArtinGaloisEqPred68)
    (model : ArtinGaloisNs198) (gate : IsArtinGaloisEqPred22) : IsWittSubspaceEqPred512 :=
  gate (model finite generator free cover identities (exchange separable integral) (tree matrixDef_68))

end Arithmetic2.V.ArtinGaloisNs3096
