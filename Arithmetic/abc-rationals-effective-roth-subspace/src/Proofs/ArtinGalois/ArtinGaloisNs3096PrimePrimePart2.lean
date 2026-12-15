import Proofs.CombinatoricsGraph.WittSubspaceNs788MatrixMatrix28
import Proofs.WittSubspace.ExplicitBoundsMvpolyPoly56


section

noncomputable section

namespace ExplicitBounds.ArtinGaloisNs3096

open MvPolynomial

def primePrimeDef {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def mvpolyPolyDef_278 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMvpolyPolyPropPred4 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → mvpolyPolyDef_1012 c x ϑ a = 0 → ∀ k, mvpolyPolyDef_56 c x (a.coeff k) =
      0

def ArtinGaloisHelpersNs {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * mvpolyPolyDef_1012 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.absDef_232 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mvpolyPolyDef_56 c (𝓜.wittSubspaceDef_110 v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mvpolyPolyDef_56 c (𝓜.wittSubspaceDef_110 v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * mvpolyPolyDef_56 c (𝓜.wittSubspaceDef_110 v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.absDef_232 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.absDef_232 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def ArtinGaloisStruct378 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), IsMvpolyPolyPropPred66 (primePrimeDef c) c' →
      ∀ f, mvpolyPolyDef_56 c x f = 0 → mvpolyPolyDef_56 c' x' f = 0

def IsMvpolyPolyEqZeroPred8 : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → IsMvpolyPolyPropPred4 c x ϑ W → mvpolyPolyDef_1012 c x ϑ W = 0 →
    (∀ f, mvpolyPolyDef_56 c x dl * v f = mvpolyPolyDef_1012 c x ϑ (el f)) →
    (∀ f, mvpolyPolyDef_56 c x f = 0 → mvpolyPolyDef_56 c' x' f = 0) → IsUnit (mvpolyPolyDef_56 c' x' dl)
        →
    mvpolyPolyDef_1012 c' x' Θ W = 0 → (∀ f, mvpolyPolyDef_56 c' x' dl * v' f = mvpolyPolyDef_1012 c'
        x' Θ (el f)) →
    IsMvpolyPolyPropPred66 (primePrimeDef (mvpolyPolyDef_278 c x ϑ v)) (mvpolyPolyDef_278 c' x' Θ v')

def IsArtinGaloisEqPred1004 : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    IsMvpolyPolyPropPred66 (primePrimeDef (mvpolyPolyDef_278 c T ϑ v)) (mvpolyPolyDef_278 c' T' Θ v') →
    ArtinGaloisHelpersNs 𝓜 e c T ϑ v → ArtinGaloisHelpersNs 𝓜 e c' T' Θ v'

def MatrixDetStruct20 : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem combinatorics_graph_eq_lem_2408 : MatrixDetStruct20 := fun _ _ _ M N hM hN =>
  ExplicitBounds.WittSubspaceNs788.matrix_det_ne_zero_lem_42 M N hM hN

end ExplicitBounds.ArtinGaloisNs3096
