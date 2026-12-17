import Proofs.Matrix.MatrixDet4
import Proofs.WittVector.WittNumberFieldPlace14


section

noncomputable section

namespace aux_sym_4781.AuxNs6735

open MvPolynomial

def aux_decl_31 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def optionDef_25 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def mvpolyPolyCoeffDef {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → mvpolyPolyEvalDef_8 c x ϑ a = 0 → ∀ k, aux_sym_416 c x (a.coeff k) =
      0

def AuxNs145 {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.aux_sym_4184 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, aux_sym_416 c (𝓜.optionDef_10 v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * aux_sym_416 c (𝓜.optionDef_10 v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * aux_sym_416 c (𝓜.optionDef_10 v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.aux_sym_4184 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.aux_sym_4184 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def auxDef_8132 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), mvpolyIdealAevalDef_2 (aux_decl_31 c) c' →
      ∀ f, aux_sym_416 c x f = 0 → aux_sym_416 c' x' f = 0

def mvpolyPolyDef_6 : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → mvpolyPolyCoeffDef c x ϑ W → mvpolyPolyEvalDef_8 c x ϑ W = 0 →
    (∀ f, aux_sym_416 c x dl * v f = mvpolyPolyEvalDef_8 c x ϑ (el f)) →
    (∀ f, aux_sym_416 c x f = 0 → aux_sym_416 c' x' f = 0) → IsUnit (aux_sym_416 c' x' dl)
        →
    mvpolyPolyEvalDef_8 c' x' Θ W = 0 → (∀ f, aux_sym_416 c' x' dl * v' f = mvpolyPolyEvalDef_8 c'
        x' Θ (el f)) →
    mvpolyIdealAevalDef_2 (aux_decl_31 (optionDef_25 c x ϑ v)) (optionDef_25 c' x' Θ v')

def auxDef_6305 : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    mvpolyIdealAevalDef_2 (aux_decl_31 (optionDef_25 c T ϑ v)) (optionDef_25 c' T' Θ v') →
    AuxNs145 𝓜 e c T ϑ v → AuxNs145 𝓜 e c' T' Θ v'

def matrixDetDef_24 : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem aux_lem_13244 : matrixDetDef_24 := fun _ _ _ M N hM hN =>
  aux_sym_4781.AuxNs4590.matrix_det_ne_zero_lem_14 M N hM hN

end aux_sym_4781.AuxNs6735
