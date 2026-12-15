import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs3042AbsExistsPred362

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial PolynomialRingsNs

noncomputable section

def IsMvpolyPolyIdealExistsPred132 (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def mvpolyPolyIdealDef_132 {ι : Type} (p : ℕ → ι → ArtinGaloisStruct462) (s : Set ℕ) : Ideal (MvPolynomial ι ArtinGaloisStruct462) :=
  ⨅ n ∈ s, ⨅ c : ArtinGaloisStruct462, RingHom.ker (eval (c • p n))

def IsPolynomialRingsLtPred30 {ι : Type} (p : ℕ → ι → ArtinGaloisStruct462) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → mvpolyPolyIdealDef_132 p (IsMvpolyPolyIdealExistsPred132 (a + b * a') (b * b')) = mvpolyPolyIdealDef_132 p (IsMvpolyPolyIdealExistsPred132 a b)

def mvpolyPolyIdealDef_14 {N d : ℕ} (f : PolynomialRingsNs582 N d) (v : Fin (N + 1) → ArtinGaloisStruct462) : Fin (N + 1) → ArtinGaloisStruct462 := fun i => eval v (f.F i)

structure MvpolyPolyStruct356 {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462))
    (g : (Fin (N + 1) → ArtinGaloisStruct462) → Fin (N + 1) → ArtinGaloisStruct462) where
  S : WittSubspaceNs1120 ArtinGaloisStruct462
  pr : (S.ι → ArtinGaloisStruct462) → Fin (N + 1) → ArtinGaloisStruct462
  lift : ∀ v : Fin (N + 1) → ArtinGaloisStruct462, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.ArtinGaloisNs2186 z ∧ ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.ArtinGaloisNs2186 z → ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ pr (S.matrix_linear_exists_lem_20 z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.ArtinGaloisNs2186 z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.ArtinGaloisNs2186 z → eval z P = 0 → eval (pr z) A = 0

end
end ArtinGaloisNs3042
