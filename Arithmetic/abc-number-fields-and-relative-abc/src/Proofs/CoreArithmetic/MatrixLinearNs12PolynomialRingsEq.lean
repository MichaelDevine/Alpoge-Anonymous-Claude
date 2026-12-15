import Proofs.ArtinGalois.MatrixLinearNs1664MatrixLinearNs2800
import Mathlib

section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module AbcStatement Filter

def polynomial_rings_eq_lem_4394 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.MatrixLinearNs2364 i w f then 𝒮.𝔸.val i (m f a) else 0

def norm_iff_lem (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
