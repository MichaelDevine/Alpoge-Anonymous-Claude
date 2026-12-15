import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticIdealPart3
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p N M : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : CoreArithmeticNs1920 n A} {Z : IsPolynomialRingsEqPred490 n A} {φ : A →+* A}
theorem core_arithmetic_prop_of_ideal_prime_lem_4 {Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop}
    (h : ∀ p n l (H : ArtinGaloisNs1828 n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 H μ A) → Q p H μ Λ c) : CoreArithmeticNs2020 (h_step_hyp_11836 := (Nat.mul 30 (PureShimuraBounds.Y.convex_measure_le_lem_54 2))) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) Q :=
  fun n l H s => (ideal_prime_abs_le_lem s).core_arithmetic_eq_lem_240 fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
