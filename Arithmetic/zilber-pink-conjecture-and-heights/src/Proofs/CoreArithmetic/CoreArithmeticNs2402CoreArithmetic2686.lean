import Proofs.MatrixLinear.CoreArithmeticNs2402Both
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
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
variable {n l p m : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : CoreArithmeticNs812 n m R} {x x' : R →+* A} {Y G G' : CoreArithmeticNs1920 n A} {φ : A →+* A} {ψ : B →+* B}
theorem core_arithmetic_prop_lem_2686 {h_step_hyp_34174 h_step_hyp_34560 : ℕ} {h_step_hyp_34014 h_step_hyp_20130 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → Prop} (h : CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_34560) (Sₜ := h_step_hyp_20130) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : CoreArithmeticNs2020 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174) h_step_hyp_34560))) (Sₜ := (h_step_hyp_34014).core_arithmetic_eq_lem_264 (h_step_hyp_20130)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
