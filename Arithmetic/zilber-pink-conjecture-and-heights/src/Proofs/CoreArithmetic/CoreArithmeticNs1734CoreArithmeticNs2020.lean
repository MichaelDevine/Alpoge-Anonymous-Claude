import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisNe
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs2060
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {A R : Type} [CommRing A] [CommRing R]
variable (a : CoreArithmeticNs812 n m R)
end
def CoreArithmeticNs2020 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop) : Prop :=
  MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem CoreArithmeticNs2020.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := PureShimura.MatrixLinearNs1452.CoreArithmeticNs2060.up h_step_hyp_44006
section
variable {p : ℕ} (e : Loc p)
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p)
variable {e}
variable (e)
def CoreArithmeticNs3250 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (g : CoreArithmeticNs3436 D C), Top.IsMvpolyPolyMvpolyExistsPred18 D → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 C).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (Sₜ)))) h_step_hyp_11836 PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), e.toCoreArithmeticNs3436 = g → c < p → Q e c
theorem CoreArithmeticNs3250.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := @fun x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => (@h_step_hyp_44006 x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916).lift h_eq_hyp_5898
def IsCoreArithmeticExistsPred68 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 35)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e c => ∃ Y, IsCoreArithmeticEqPred2136 e c Y
end PureShimura.CoreArithmeticNs1734
