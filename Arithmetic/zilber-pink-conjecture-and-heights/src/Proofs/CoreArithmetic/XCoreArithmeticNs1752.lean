import Proofs.MatrixLinear.XMatrixLinearNs776
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over IsArtinGaloisExistsPred334)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
abbrev CoreArithmeticNs1752 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (P : MatrixLinearNs776) : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) fun e _ => P e
theorem CoreArithmeticNs1752.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {P} (h_step_hyp_44006 : CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) P) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) P := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up h_step_hyp_44006
theorem CoreArithmeticNs1752.core_arithmetic_eq_lem_264 {h_step_hyp_34174 h_step_hyp_34560 : ℕ} {h_step_hyp_34014 h_step_hyp_20130 : PureShimuraBounds.Y.CoreArithmeticNs2664} {P Q : MatrixLinearNs776} (a : CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) P) (b : CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_34560) (Sₜ := h_step_hyp_20130) Q) : CoreArithmeticNs1752 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174) h_step_hyp_34560))) (Sₜ := (h_step_hyp_34014).core_arithmetic_eq_lem_264 (h_step_hyp_20130)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem CoreArithmeticNs1752.mono {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {P Q : MatrixLinearNs776} (a : CoreArithmeticNs1752 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) P) (h : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), P e → Q e) : CoreArithmeticNs1752 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem ideal_prime_lt_lem_2 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} {b : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : ArtinGaloisNs1316 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : ArtinGaloisNs1088 e}
variable (h3 : 3 < p)
include h3
end PureShimura.CoreArithmeticNs1734.X
