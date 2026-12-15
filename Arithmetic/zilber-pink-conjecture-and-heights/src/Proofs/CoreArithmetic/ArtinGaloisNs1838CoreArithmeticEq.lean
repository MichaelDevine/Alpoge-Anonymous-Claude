import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop}
  {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → Prop}
theorem core_arithmetic_eq_of_prime_lem_110 (h : ∀ D C p [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), Top.IsMvpolyPolyMvpolyExistsPred18 D → 3 < p → Q e) : CoreArithmeticNs3250 (h_step_hyp_11836 := (Nat.mul 30 (PureShimuraBounds.Y.convex_measure_le_lem_54 1))) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem core_arithmetic_eq_lem_10648 {h_step_hyp_34174 h_step_hyp_34560 : ℕ} {h_step_hyp_34014 h_step_hyp_20130 : PureShimuraBounds.Y.CoreArithmeticNs2664} (h : CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) P) (k : CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_34560) (Sₜ := h_step_hyp_20130) fun e _ => ∀ c, P e c → Q e) : CoreArithmeticNs3250 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174) h_step_hyp_34560))) (Sₜ := (h_step_hyp_34014).core_arithmetic_eq_lem_264 (h_step_hyp_20130)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem core_arithmetic_eq_lem_15234 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : CoreArithmeticNs3716 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) P) : CoreArithmeticNs3250 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toPolynomialRingsNs1658).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 u) l⟩
theorem core_arithmetic_prop_lem_3550 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {P : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop} (h : CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) P) :
    CoreArithmeticNs3716 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).core_arithmetic_eq_lem_240 fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : SchemesCurvesNs794 p W m}
variable (w : SchemesCurvesNs410 p W)
include w
end
section
variable {n l m m' : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {g g' G G' G'' : CoreArithmeticNs1920 n A} {φ : A →+* A}
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {α β : CoreArithmeticNs1920 D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {y : IsPolynomialRingsEqPred490 D.n ℝ}
end PureShimura.ArtinGaloisNs1838
