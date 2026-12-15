import Proofs.MatrixLinear.XMatrixLinearExistsPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2820
import Proofs.CoreArithmetic.CoreArithmeticNs3984IdealEq218
import Proofs.CoreArithmetic.XCoreArithmeticNs1752
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem core_arithmetic_exists_lem_334 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q : ∀ {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → ℕ → MatrixLinearNs1452.ArtinGaloisFramesNs l → Prop} (h : MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) Q) : CoreArithmeticNs1752 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem core_arithmetic_prop_lem_3628 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q : ∀ (_ : ℕ) {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop} (h : CoreArithmeticNs2020 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) Q) :
    CoreArithmeticNs1752 (h_step_hyp_11836 := (Nat.mul 810000 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 2) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (core_arithmetic_exists_lem_334 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ combinatorics_graph_prop_lem_2 l (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658)⟩)
theorem core_arithmetic_exists_lem_680 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : CoreArithmeticNs3716 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) Q) : CoreArithmeticNs1752 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.toPolynomialRingsNs1658; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem core_arithmetic_exists_of_prime_lem_8 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (h : CoreArithmeticNs3250 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) Q) : CoreArithmeticNs1752 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem ideal_eq_lem_218 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (w : IsNcardAbsExistsPred22) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( ((core_arithmetic_prop_lem_3628 (CoreArithmeticNs3984.ideal_eq_lem_218 ty nat artinGaloisDef_1108)).core_arithmetic_eq_lem_264 ((core_arithmetic_prop_lem_3628 fb).core_arithmetic_eq_lem_264
  (core_arithmetic_exists_lem_334 MatrixLinearNs1452.core_arithmetic_eq_lem_24160))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (linear_recurrence_exists_lem_90 w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} {b : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : CoreArithmeticNs1920 e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : CoreArithmeticNs1920 D.n ℚ}
namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : MatrixLinearNs1610 p I π) (m : TensorLiouvilleNs16 (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : MatrixLinearNs1720 p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end WittSubspaceNs754
theorem core_arithmetic_eq_lem_2518 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) : IsIdealCoprimeIffPred := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.matrix_linear_iff_lem_94 ha P l hb c h o, fun _ _ _ _ P m => κ.matrix_linear_eq_lem_10246 ha P m hb o⟩)
end PureShimura.CoreArithmeticNs1734.X
