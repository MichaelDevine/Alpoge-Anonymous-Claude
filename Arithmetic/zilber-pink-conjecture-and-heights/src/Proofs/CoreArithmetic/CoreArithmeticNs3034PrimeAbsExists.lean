import Proofs.MatrixLinear.CoreArithmeticNs3034MatrixEq2760
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3034
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs2 (CoreArithmeticNs654 CombinatoricsGraphNs1016)
open CoreArithmeticNs1734 (MatrixLinearNs1720 Lift coeffDef_30)
open ArtinGaloisNs1838 (polynomial_rings_eq_lem_4420 LinearRecurrenceNatNs8 AbelianHeightsNs22 PolynomialRingsNs1530 cont_eq_lem_108)
variable {n l p N : ℕ} {H : ArtinGaloisNs1828 n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem prime_abs_exists_lem_8 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (s : CoreArithmeticNs1734.PolynomialRingsNs1658) (c₁ : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 s).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 c₁)) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ p (e : CoreArithmeticNs1734.Loc p), e.toPolynomialRingsNs1658 = s → c < p → c₁ < p ∧ p.Prime ∧ MatrixLinearNs1720 p e.W ∧
    (polynomial_rings_eq_lem_4420 p e.W).IsMaximal ∧ Lift p e.artinGaloisDef_1360 ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.artinGaloisDef_1360 ∧ ∃ c₀, LinearRecurrenceNs94 e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → MatrixLinearNs2206 e.H R ∧ CoreArithmeticNs654 e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.core_arithmetic_le_lem_1712
  obtain ⟨b, -, hb⟩ := core_arithmetic_eq_lem_3226 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  have artinGaloisDef_260 : LinearRecurrenceNs94 e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → MatrixLinearNs2206 e.H R ∧ CoreArithmeticNs654 e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (core_arithmetic_eq_of_prime_lem_112 hp u (by omega)), core_arithmetic_eq_of_prime_lem_112 hp u (by omega)⟩
  have M : (polynomial_rings_eq_lem_4420 p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [polynomial_rings_eq_lem_4420, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := MatrixLinearNs2.core_arithmetic_eq_lem_4108 d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have witt_subspace_eq_lem_336 := q (e.W.comap c).toSubring fun u => nu_2 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, matrix_linear_prop_of_matrix_lem (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) witt_subspace_eq_lem_336.2.1 witt_subspace_eq_lem_336.2.2 artinGaloisDef_260 hμ hp, b, artinGaloisDef_260, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end PureShimura.CoreArithmeticNs3034
