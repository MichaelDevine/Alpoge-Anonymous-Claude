import Proofs.CoreArithmetic.ACoreArithmeticMemPart3
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
section
variable {n l m : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q P' Q' : ArtinGaloisNs1088 e} {y y' : IsPolynomialRingsEqPred490 D.n ℝ}
  {a u η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {c : ComplexAnalyticNs64 e.w C e.s 3} {h : CoreArithmeticNs1920 e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : IsZetaLseriesExistsPred2) (G : ArtinGaloisNs636 e τ τ')
include h3 fn G
omit h3 fn G
theorem core_arithmetic_eq_lem_13246 (grp : IsPrimeCoprimeAbsExistsPred2) (fn : IsZetaLseriesExistsPred2) : IsCoreArithmeticExistsPred286 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, ArtinGaloisNs2546, ArtinGaloisNs678, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := deriv_zmod_eq_of_mvpoly_poly_lem_2 h3 fn ArtinGaloisNs678
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (matrix_linear_exists_lem_996 h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨polynomial_rings_eq_lem_4798 h3 fn G s s', core_arithmetic_eq_lem_24348 h3 fn G s s', core_arithmetic_eq_lem_2264 h3 fn G s s'⟩, fun η g => core_arithmetic_eq_lem_6342 h3 fn G (schemes_curves_eq_of_coprime_lem ArtinGaloisNs2546) s (G2 g),
    core_arithmetic_eq_lem_25444 s _ (co f), fun P'' s' => by rw [pow_succ']; exact core_arithmetic_eq_lem_2196 h3 fn G G' s s', fun h b => core_arithmetic_prop_lem_1222 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end PureShimura.CoreArithmeticNs1734.A
