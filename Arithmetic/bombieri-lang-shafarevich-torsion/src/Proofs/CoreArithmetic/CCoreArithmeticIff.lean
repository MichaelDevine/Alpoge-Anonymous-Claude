import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.CoreArithmetic.ECoreArithmeticIff
set_option autoImplicit false

namespace ProjectiveVarieties.C
open SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582 ProjectiveVarieties.E ProjectiveVarieties.E.CoreArithmeticNs234
namespace CoreArithmeticNs234
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem core_arithmetic_iff_lem_956 (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    CoreArithmeticNs150 k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ CoreArithmeticNs150 k y τ π z Ξ t := by
  have a : ∀ h u, abelianHeightsDef_4 (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (abelianHeightsDef_4 τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨abelian_heights_eq_lem_14 φ τ π (t h), fun u => core_arithmetic_iff_lem_206 φ (Ξ h u)⟩
  have b : ∀ s x : K, artinGaloisDef_702 ![φ s] (φ x) = φ (artinGaloisDef_702 ![s] x) := fun s x => (congrArg (artinGaloisDef_702 · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (matrix_linear_le_lem_2040 φ ![s] x)
  exact and_congr (polynomial_rings_iff_lem_290 φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (polynomial_rings_iff_lem_290 φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (artinGaloisDef_702 ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem coeff_tot_deg_le_of_abs_lem (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end CoreArithmeticNs234
open CoreArithmeticNs234

theorem core_arithmetic_iff_lem_126 : PolynomialRingsStruct340 → AbelianHeightsStruct90 := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', h_step_hyp_16826, t', π', h1, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => polynomial_rings_exists_lem_386 φ (core_arithmetic_eq_lem_23628 i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => polynomial_rings_exists_lem_386 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => polynomial_rings_exists_lem_386 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => polynomial_rings_exists_lem_386 φ ((h_dvd_hyp_98 h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ h_step_hyp_60028 using fun h u => polynomial_rings_exists_lem_386 φ ((h_dvd_hyp_98 h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = h_step_hyp_16826 := _root_.funext fun h => _root_.funext (h_step_hyp_60028 h)
    choose v core_arithmetic_eq_lem_15176 using fun l i => polynomial_rings_exists_lem_550 φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (core_arithmetic_eq_lem_15176 l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (deriv_eq_of_has_deriv_lem φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (mvpoly_poly_ne_zero_lem_320 φ).1 (h5 I), fun i => ⟨n0.1 (core_arithmetic_eq_lem_23628 i).1, (mvpoly_poly_ne_zero_lem_320 φ).1 (core_arithmetic_eq_lem_23628 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (mvpoly_poly_ne_zero_lem_320 φ).1 (h7 l).2.1, (matrix_linear_exists_of_poly_lem φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (mvpoly_poly_ne_zero_lem_320 φ).1 ((h_dvd_hyp_98 h).1 u), fun a i => ⟨(mvpoly_poly_ne_zero_lem_320 φ).1 ((h_dvd_hyp_98 h).2 a i).1,
        (coeff_tot_deg_le_of_abs_lem φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((h_dvd_hyp_98 h).2 a i).2⟩⟩, (core_arithmetic_iff_lem_956 φ y τ π z Ξ t).1 h_eq_hyp_32⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (deriv_eq_of_has_deriv_lem φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (mvpoly_poly_ne_zero_lem_320 φ).2 (h5 I), fun i => ⟨n0.2 (core_arithmetic_eq_lem_23628 i).1, (mvpoly_poly_ne_zero_lem_320 φ).2 (core_arithmetic_eq_lem_23628 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (mvpoly_poly_ne_zero_lem_320 φ).2 (h7 l).2.1, (matrix_linear_exists_of_poly_lem φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (mvpoly_poly_ne_zero_lem_320 φ).2 ((h_dvd_hyp_98 h).1 u), fun a i => ⟨(mvpoly_poly_ne_zero_lem_320 φ).2 ((h_dvd_hyp_98 h).2 a i).1,
        (coeff_tot_deg_le_of_abs_lem φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((h_dvd_hyp_98 h).2 a i).2⟩⟩, (core_arithmetic_iff_lem_956 φ y τ π z Ξ t).2 h_eq_hyp_32⟩

end ProjectiveVarieties.C
