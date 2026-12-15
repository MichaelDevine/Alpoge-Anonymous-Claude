import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.EffectiveFormDerivExistsPred14
set_option autoImplicit false

namespace ProjectiveVarieties.E
open SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582
namespace CoreArithmeticNs234
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {p q m : ℕ}

theorem nz {α : Type} (t : α → K) : (fun a => φ (t a)) = 0 ↔ t = 0 :=
  ⟨fun h => _root_.funext fun a => (map_eq_zero φ).1 (congrFun h a),
    fun h => _root_.funext fun a => (congrArg φ (congrFun h a)).trans (map_zero φ)⟩

theorem core_arithmetic_iff_lem_206 (x : K) : artinGaloisDef_752 (φ x) = φ (artinGaloisDef_752 x) := by
  unfold artinGaloisDef_752
  by_cases h : x = 0
  · rw [if_pos h, if_pos ((map_eq_zero φ).2 h), map_one]
  · rw [if_neg h, if_neg ((map_ne_zero φ).2 h), map_inv₀]

theorem matrix_linear_le_lem_2040 (t : Fin p → K) (x : K) : artinGaloisDef_702 (fun a => φ (t a)) (φ x) = φ (artinGaloisDef_702 t x) := by
  unfold artinGaloisDef_702
  by_cases h : t = 0
  · rw [if_pos h, if_pos ((nz φ t).2 h), map_one]
  · rw [if_neg h, if_neg fun u => h ((nz φ t).1 u)]

theorem abelian_heights_eq_lem_14 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (u : Option (Fin p) × (Fin m → Fin q)) :
    artinGaloisDef_752 (u.1.elim 1 (φ ∘ τ) * convexMeasureDef_624 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)) =
      φ (artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t ∘ u.2))) := by
  have a : u.1.elim 1 (φ ∘ τ) = φ (u.1.elim 1 τ) := by
    cases u.1 with
    | none => exact (map_one φ).symm
    | some i => rfl
  have b : convexMeasureDef_624 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2) = φ (convexMeasureDef_624 π (t ∘ u.2)) := by
    simp only [convexMeasureDef_624, map_sum, map_mul, map_prod, Function.comp_apply]
  rw [a, b, ← map_mul, core_arithmetic_iff_lem_206]

theorem e2 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (z : Fin q → K)
    (k : Option (Fin p) × (Fin m → Fin q) ⊕ Fin q ⊕ Fin q) :
    Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) =>
        artinGaloisDef_752 (u.1.elim 1 (φ ∘ τ) * convexMeasureDef_624 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => artinGaloisDef_702 (fun a => φ (t (l.elim id id) a)) (l.elim (fun l => φ (z l)) fun l => (φ (z l))⁻¹)) k =
    φ (Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => artinGaloisDef_702 (t (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) k) := by
  rcases k with u | l | l
  · exact abelian_heights_eq_lem_14 φ τ π t u
  · exact matrix_linear_le_lem_2040 φ (t l) (z l)
  · exact (congrArg (artinGaloisDef_702 fun a => φ (t l a)) (map_inv₀ φ (z l)).symm).trans (matrix_linear_le_lem_2040 φ (t l) (z l)⁻¹)

theorem matrix_linear_eq_lem_9940 (t v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ l, φ (t l) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ l, t l * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, map_sum, apply_ite φ, map_one, map_zero]
  simp only [map_mul, map_div₀]

end CoreArithmeticNs234
open CoreArithmeticNs234

theorem core_arithmetic_iff_lem_934 : CoreArithmeticNs14 → PolynomialRingsStruct458 → AbelianHeightsStruct52 := by
  intro _ _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨k, abs_exists_lem_148, q, lq, c, lc, m, lm, f, val_fld_48, z', v', t', π', h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩ => ?_, ?_⟩
  · choose ξ hξ using fun i => polynomial_rings_exists_lem_386 φ (core_arithmetic_eq_lem_23628 i).2
    obtain rfl : φ ∘ ξ = val_fld_48 := _root_.funext hξ
    choose π hπ using fun I => polynomial_rings_exists_lem_386 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => polynomial_rings_exists_lem_386 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h l a => polynomial_rings_exists_lem_386 φ ((h7 l).2.2.2 h a)
    obtain rfl : (fun h l a => φ (t h l a)) = t' := _root_.funext fun h => _root_.funext fun l => _root_.funext (ht h l)
    choose v core_arithmetic_eq_lem_15176 using fun l i => polynomial_rings_exists_lem_550 φ (u := z l) (h7 l).2.2.1 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (core_arithmetic_eq_lem_15176 l)
    obtain rfl : φ ∘ ξ ∘ f = τ' := h3.symm
    exact ⟨ξ ∘ f, rfl, k, abs_exists_lem_148, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, (deriv_eq_of_has_deriv_lem φ).1 h1, h2, rfl, fun u => h4 ((nz φ π).2 u),
      fun I => (mvpoly_poly_ne_zero_lem_320 φ).1 (h5 I), fun i => ⟨n0.1 (core_arithmetic_eq_lem_23628 i).1, (mvpoly_poly_ne_zero_lem_320 φ).1 (core_arithmetic_eq_lem_23628 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (mvpoly_poly_ne_zero_lem_320 φ).1 (h7 l).2.1, (matrix_linear_exists_of_poly_lem φ).1 (h7 l).2.2.1, fun h a => (mvpoly_poly_ne_zero_lem_320 φ).1 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (matrix_linear_eq_lem_9940 φ (fun l => t h l a) (fun l => v l i) z _).1 (h_dvd_hyp_98 h a i),
      (polynomial_rings_iff_lem_290 φ (fun _ => (map_zero φ).symm) (fun j => abelian_heights_eq_lem_14 φ (ξ ∘ f) π (t j)) fun _ _ => (map_zero φ).symm).1 h_eq_hyp_32,
      (polynomial_rings_iff_lem_290 φ (fun _ => rfl) (fun j => e2 φ (ξ ∘ f) π (t j) z) fun _ _ => (map_zero φ).symm).1 h_step_hyp_48100⟩
  · rintro ⟨τ, rfl, k, abs_exists_lem_148, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩
    exact ⟨k, abs_exists_lem_148, q, lq, c, lc, m, lm, f, φ ∘ ξ, fun l => φ (z l), fun l i => φ (v l i), fun h l a => φ (t h l a),
      fun I => φ (π I), (deriv_eq_of_has_deriv_lem φ).2 h1, h2, congrArg (φ ∘ ·) h3, fun u => h4 ((nz φ π).1 u), fun I => (mvpoly_poly_ne_zero_lem_320 φ).2 (h5 I),
      fun i => ⟨n0.2 (core_arithmetic_eq_lem_23628 i).1, (mvpoly_poly_ne_zero_lem_320 φ).2 (core_arithmetic_eq_lem_23628 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (mvpoly_poly_ne_zero_lem_320 φ).2 (h7 l).2.1, (matrix_linear_exists_of_poly_lem φ).2 (h7 l).2.2.1, fun h a => (mvpoly_poly_ne_zero_lem_320 φ).2 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (matrix_linear_eq_lem_9940 φ (fun l => t h l a) (fun l => v l i) z _).2 (h_dvd_hyp_98 h a i),
      (polynomial_rings_iff_lem_290 φ (fun _ => (map_zero φ).symm) (fun j => abelian_heights_eq_lem_14 φ τ π (t j)) fun _ _ => (map_zero φ).symm).2 h_eq_hyp_32,
      (polynomial_rings_iff_lem_290 φ (fun _ => rfl) (fun j => e2 φ τ π (t j) z) fun _ _ => (map_zero φ).symm).2 h_step_hyp_48100⟩

end ProjectiveVarieties.E
