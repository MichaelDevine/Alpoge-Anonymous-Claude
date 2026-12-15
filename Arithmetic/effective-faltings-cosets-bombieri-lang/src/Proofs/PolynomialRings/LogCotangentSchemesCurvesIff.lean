module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart6
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart12

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1204
variable (F : PolynomialRingsNs1204 ρ)

theorem schemes_curves_iff_lem_62 {T : PolynomialRingsNs1094 ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.ArtinGaloisNs1088 R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.ArtinGaloisNs1958 T P c z) ↔ ∃ x, T.ArtinGaloisNs1958 P (F.artin_galois_eq_lem_7100 c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : Homogeneous2 ρ) (T : PolynomialRingsNs1094 ρ) (hT : ∀ j, T.IsChart j) : PolynomialRingsNs1094 F.mvpoly_poly_exists_lem_6 where
  ArtinGaloisNs1088 := T.ArtinGaloisNs1088
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  IsChart _ := True
  ArtinGaloisNs1958 P c z := F.ArtinGaloisNs1958 T P c z
  matrix_linear_iff_lem_538 h := ⟨h.1, F.polynomial_rings_eq_zero_lem_458 hρ h⟩
  schemes_curves_mem_lem_198 _ := trivial
  schemes_curves_exists_lem_120 _ hc hz := F.schemes_curves_exists_lem_120 hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.polynomial_rings_eq_lem_5812 hx hc hz] at hx
    rw [F.polynomial_rings_eq_lem_5812 hy hc hz'] at hy
    exact T.ext hx hy
  prop_fld_2234 := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.prop_fld_2234 hx hx'
    have core_arithmetic_eq_lem_15176 : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, polynomial_rings_eq_of_mvpoly_poly_lem_662 (F.polynomial_rings_eq_lem_5566 d),
      polynomial_rings_eq_of_mvpoly_poly_lem_662 (F.polynomial_rings_eq_lem_5566 i)]
    linear_combination (-(u * x (F.artin_galois_eq_lem_7100 i) ^ F.D * aeval x' (F.Φ d))) * core_arithmetic_eq_lem_15176
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have h_inj_hyp_114 : aeval x (F.Φ i) = x (F.artin_galois_eq_lem_7100 i) * aeval x (F.mvpolyPolyMvpolyDef_354 i) := by rw [F.eq_mul, map_mul, aeval_X]
    have core_arithmetic_eq_lem_15176 : (w * u * aeval x (F.mvpolyPolyMvpolyDef_354 i)) * x (F.artin_galois_eq_lem_7100 i) = 1 := by rw [← hw, hz i, h_inj_hyp_114]; ring
    have hP := T.smul (hT (F.artin_galois_eq_lem_7100 i)) hx core_arithmetic_eq_lem_15176
    have h1 : (x (F.artin_galois_eq_lem_7100 i) * (w * u * aeval x (F.mvpolyPolyMvpolyDef_354 i))) ^ F.D = 1 := by rw [mul_comm, core_arithmetic_eq_lem_15176, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.artin_galois_eq_lem_7100 i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, polynomial_rings_eq_of_mvpoly_poly_lem_662 (F.polynomial_rings_eq_lem_5566 d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  abelian_heights_iff_lem_144 := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.abelian_heights_iff_lem_144 f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, h_step_hyp_63056⟩ := T.matrix_linear_iff_lem_538 hx
    obtain ⟨d, rfl, coeff_ne_zero_of_val_lem⟩ := F.cover L j x hxj h_step_hyp_63056
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ coeff_ne_zero_of_val_lem, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.IdealMvpolyPolyStruct P (F.artin_galois_eq_lem_7100 c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.schemes_curves_iff_lem_62.trans (hI S f)⟩

end PolynomialRingsNs1204
end Corollaries.LogCotangent
