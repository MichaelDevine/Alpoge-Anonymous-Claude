module
public import Proofs.MvPolynomial.MvpolyIdealRingHomEq13
public import Proofs.MvPolynomial.MvpolyIdealLocalRingEq4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3541
variable (F : AuxNs3541 ρ)

theorem aux_iff_lem_527 {T : AuxNs3260 ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.aux_sym_3628 R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.aux_sym_6738 T P c z) ↔ ∃ x, T.aux_sym_6738 P (F.aux_sym_7565 c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : AuxNs70 ρ) (T : AuxNs3260 ρ) (hT : ∀ j, T.AuxStruct170 j) : AuxNs3260 F.aux_sym_359 where
  aux_sym_3628 := T.aux_sym_3628
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  AuxStruct170 _ := True
  aux_sym_6738 P c z := F.aux_sym_6738 T P c z
  aux_sym_4737 h := ⟨h.1, F.aeval_eq_zero_lem_29 hρ h⟩
  aux_sym_4741 _ := trivial
  aux_sym_4273 _ hc hz := F.aux_sym_4273 hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.aeval_eq_lem_124 hx hc hz] at hx
    rw [F.aeval_eq_lem_124 hy hc hz'] at hy
    exact T.ext hx hy
  fld_2793 := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.fld_2793 hx hx'
    have aux_sym_6589 : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, aeval_eq_of_mvpoly_lem_114 (F.aux_lem_24941 d),
      aeval_eq_of_mvpoly_lem_114 (F.aux_lem_24941 i)]
    linear_combination (-(u * x (F.aux_sym_7565 i) ^ F.D * aeval x' (F.Φ d))) * aux_sym_6589
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have h_step_18790 : aeval x (F.Φ i) = x (F.aux_sym_7565 i) * aeval x (F.aux_sym_9082 i) := by rw [F.eq_mul, map_mul, aeval_X]
    have aux_sym_6589 : (w * u * aeval x (F.aux_sym_9082 i)) * x (F.aux_sym_7565 i) = 1 := by rw [← hw, hz i, h_step_18790]; ring
    have hP := T.smul (hT (F.aux_sym_7565 i)) hx aux_sym_6589
    have h1 : (x (F.aux_sym_7565 i) * (w * u * aeval x (F.aux_sym_9082 i))) ^ F.D = 1 := by rw [mul_comm, aux_sym_6589, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.aux_sym_7565 i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, aeval_eq_of_mvpoly_lem_114 (F.aux_lem_24941 d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  aux_sym_8828 := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.aux_sym_8828 f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, h_step_55826⟩ := T.aux_sym_4737 hx
    obtain ⟨d, rfl, aux_sym_8036⟩ := F.cover L j x hxj h_step_55826
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ aux_sym_8036, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.ideal_alg_hom_iff_of_mvpoly_lem P (F.aux_sym_7565 c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.aux_iff_lem_527.trans (hI S f)⟩

end AuxNs3541
end AuxNs3019.AuxNs3294
