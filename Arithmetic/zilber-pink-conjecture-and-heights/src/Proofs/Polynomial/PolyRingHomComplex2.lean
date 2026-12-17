import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Polynomial.PolyCoprimeComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.AuxNs6209
open Polynomial

theorem aux_lem_4805 {K : Type} [Field K] {R : ℕ} {z : K} (h : aux_sym_1701 R z) : aux_sym_1701 R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; aux_decl_130 a c b e
theorem aux_sym_2284 {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : aux_sym_1701 R z) : aux_sym_1701 R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem aux_sym_7484 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : aux_sym_1701 R (f z)) : aux_sym_1701 R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem aux_sym_1298 : ringHomComplexNormDef := fun R z h => by
  have n : ∀ w : ℂ, aux_sym_1701 R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => aux_sym_2804 a c e
  have d : ∀ q : ℚ, aux_sym_1701 R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, aux_lem_4805 h, fun σ => aux_sym_2284 σ.toRingHom h, i,
    fun p hp l V v => aux_sym_208 v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (aux_lem_4805 h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : aux_sym_1701 R q := aux_sym_7484 (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (aux_lem_4805 k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end aux_sym_4729.K.AuxNs6209
