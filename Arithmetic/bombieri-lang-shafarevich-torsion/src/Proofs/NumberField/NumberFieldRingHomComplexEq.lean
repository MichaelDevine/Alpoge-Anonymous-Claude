import Proofs.NumberField.NumberFieldMatrixFinrank29

namespace AuxNs4304.AuxNs98.AuxNs962

open SchemeGaloisNs

theorem ring_hom_eq_of_complex_lem {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (e : aux_sym_4014 →+* ℂ) :
    ∃ φ : F →+* aux_sym_4014, e.comp φ = ψ := by
  let : Algebra aux_sym_4014 ℂ := e.toAlgebra
  have hmem : ∀ x : F, ψ x ∈ e.range := by
    intro x
    have hx : IsIntegral ℚ (ψ x) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom
    have hx' : IsIntegral aux_sym_4014 (ψ x) := hx.tower_top
    exact minpoly.mem_range_of_degree_eq_one aux_sym_4014 (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_4014 (minpoly.irreducible hx'))
  let σ : aux_sym_4014 ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun a b h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  refine ⟨σ.symm.toRingHom.comp (ψ.codRestrict e.range hmem), ?_⟩
  ext x
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨ψ x, hmem x⟩)

end AuxNs4304.AuxNs98.AuxNs962
