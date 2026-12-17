import Proofs.NumberField.NumberFieldMvpolyRingHom13
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294

namespace AuxNs5806

variable {K : aux_decl_563} {G : AuxNs1624 K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem eq_of_number_field_lem_3 {ω : AuxNs3590 ρ} {c : G.AuxNs6103 (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.AuxStruct170 o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.aux_sym_2182 z = c.numberFieldIdealLogDef_6 z := by
  simp only [AuxNs3590.aux_sym_2182, AuxNs6103.numberFieldIdealLogDef_6, h]

end AuxNs5806

open AuxNs5806 AuxNs4536.AuxNs5806 in
theorem aux_lem_13149 : AuxNs5806 := by
  intro aux_sym_7563 aux_sym_5990 K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_step_26491⟩ := aux_sym_7563 K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_step_47735, hσ⟩ := h_step_26491 X hX
  obtain ⟨A₀, B₀, h⟩ := aux_sym_5990 K r (Fin n) (Fin n') ρ hρ ω H span closed σ h_step_47735
  refine ⟨A₀, B₀, fun F _ h_step_19436 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F aux_sym_335 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((aux_iff_lem_1904 e H' b).1 hb')
  · exact .inr (by rwa [eq_of_number_field_lem_3 hΛ] at hz')

end AuxNs4536.AuxNs1624
