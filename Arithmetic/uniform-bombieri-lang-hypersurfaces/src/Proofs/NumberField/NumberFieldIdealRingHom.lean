module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField

theorem of_number_field_ring_hom_lem_16 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a : F →+* L) (w : HeightOneSpectrum (𝓞 L)) (P : HeightOneSpectrum (𝓞 F))
    (h_step_42067 : ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ w.valuation L (a x) < 1) (x : F) :
    (auxDef_3039 (F := ℚ) w : ℤ) * aux_sym_7900 P x =
      (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * aux_sym_7900 w (a x) := by
  let := a.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hlo : w.asIdeal.LiesOver P.asIdeal := by
    refine ⟨Ideal.ext fun y => ?_⟩
    rw [h_step_42067 y, Ideal.under_def, Ideal.mem_comap,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    rfl
  have aux_sym_1515 := HeightOneSpectrum.valuation_liesOver L P w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot] at aux_sym_1515
  have h_step_5677 : w.asIdeal.ramificationIdx (𝓞 ℚ) =
      P.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower _ _
  have hax : algebraMap F L x = a x := rfl
  unfold aux_sym_7900 auxDef_3039
  rw [← hax, ← aux_sym_1515, WithZero.log_pow, h_step_5677]
  push_cast
  simp only [nsmul_eq_mul]
  ring

end AuxNs3019.AuxNs273
