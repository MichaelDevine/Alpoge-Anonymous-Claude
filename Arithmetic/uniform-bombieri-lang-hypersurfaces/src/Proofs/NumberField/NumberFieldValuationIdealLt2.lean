module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4

@[expose] public section

namespace AuxNs3019.AuxNs273


open aux_sym_4157 IsDedekindDomain NumberField
open scoped NNReal

private lemma lt_of_number_field_lem_3 {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (w' : HeightOneSpectrum (𝓞 M')) :
    0 < auxDef_3039 (F := M) w' :=
  w'.asIdeal.ramificationIdx_pos (𝓞 M)

theorem valuation_alg_hom_ne_zero_of_number_field_lem {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (κ' : M' →+* ℂ) (w : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (hw : algHomComapDef_4 w' w) :
    ∃ v' : Valuation κ'.fieldRange ℝ≥0,
      numberFieldValuationRingHomDef (κ'.comp (algebraMap M M')) w κ'.fieldRange
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ∧
      ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
        (2 : ℝ≥0) ^ (-(aux_sym_7900 w' y : ℝ) / auxDef_3039 (F := M) w') := by
  have he : 0 < auxDef_3039 (F := M) w' := lt_of_number_field_lem_3 w'
  set e := auxDef_3039 (F := M) w' with h_step_49467
  have hr : (1 : ℝ≥0) < 2 ^ ((e : ℝ)⁻¹) :=
    NNReal.one_lt_rpow (by norm_num) (by positivity)
  let v₀ : Valuation M' ℝ≥0 := (w'.valuation M').map
    (WithZeroMulInt.toNNReal (zero_lt_one.trans hr).ne')
    (WithZeroMulInt.toNNReal_strictMono hr).monotone
  let v' : Valuation κ'.fieldRange ℝ≥0 :=
    v₀.comap (κ'.rangeRestrictFieldEquiv.symm : κ'.fieldRange →+* M')
  have key : ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
      (2 : ℝ≥0) ^ (-(aux_sym_7900 w' y : ℝ) / e) := by
    intro y hy
    have hsymm : κ'.rangeRestrictFieldEquiv.symm ⟨κ' y, y, rfl⟩ = y := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    have aux_sym_6589 : w'.valuation M' y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    simp only [v', v₀, Valuation.comap_apply, RingHom.coe_coe, hsymm, Valuation.map_apply]
    rw [WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, WithZero.toAdd_unzero_eq_log aux_sym_6589,
      ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    simp only [aux_sym_7900, Int.cast_neg, neg_neg]
    field_simp
  refine ⟨v', fun x hx => ?_, key⟩
  have hx' : algebraMap M M' x ≠ 0 := (map_ne_zero _).2 hx
  change v' ⟨κ' (algebraMap M M' x), algebraMap M M' x, rfl⟩ = _
  rw [key _ hx', alg_hom_eq_lem_345 hw, ← h_step_49467, ← NNReal.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem eq_of_number_field_lem_53 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Field M'] [NumberField M'] [Algebra L M] [Algebra M M'] [Algebra L M'] [IsScalarTower L M M']
    (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M)) (w' : HeightOneSpectrum (𝓞 M'))
    (h₁ : algHomComapDef_4 w' w'') (h₂ : algHomComapDef_4 w'' w) :
    auxDef_3039 (F := L) w' = auxDef_3039 (F := M) w' * auxDef_3039 (F := L) w'' := by
  have : w'.asIdeal.LiesOver w''.asIdeal := ⟨h₁.symm⟩
  rw [auxDef_3039, auxDef_3039, auxDef_3039, mul_comm]
  exact Ideal.ramificationIdx_tower (R := 𝓞 L) w''.asIdeal w'.asIdeal

end AuxNs3019.AuxNs273
