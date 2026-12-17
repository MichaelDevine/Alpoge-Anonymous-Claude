import Proofs.NumberField.NumberFieldPlaceMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField IsDedekindDomain HeightOneSpectrum Matrix

namespace AuxNs5587

variable {F : Type} [Field F] [NumberField F]

theorem iff_of_place_lem_9 (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le

theorem iff_of_place_lem_8 (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt

theorem iff_of_place_lem_11 (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using iff_of_place_lem_9 w x 1

theorem iff_of_place_lem_23 (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using iff_of_place_lem_9 w 1 x

theorem le_of_place_lem_2 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (iff_of_place_lem_11 w _).2 (valuation_le_one (K := F) _ x)

theorem ideal_iff_of_place_lem (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [iff_of_place_lem_9]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]

theorem iff_of_place_lem_13 (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ placeDef_7 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]

theorem iff_of_place_lem_3 (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ placeMatrixComapDef w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]

end AuxNs5587

open AuxNs5587 in
theorem aux_lem_8283 : AuxNs5587 := by
  intro F _ _ w d hd h_step_40688
  set v := w.maximalIdeal
  have h_step_35170 : v.valuation F d ≤ 1 := (iff_of_place_lem_11 w d).1 h_step_40688
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d h_step_35170
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (le_of_place_lem_2 w s) ((iff_of_place_lem_23 w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ placeMatrixComapDef w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [iff_of_place_lem_3, mul_div_cancel₀ _ hd]
        exact le_of_place_lem_2 w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (placeDef_7 1 w).addSubgroupOf (placeMatrixComapDef w !![d])
  let Φ : 𝓞 F →+ placeMatrixComapDef w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((iff_of_place_lem_11 w _).1 ((iff_of_place_lem_3 w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : placeMatrixComapDef w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, iff_of_place_lem_13]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (iff_of_place_lem_8 w _ _).2 (by simpa using hx)
    have h_step_21006 : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one h_step_21006, map_sub_rev]
    exact hlt.le
  have aux_sym_5181 : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← ideal_iff_of_place_lem w x n aux_sym_1930, hwn]
    change (QuotientAddGroup.mk (g x) : placeMatrixComapDef w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, iff_of_place_lem_13]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : placeDef_12 w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [placeDef_12, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, aux_sym_5181,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w aux_sym_1930)

end aux_sym_5167.AuxNs1036
