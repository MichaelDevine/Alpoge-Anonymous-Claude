module

public import Proofs.Derivation.DerivationMvpolyPoly29

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303

open IsLocalRing

private theorem aux_lem_8108 {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩

@[instance_reducible]
private noncomputable def auxDef_3214 (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := aux_lem_8108 (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev auxDef_4524 : Type := AlgebraicClosure (ResidueField O)

private def ringHomAlgHomDef_56 : O →+* auxDef_4524 O :=
  (algebraMap (ResidueField O) (auxDef_4524 O)).comp (residue O)

private def auxDef_10531 : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem aux_eq_lem_1554 :
    ∃ s : Ωˣ →* (auxDef_4524 O)ˣ, ∀ x : Oˣ,
      s (auxDef_10531 O x) = Units.map (ringHomAlgHomDef_56 O).toMonoidHom x := by
  have := auxDef_3214 (auxDef_4524 O)
  have hinj : Function.Injective (MonoidHom.toAdditive (auxDef_10531 O)) := by
    intro x y h
    have h' : (((auxDef_10531 O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((auxDef_10531 O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have h_step_15939 := Module.Baer.of_divisible (Additive (auxDef_4524 O)ˣ)
  obtain ⟨s, hs⟩ := h_step_15939.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (ringHomAlgHomDef_56 O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev auxDef_8031 : Type := MonoidAlgebra (auxDef_4524 O) O.ValueGroupˣ

private def auxDef_9794 : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def auxDef_3420 (s : Ωˣ →* (auxDef_4524 O)ˣ) : Ωˣ →* auxDef_8031 O where
  toFun x := MonoidAlgebra.single (auxDef_9794 O x) (s x : auxDef_4524 O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def auxDef_12481 (s : Ωˣ →* (auxDef_4524 O)ˣ) : Ω →*₀ auxDef_8031 O where
  toFun y := if h : y = 0 then 0 else auxDef_3420 O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem aux_eq_lem_5203 (s : Ωˣ →* (auxDef_4524 O)ˣ) {u : Ω} (hu : u ≠ 0) :
    auxDef_12481 O s u = auxDef_3420 O s (Units.mk0 u hu) := by
  simp [auxDef_12481, hu]

private theorem aux_eq_lem_5551 {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, auxDef_10531 O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem aux_iff_lem_1040 (x : Oˣ) :
    ringHomAlgHomDef_56 O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : ringHomAlgHomDef_56 O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [ringHomAlgHomDef_56, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (auxDef_4524 O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem aux_iff_lem_1012 (s : Ωˣ →* (auxDef_4524 O)ˣ)
    (hs : ∀ x : Oˣ, s (auxDef_10531 O x) = Units.map (ringHomAlgHomDef_56 O).toMonoidHom x)
    (u : Ωˣ) : auxDef_3420 O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have aux_sym_1515 : auxDef_9794 O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨aux_sym_6589, aux_sym_10045⟩
    obtain ⟨x, rfl⟩ := aux_eq_lem_5551 O (aux_sym_1515.mp aux_sym_6589)
    rw [hs, Units.coe_map] at aux_sym_10045
    exact (aux_iff_lem_1040 O x).mp aux_sym_10045
  · intro h
    have aux_sym_6589 : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨aux_sym_1515.mpr aux_sym_6589, ?_⟩
    obtain ⟨x, rfl⟩ := aux_eq_lem_5551 O aux_sym_6589
    rw [hs, Units.coe_map]
    exact (aux_iff_lem_1040 O x).mpr h

theorem aux_lem_574 : auxDef_14247 := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := aux_eq_lem_1554 O
  refine ⟨auxDef_8031 O, inferInstance, inferInstance,
    (algebraMap (auxDef_4524 O) (auxDef_8031 O)).comp (ringHomAlgHomDef_56 O),
    auxDef_12481 O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, ringHomAlgHomDef_56]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (auxDef_4524 O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, auxDef_12481 O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [auxDef_12481]
      · rw [aux_eq_lem_5203 O s hu]
        exact aux_iff_lem_1012 O s hs (Units.mk0 u hu)
    have aux_sym_8036 : auxDef_12481 O s y' ≠ 0 := by
      rw [aux_eq_lem_5203 O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : auxDef_12481 O s y = auxDef_12481 O s (y / y') * auxDef_12481 O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ aux_sym_8036 (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end aux_sym_5167.V.AuxNs1303
