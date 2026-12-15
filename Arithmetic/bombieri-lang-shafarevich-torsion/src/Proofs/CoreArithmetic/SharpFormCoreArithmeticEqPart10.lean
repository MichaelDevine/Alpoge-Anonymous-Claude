module

public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm

open IsLocalRing

private theorem core_arithmetic_eq_lem_6260 {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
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
private noncomputable def coreArithmeticDef_698 (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_6260 (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev CoreArithmeticStruct140 : Type := AlgebraicClosure (ResidueField O)

private def coreArithmeticDef_2196 : O →+* CoreArithmeticStruct140 O :=
  (algebraMap (ResidueField O) (CoreArithmeticStruct140 O)).comp (residue O)

private def IsCoreArithmeticExistsPred398 : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem core_arithmetic_eq_lem_2214 :
    ∃ s : Ωˣ →* (CoreArithmeticStruct140 O)ˣ, ∀ x : Oˣ,
      s (IsCoreArithmeticExistsPred398 O x) = Units.map (coreArithmeticDef_2196 O).toMonoidHom x := by
  have := coreArithmeticDef_698 (CoreArithmeticStruct140 O)
  have hinj : Function.Injective (MonoidHom.toAdditive (IsCoreArithmeticExistsPred398 O)) := by
    intro x y h
    have h' : (((IsCoreArithmeticExistsPred398 O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((IsCoreArithmeticExistsPred398 O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have h_eq_hyp_2770 := Module.Baer.of_divisible (Additive (CoreArithmeticStruct140 O)ˣ)
  obtain ⟨s, hs⟩ := h_eq_hyp_2770.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (coreArithmeticDef_2196 O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev CoreArithmeticStruct296 : Type := MonoidAlgebra (CoreArithmeticStruct140 O) O.ValueGroupˣ

private def valDef_18 : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def coreArithmeticDef_734 (s : Ωˣ →* (CoreArithmeticStruct140 O)ˣ) : Ωˣ →* CoreArithmeticStruct296 O where
  toFun x := MonoidAlgebra.single (valDef_18 O x) (s x : CoreArithmeticStruct140 O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def coreArithmeticDef_2568 (s : Ωˣ →* (CoreArithmeticStruct140 O)ˣ) : Ω →*₀ CoreArithmeticStruct296 O where
  toFun y := if h : y = 0 then 0 else coreArithmeticDef_734 O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem core_arithmetic_eq_lem_8028 (s : Ωˣ →* (CoreArithmeticStruct140 O)ˣ) {u : Ω} (hu : u ≠ 0) :
    coreArithmeticDef_2568 O s u = coreArithmeticDef_734 O s (Units.mk0 u hu) := by
  simp [coreArithmeticDef_2568, hu]

private theorem core_arithmetic_eq_of_val_lem_2 {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, IsCoreArithmeticExistsPred398 O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem val_iff_lem_256 (x : Oˣ) :
    coreArithmeticDef_2196 O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : coreArithmeticDef_2196 O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [coreArithmeticDef_2196, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (CoreArithmeticStruct140 O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem val_iff_lem_242 (s : Ωˣ →* (CoreArithmeticStruct140 O)ˣ)
    (hs : ∀ x : Oˣ, s (IsCoreArithmeticExistsPred398 O x) = Units.map (coreArithmeticDef_2196 O).toMonoidHom x)
    (u : Ωˣ) : coreArithmeticDef_734 O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have zmodDef_48 : valDef_18 O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨core_arithmetic_eq_lem_15176, artin_galois_eq_lem_9628⟩
    obtain ⟨x, rfl⟩ := core_arithmetic_eq_of_val_lem_2 O (zmodDef_48.mp core_arithmetic_eq_lem_15176)
    rw [hs, Units.coe_map] at artin_galois_eq_lem_9628
    exact (val_iff_lem_256 O x).mp artin_galois_eq_lem_9628
  · intro h
    have core_arithmetic_eq_lem_15176 : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨zmodDef_48.mpr core_arithmetic_eq_lem_15176, ?_⟩
    obtain ⟨x, rfl⟩ := core_arithmetic_eq_of_val_lem_2 O core_arithmetic_eq_lem_15176
    rw [hs, Units.coe_map]
    exact (val_iff_lem_256 O x).mpr h

theorem core_arithmetic_eq_lem_286 : SumProdStruct22 := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_2214 O
  refine ⟨CoreArithmeticStruct296 O, inferInstance, inferInstance,
    (algebraMap (CoreArithmeticStruct140 O) (CoreArithmeticStruct296 O)).comp (coreArithmeticDef_2196 O),
    coreArithmeticDef_2568 O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, coreArithmeticDef_2196]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (CoreArithmeticStruct140 O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, coreArithmeticDef_2568 O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [coreArithmeticDef_2568]
      · rw [core_arithmetic_eq_lem_8028 O s hu]
        exact val_iff_lem_242 O s hs (Units.mk0 u hu)
    have coeff_ne_zero_of_val_lem : coreArithmeticDef_2568 O s y' ≠ 0 := by
      rw [core_arithmetic_eq_lem_8028 O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : coreArithmeticDef_2568 O s y = coreArithmeticDef_2568 O s (y / y') * coreArithmeticDef_2568 O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ coeff_ne_zero_of_val_lem (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end Arithmetic2.V.SharpForm
