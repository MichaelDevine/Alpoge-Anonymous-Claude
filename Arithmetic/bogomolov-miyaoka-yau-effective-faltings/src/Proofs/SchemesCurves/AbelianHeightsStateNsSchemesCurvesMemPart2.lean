import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs606

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma schemes_curves_mem_lem_258 {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma schemes_curves_eq_lem_2740 {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma schemes_curves_eq_lem_2668 {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma inj_exists_lem (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma schemes_curves_iff_lem_58 {z : X} (a : X.presheaf.stalk z) :
    IsUnitAt z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨coeff_ne_zero_of_val_lem, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (inj_exists_lem z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := coeff_ne_zero_of_val_lem
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (inj_exists_lem z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma schemes_curves_iff_lem_56 {z : X} (a : X.presheaf.stalk z) :
    VanishesAt z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← inj_exists_lem z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma abs_mem_lem_368 (f : X.functionField) : IsOpen {z | f ∈ localRing z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [schemes_curves_eq_lem_2740 hw (schemes_curves_mem_lem_258 hw), schemes_curves_eq_lem_2740 hz (schemes_curves_mem_lem_258 hz)]

end SchemesCurvesNs606

theorem ideal_eq_lem_148 : IsCoreArithmeticEqPred2554 := by
  intro _ X _
  refine ⟨fun f => ⟨SchemesCurvesNs606.abs_mem_lem_368 f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((SchemesCurvesNs606.abs_mem_lem_368 f).and (SchemesCurvesNs606.abs_mem_lem_368 f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [SchemesCurvesNs606.schemes_curves_iff_lem_58, SchemesCurvesNs606.schemes_curves_iff_lem_56, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, SchemesCurvesNs606.schemes_curves_eq_lem_2668 h a⟩
  · intro U h a z hz
    rw [← SchemesCurvesNs606.schemes_curves_eq_lem_2740 hz h, SchemesCurvesNs606.schemes_curves_iff_lem_58,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
