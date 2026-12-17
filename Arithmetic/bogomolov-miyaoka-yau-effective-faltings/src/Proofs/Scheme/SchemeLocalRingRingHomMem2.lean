import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace aux_sym_6782

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma aux_sym_6306 {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma alg_hom_lem_148 {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma alg_hom_lem_142 {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma aux_injective_lem_2 (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma alg_hom_iff_lem_11 {z : X} (a : X.presheaf.stalk z) :
    AuxNs5534 z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨aux_sym_8036, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (aux_injective_lem_2 z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := aux_sym_8036
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (aux_injective_lem_2 z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma aux_iff_lem_504 {z : X} (a : X.presheaf.stalk z) :
    AuxNs4283 z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← aux_injective_lem_2 z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma aux_mem_lem_2351 (f : X.functionField) : IsOpen {z | f ∈ aux_sym_5398 z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [alg_hom_lem_148 hw (aux_sym_6306 hw), alg_hom_lem_148 hz (aux_sym_6306 hz)]

end aux_sym_6782

theorem aux_lem_9830 : auxDef_12014 := by
  intro _ X _
  refine ⟨fun f => ⟨aux_sym_6782.aux_mem_lem_2351 f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((aux_sym_6782.aux_mem_lem_2351 f).and (aux_sym_6782.aux_mem_lem_2351 f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [aux_sym_6782.alg_hom_iff_lem_11, aux_sym_6782.aux_iff_lem_504, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, aux_sym_6782.alg_hom_lem_142 h a⟩
  · intro U h a z hz
    rw [← aux_sym_6782.alg_hom_lem_148 hz h, aux_sym_6782.alg_hom_iff_lem_11,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end aux_sym_5167.AuxNs2369.AuxNs409
