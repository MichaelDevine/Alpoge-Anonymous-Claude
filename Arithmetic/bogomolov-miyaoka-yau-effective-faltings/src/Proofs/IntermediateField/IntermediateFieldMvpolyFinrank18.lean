import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs2806

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (hC : AuxNs2638)

def submoduleLinearMapRingHomDef_3 (E : AuxNs84 Ω F) (Z : Finset (aux_sym_9762 Ω F)) : aux_sym_2217 Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.aux_sym_350 ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (aux_lem_6926 hC a.2 P.1)
      (aux_lem_6926 hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.1.aux_sym_1816 hC.fld_124 c)
      (aux_lem_6926 hC a.2 P.1), P.1.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    simp

include hC in
theorem aux_eq_lem_13174 (P : aux_sym_9762 Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.aux_sym_61 (a * P.aux_sym_350 ^ n) = P.aux_sym_61 a + n := by
  rw [hC.aux_sym_7194 Ω F P a _ ha (zpow_ne_zero n (P.aux_ne_zero_lem_266 hC.fld_1474)),
    P.aux_eq_lem_11419 hC.aux_sym_7194 (P.aux_ne_zero_lem_266 hC.fld_1474), P.aux_eq_lem_12895 hC.fld_1474, mul_one]

include hC in
theorem aux_iff_lem_631 (P : aux_sym_9762 Ω F) (a : F) (n : ℤ) :
    P.aux_decl_218 1 (a * P.aux_sym_350 ^ n) ↔ P.aux_decl_218 (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, aux_sym_9762.aux_decl_218]
  have h0 : a * P.aux_sym_350 ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.aux_ne_zero_lem_266 hC.fld_1474))
  rw [P.aux_iff_lem_967 h0, P.aux_iff_lem_967 ha, aux_eq_lem_13174 hC P ha]
  omega

omit [AuxNs699 Ω F] in
theorem finsupp_sum_eq_of_finset_lem_4 (Z : Finset (aux_sym_9762 Ω F)) (Q : aux_sym_9762 Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : AuxNs84 Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end AuxNs2806

theorem AuxNs2806 : auxDef_3349 := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.fld_1753 Ω F E
  obtain ⟨ev, aux_sym_398⟩ := LinearMap.exists_extend (AuxNs2806.submoduleLinearMapRingHomDef_3 hC E Z)
  have aux_sym_1515 : ∀ a ∈ aux_sym_2217 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.aux_sym_350 ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) aux_sym_398
    simpa [AuxNs2806.submoduleLinearMapRingHomDef_3] using this
  set D : AuxNs84 Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have aux_sym_8921 : (E - D).aux_sym_377 = E.aux_sym_377 - Z.card := by rw [AuxNs84.aux_lem_22815, hD, card_finsupp_eq_of_finset_lem]
  have aux_sym_5181 : aux_sym_2217 Ω E ⊓ LinearMap.ker ev = aux_sym_2217 Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨h_step_52434, hk⟩
      have hk : ev a = 0 := hk
      have h_step_52434 : a ∈ aux_sym_2217 Ω E := h_step_52434
      rw [hC.aux_sym_3971 Ω F] at h_step_52434 ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, AuxNs2806.finsupp_sum_eq_of_finset_lem_4]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← AuxNs2806.aux_iff_lem_631 hC]
        have h0 : Q.val (a * Q.aux_sym_350 ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [aux_sym_1515 a ((hC.aux_sym_3971 Ω F E a).mpr h_step_52434)] at this
        have := Q.aux_sym_1310 hC.aux_sym_7926 (aux_lem_6926 hC ((hC.aux_sym_3971 Ω F E a).mpr h_step_52434) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact h_step_52434 Q
    · intro ha
      have h_step_52434 : a ∈ aux_sym_2217 Ω E := by
        rw [hC.aux_sym_3971 Ω F] at ha ⊢
        intro Q
        refine Q.aux_lem_27824 ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, AuxNs2806.finsupp_sum_eq_of_finset_lem_4]
        split_ifs <;> omega
      refine ⟨h_step_52434, ?_⟩
      show ev a = 0
      funext P
      rw [aux_sym_1515 a h_step_52434 P, Pi.zero_apply]
      apply P.1.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      rw [map_zero, sub_zero, AuxNs2806.aux_iff_lem_631 hC]
      have := (hC.aux_sym_3971 Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, AuxNs2806.finsupp_sum_eq_of_finset_lem_4, if_pos P.2] at this
  refine ⟨ev, aux_sym_1515, aux_sym_5181, fun h => ?_, aux_sym_8921⟩
  have := hC.fld_1753 Ω F (E - D)
  have hE := hC.fld_1690 Ω F E (by omega)
  have h_step_42058 := hC.fld_1690 Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (aux_sym_2217 Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (aux_sym_2217 Ω E))) =
      Module.finrank Ω (aux_sym_2217 Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← aux_sym_5181, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end aux_sym_5167.AuxNs6225.AuxNs4727
