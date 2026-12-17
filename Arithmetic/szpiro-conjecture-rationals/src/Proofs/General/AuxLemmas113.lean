module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_lem_33332 {ε K K' : ℝ} (h : NaturalInequalityAtInternal ε K) (hK : K ≤ K') : NaturalInequalityAtInternal ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma aux_le_lem_604 (hInt : auxDef_2113) (habc : aux_decl_844) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ auxDef_3115 ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (aux_lem_33332 hK (le_max_left _ _))⟩

theorem aux_lem_4647 (hInt : auxDef_2113) (h_step_31185 : auxDef_12689)
    (h_step_3406 : auxDef_7166) : auxDef_5013 := by
  intro habc
  refine h_step_3406 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := aux_le_lem_604 hInt habc hε
  exact ⟨K, h_step_31185 ε K hε hε' hK h⟩

theorem aux_lem_33359 (hInt : auxDef_2113) (h_step_31185 : auxDef_4039)
    (h_step_3406 : auxDef_9195) : auxDef_12230 := by
  intro habc
  refine h_step_3406 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := aux_le_lem_604 hInt habc hε
  exact ⟨K, h_step_31185 ε K hε hε' hK h⟩

theorem aux_lem_11672 (hInt : auxDef_2113) (h_step_6760 : auxDef_4039)
    (h_step_18817 : weierstrassDef_67) (h_step_31185 : auxDef_2401) (h_step_3406 : auxDef_8934) : auxDef_9450 := by
  intro habc
  refine h_step_3406 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := aux_le_lem_604 hInt habc hε
  exact ⟨K, h_step_31185 ε K hε hε' hK h_step_18817 (h_step_6760 ε K hε hε' hK h)⟩

theorem aux_lem_30455 (h_step_17875 : auxDef_9450) (h_step_40194 : auxDef_5191) :
    auxDef_5974 :=
  fun habc => h_step_40194 (h_step_17875 habc)

theorem aux_lem_30195 (h_step_17875 : auxDef_9450) (aux_sym_7634 : auxDef_3876) :
    aux_decl_844 → weierstrassDef_29 :=
  fun habc => aux_sym_7634 (h_step_17875 habc)

end AuxNs3019
