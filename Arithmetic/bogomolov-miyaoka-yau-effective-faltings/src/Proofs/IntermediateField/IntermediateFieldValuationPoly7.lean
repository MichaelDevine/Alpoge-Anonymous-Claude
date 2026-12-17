import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

private theorem alg_hom_lem_114 (hC : AuxNs2638) (y : aux_sym_9762 Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.aux_decl_218 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.aux_decl_218 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have aux_sym_8036 : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.aux_iff_lem_967 aux_sym_8036, y.aux_eq_lem_10546 hC.aux_sym_7194 hc' hd, hC.fld_124 Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem alg_hom_lem_144 (hC : AuxNs2638) (y : aux_sym_9762 Ω F) (c q : Ω) {x : F}
    (hx : ¬y.aux_decl_218 0 x) : y.aux_decl_218 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.aux_decl_218 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.aux_sym_3120 Ω F y 0 _ _ h (y.aux_sym_1816 hC.fld_124 q)
    rwa [sub_add_cancel] at h2)
  have aux_sym_6653 : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.aux_iff_lem_967 aux_sym_6653] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.aux_eq_lem_10546 hC.aux_sym_7194 hc' aux_sym_6653, hC.fld_124 Ω F y c hc]
  omega

private theorem alg_hom_eq_lem_248 (hC : AuxNs2638) (y : aux_sym_9762 Ω F) (c q : Ω) {x : F}
    (hx : y.aux_decl_218 0 x) (hq : y.val x ≠ q) :
    y.aux_decl_218 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have h_step_27979 : y.aux_decl_218 0 (x - algebraMap Ω F q) :=
    y.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hx (y.aux_sym_1816 hC.fld_124 q)
  have h_step_21337 : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.aux_sym_1310 hC.aux_sym_7926 hx
  have aux_sym_8036 : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have h_step_7558 : ∀ d : F, y.aux_decl_218 1 d → y.val d = 0 := fun d hd =>
    y.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (by rwa [map_zero, sub_zero])
  have aux_sym_6653 : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply aux_sym_8036
    rw [← h_step_21337, h0]
    exact h_step_7558 0 (Or.inl rfl)
  have h_step_26621 : y.aux_sym_61 (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.aux_sym_61 (x - algebraMap Ω F q) := (y.aux_iff_lem_967 aux_sym_6653).mp h_step_27979
    by_contra hne'
    have h1 : y.aux_decl_218 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact aux_sym_8036 (h_step_21337 ▸ h_step_7558 _ h1)
  have aux_sym_1561 : y.aux_decl_218 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.aux_eq_lem_10546 hC.aux_sym_7194 hc' aux_sym_6653, hC.fld_124 Ω F y c hc, h_step_26621]; norm_num)
  refine ⟨aux_sym_1561, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ aux_sym_6653
  have h3 := y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 aux_sym_1561 h_step_27979
  rw [hmul, y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, h_step_21337] at h3
  rw [eq_div_iff aux_sym_8036]
  exact h3.symm

private theorem sum_eq_of_finset_lem_21 (hC : AuxNs2638) (y : aux_sym_9762 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.aux_decl_218 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (h j (Finset.mem_insert_self j s))
        (y.sum_mem_of_finset_lem_38 hC.aux_sym_3120 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem ne_of_valuation_nnreal_lem_2 {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : ValuationNnrealFinsetStruct b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (aux_sym_8036 : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.aux_sym_3399 π hπ π' hπ' aux_sym_8036
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem aux_lem_23545 : auxDef_3510 := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have aux_sym_1515 := fun {d : F} {c : Ω} (h : y.aux_decl_218 1 (d - algebraMap Ω F c)) =>
    y.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra h_step_52772
    have h_step_53621 : y.val x = p π := aux_sym_1515 (alg_hom_lem_114 hC y (hc π hπ) h_step_52772)
    have h_step_12352 : ∀ π' ∈ B.offDiag.erase π, y.aux_decl_218 0 (algHomDef_5 x p π') := by
      intro π' hπ'
      obtain ⟨aux_sym_8036, h_step_26752⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have h_step_46949 : y.val x = p π' := aux_sym_1515 (alg_hom_lem_114 hC y (hc π' h_step_26752) h')
      exact ne_of_valuation_nnreal_lem_2 hp h_step_26752 hπ aux_sym_8036 (h_step_46949.symm.trans h_step_53621)
    apply h_step_52772
    have hsplit : algHomDef_5 x p π = (∑ π ∈ B.offDiag, algHomDef_5 x p π) - ∑ π' ∈ B.offDiag.erase π, algHomDef_5 x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (algHomDef_5 x p) hπ]
      ring
    rw [hsplit]
    exact y.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hS (y.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ 0 _ h_step_12352)
  · by_cases hx0 : y.aux_decl_218 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.aux_decl_218 0 (algHomDef_5 x p π) ∧
          y.val (algHomDef_5 x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine alg_hom_eq_lem_248 hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [sum_eq_of_finset_lem_21 hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.aux_decl_218 1 (∑ π ∈ B.offDiag, algHomDef_5 x p π) :=
        y.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ 1 _ fun π _ => alg_hom_lem_144 hC y _ _ hx0
      refine ⟨y.aux_lem_27824 (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, algHomDef_5 x p π) = 0 := aux_sym_1515 (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end aux_sym_5167.AuxNs6291.AuxNs6813
