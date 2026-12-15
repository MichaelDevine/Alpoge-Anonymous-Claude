import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

private theorem artin_galois_prop_lem_1736 (hC : LinearRecurrenceNs64) (y : Place Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.suppSumProdDef 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.suppSumProdDef 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have coeff_ne_zero_of_val_lem : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem, y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hc' hd, hC.val_fld_270 Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem artin_galois_prop_lem_2068 (hC : LinearRecurrenceNs64) (y : Place Ω F) (c q : Ω) {x : F}
    (hx : ¬y.suppSumProdDef 0 x) : y.suppSumProdDef 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.suppSumProdDef 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.artinGaloisDef_482 Ω F y 0 _ _ h (y.artin_galois_eq_lem_1500 hC.val_fld_270 q)
    rwa [sub_add_cancel] at h2)
  have core_arithmetic_exists_lem_828 : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.matrix_linear_iff_lem_570 core_arithmetic_exists_lem_828] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hc' core_arithmetic_exists_lem_828, hC.val_fld_270 Ω F y c hc]
  omega

private theorem artin_galois_eq_lem_6430 (hC : LinearRecurrenceNs64) (y : Place Ω F) (c q : Ω) {x : F}
    (hx : y.suppSumProdDef 0 x) (hq : y.val x ≠ q) :
    y.suppSumProdDef 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have h_step_hyp_31728 : y.suppSumProdDef 0 (x - algebraMap Ω F q) :=
    y.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hx (y.artin_galois_eq_lem_1500 hC.val_fld_270 q)
  have h_step_hyp_24076 : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.matrix_linear_prop_lem_254 hC.val_fld_4816 hx
  have coeff_ne_zero_of_val_lem : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have h_step_hyp_8582 : ∀ d : F, y.suppSumProdDef 1 d → y.val d = 0 := fun d hd =>
    y.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (by rwa [map_zero, sub_zero])
  have core_arithmetic_exists_lem_828 : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem
    rw [← h_step_hyp_24076, h0]
    exact h_step_hyp_8582 0 (Or.inl rfl)
  have h_step_hyp_30152 : y.nat_deg_exists_lem (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.nat_deg_exists_lem (x - algebraMap Ω F q) := (y.matrix_linear_iff_lem_570 core_arithmetic_exists_lem_828).mp h_step_hyp_31728
    by_contra hne'
    have h1 : y.suppSumProdDef 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact coeff_ne_zero_of_val_lem (h_step_hyp_24076 ▸ h_step_hyp_8582 _ h1)
  have IsSumExistsPred28 : y.suppSumProdDef 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hc' core_arithmetic_exists_lem_828, hC.val_fld_270 Ω F y c hc, h_step_hyp_30152]; norm_num)
  refine ⟨IsSumExistsPred28, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ core_arithmetic_exists_lem_828
  have h3 := y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 IsSumExistsPred28 h_step_hyp_31728
  rw [hmul, y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, h_step_hyp_24076] at h3
  rw [eq_div_iff coeff_ne_zero_of_val_lem]
  exact h3.symm

private theorem sum_mem_lem_282 (hC : LinearRecurrenceNs64) (y : Place Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.suppSumProdDef 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (h j (Finset.mem_insert_self j s))
        (y.sum_mem_lem_1008 hC.artinGaloisDef_482 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem artin_galois_ne_lem_168 {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : CoreArithmeticStruct260 b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (coeff_ne_zero_of_val_lem : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.log_eventually_lem_8 π hπ π' hπ' coeff_ne_zero_of_val_lem
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem artin_galois_ne_zero_lem_616 : IsArtinGaloisEqPred574 := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have zmodDef_48 := fun {d : F} {c : Ω} (h : y.suppSumProdDef 1 (d - algebraMap Ω F c)) =>
    y.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra h_step_hyp_59630
    have h_step_hyp_60578 : y.val x = p π := zmodDef_48 (artin_galois_prop_lem_1736 hC y (hc π hπ) h_step_hyp_59630)
    have h_prod_mem_hyp_4 : ∀ π' ∈ B.offDiag.erase π, y.suppSumProdDef 0 (coreArithmeticDef_40 x p π') := by
      intro π' hπ'
      obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_30308⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have h_step_hyp_53042 : y.val x = p π' := zmodDef_48 (artin_galois_prop_lem_1736 hC y (hc π' h_step_hyp_30308) h')
      exact artin_galois_ne_lem_168 hp h_step_hyp_30308 hπ coeff_ne_zero_of_val_lem (h_step_hyp_53042.symm.trans h_step_hyp_60578)
    apply h_step_hyp_59630
    have hsplit : coreArithmeticDef_40 x p π = (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π) - ∑ π' ∈ B.offDiag.erase π, coreArithmeticDef_40 x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (coreArithmeticDef_40 x p) hπ]
      ring
    rw [hsplit]
    exact y.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hS (y.sum_mem_lem_1008 hC.artinGaloisDef_482 _ 0 _ h_prod_mem_hyp_4)
  · by_cases hx0 : y.suppSumProdDef 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.suppSumProdDef 0 (coreArithmeticDef_40 x p π) ∧
          y.val (coreArithmeticDef_40 x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine artin_galois_eq_lem_6430 hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.sum_mem_lem_1008 hC.artinGaloisDef_482 _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [sum_mem_lem_282 hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.suppSumProdDef 1 (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π) :=
        y.sum_mem_lem_1008 hC.artinGaloisDef_482 _ 1 _ fun π _ => artin_galois_prop_lem_2068 hC y _ _ hx0
      refine ⟨y.sum_mem_lem_1812 (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, coreArithmeticDef_40 x p π) = 0 := zmodDef_48 (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
