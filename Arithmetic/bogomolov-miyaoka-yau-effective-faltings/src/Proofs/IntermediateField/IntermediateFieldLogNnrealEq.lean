import Proofs.Valuation.ValuationTraceSubmoduleEq

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs5216

open AuxNs6291 AuxNs253 Height AuxNs4657 IntermediateField Module
open scoped Classical NNReal

namespace IntermediateFieldLogNs

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_nnreal_eq_lem {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem log_nnreal_eq_lem_2 (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-aux_sym_6360 x) := by
  rw [aux_sym_6360, neg_neg]
  rcases le_total 1 x with e | e
  · rw [log_nnreal_eq_lem le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem aux_eq_lem_233 (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem log_nnreal_lem (hM : GaloisFinrankAlgHomStruct L t) (a : Ω) : AuxNs46 fun b : aux_sym_3292 L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [log_nnreal_eq_lem_2]
  by_cases h : a = 0
  · simpa [h, aux_sym_3619, Pi.zero_def] using aux_lem_23833 (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem aux_decl_326 (hM : GaloisFinrankAlgHomStruct L t) (i : K → Ω) (A : Finset K) :
    (AuxNs46 fun b : aux_sym_3292 L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : aux_sym_3292 L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using aux_lem_23833 (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : aux_sym_3292 L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← log_nnreal_eq_lem le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (log_nnreal_lem hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => log_nnreal_eq_lem_2 x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end IntermediateFieldLogNs

open IntermediateFieldLogNs in
theorem aux_lem_19703 : auxDef_1459 := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.fld_761.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.fld_1035.aux_sym_39 hM.both A _ fun a _ => log_nnreal_lem hM (i a)
  simp only [AuxNs727.ht, aux_eq_lem_233, id]
  rw [← h2]
  exact hM.fld_1035.mono hM.both (aux_decl_326 hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (aux_decl_326 hM i A).2 b

end aux_sym_5167.AuxNs727.AuxNs5216
