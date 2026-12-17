import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_746 : auxDef_733 := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.aux_sym_5632
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, aux_sym_9157, -, aux_sym_2362⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • aux_sym_6598 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : AuxNs84 Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : aux_sym_2217 Ω (n • aux_sym_6598 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : AuxNs84 Ω F) ≤ aux_sym_2217 Ω (n • aux_sym_6598 Ω s) :=
    aux_le_lem_9854 hC.aux_sym_3971 (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • aux_sym_6598 Ω s - ∑ y ∈ Y, Finsupp.single y 1 : AuxNs84 Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.aux_ne_zero_lem_266 hC.fld_1474)
  have ho : ∀ j φ, y.aux_decl_218 j (φ / y.aux_sym_350 ^ (n * low s y)) ↔ y.aux_decl_218 (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [aux_sym_9762.aux_decl_218]
    rw [y.aux_iff_lem_967 h, y.aux_iff_lem_967 (div_ne_zero h hp), y.aux_eq_lem_10546 hC.aux_sym_7194 h hp,
      y.aux_eq_lem_11419 hC.aux_sym_7194 (y.aux_ne_zero_lem_266 hC.fld_1474), y.aux_eq_lem_12895 hC.fld_1474, hE]
    omega
  have hr : ∀ φ ∈ aux_sym_2217 Ω E, y.aux_decl_218 0 (φ / y.aux_sym_350 ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.aux_sym_3971 Ω F _ _).1 h y)
  let μ₀ : aux_sym_2217 Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.aux_sym_350 ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.aux_lem_119 hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ aux_sym_2217 Ω E, μ φ = y.val (φ / y.aux_sym_350 ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : aux_sym_2217 Ω E ⊓ LinearMap.ker μ = aux_sym_2217 Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.aux_iff_lem_8 hC (hr φ h1), ho] at h2
      refine (hC.aux_sym_3971 Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.aux_sym_3971 Ω F _ _).1 h1 x
    · intro h
      have h1 := aux_le_lem_9854 hC.aux_sym_3971 (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.aux_iff_lem_8 hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.aux_sym_3971 Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ aux_sym_2217 Ω E, μ v ≠ 0
  · have hm := (aux_lem_25423 hF ht hs0 y).aux_lem_188 (k.aux_sym_5298 ht) (-n)
    have e : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s y b.1 ^ n)⁻¹) = fun b => -n * aux_sym_6360 (aux_decl_367 s y b.1) :=
      funext fun b => by rw [aux_eq_lem_503, aux_lem_27474, neg_mul]
    have := ((k.fld_260 L Ω t ht F _ _ μ (fun b => (aux_decl_367 s y b.1 ^ n)⁻¹)
      ((k.fld_761.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (aux_sym_9157 b))).2 (e ▸ hm.1)).1 fun b v aux_sym_6589 => by
        rw [hμ' v aux_sym_6589, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (aux_sym_9157 b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle aux_sym_6589)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v aux_sym_6589 => by_contra fun h' => h ⟨v, aux_sym_6589, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) aux_sym_2362
    linarith

end aux_sym_5167.AuxNs6225.Inter
