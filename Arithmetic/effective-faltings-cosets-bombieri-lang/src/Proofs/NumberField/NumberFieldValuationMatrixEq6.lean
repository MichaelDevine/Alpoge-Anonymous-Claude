module
public import Proofs.Galois.GaloisNumberFieldMatrix
public import Proofs.NumberField.NumberFieldValuationIdealEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167 aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

namespace NumberFieldValuationNs9
variable {L : Type} [Field L] [NumberField L] {w : aux_sym_7730 L} {q : ℕ}

theorem aux_eq_lem_1593 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : aux_sym_7136 w q (y * y') = aux_sym_7136 w q y + aux_sym_7136 w q y' :=
  (AuxNs5246.aux_lem_15077 L w q hw).2.1 y y' hy hy'

theorem aux_eq_lem_12639 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : aux_sym_7136 w q (y / y') = aux_sym_7136 w q y - aux_sym_7136 w q y' := by
  rw [eq_sub_iff_add_eq, ← aux_eq_lem_1593 hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem aux_le_lem_3868 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    aux_sym_7136 w q y' ≤ aux_sym_7136 w q y := by
  rw [← sub_nonneg, ← aux_eq_lem_12639 hw hy hy', ← ((AuxNs5246.aux_lem_15077 L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem sum_prod_eq_of_finset_lem_17 (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    aux_sym_7136 w q (∏ i ∈ s, y i) = ∑ i ∈ s, aux_sym_7136 w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((AuxNs5246.aux_lem_15077 L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, aux_eq_lem_1593 hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem aux_eq_zero_lem_1188 (hw : Over w q) {d : ℕ} (hd : d < q) : aux_sym_7136 w q (d.factorial : L) = 0 := by
  rw [aux_sym_7136, AuxNs5246.aux_eq_zero_lem_1744 hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem matrix_det_eq_lem_48 {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem aux_sym_6719 {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : auxDef_3566 u y ≠ 0 ∧ auxDef_2744 u y ≠ 0 := by
  fin_cases u <;> simp [auxDef_3566, auxDef_2744, h.1, sub_ne_zero, h.2.symm]

theorem of_alg_hom_lem_13 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : auxDef_3566 u (γ y) = γ (auxDef_3566 u y) := by
  fin_cases u <;> simp [auxDef_3566]

theorem aux_decl_327 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : aux_decl_536 ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem eq_of_alg_hom_lem_2 {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end NumberFieldValuationNs9
open NumberFieldValuationNs9

theorem aux_lem_25725 : auxDef_9941 := by
  classical
  intro h_step_16045 h_step_8905 h_step_2472 h_step_53140 h_step_34044 h_step_38548 L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he aux_sym_6395
  choose u hu1 hu2 hu3 using fun a => h_step_34044 L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have aux_sym_3759 : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have aux_sym_10958 := fun a => aux_sym_6719 (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (auxDef_12738 π (u a) (A a) k).aux_sym_5438 ζ x g).det =
      (∏ a, (d.factorial : L) * auxDef_2744 (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (h_step_8905 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact matrix_det_eq_lem_48 _ _
  have p0 : ∀ a, (d.factorial : L) * auxDef_2744 (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero aux_sym_3759 (aux_sym_10958 a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, aux_sym_6589⟩ := h_step_53140 L w (fun a k => (auxDef_12738 π (u a) (A a) k).aux_sym_5438 ζ x g) (hsum ▸ mul_ne_zero P0 aux_sym_6395)
  set H : Fin s → AuxNs323 d := fun a => auxDef_12738 π (u a) (A a) (κ a) with hH
  have aux_sym_3389 : ∀ a, (H a).aux_sym_363 ζ x ≠ 0 := fun a => hgen.fld_376 _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have aux_sym_6612 : ∀ a, (d.factorial : L) / (H a).aux_sym_363 ζ x ≠ 0 := fun a => div_ne_zero aux_sym_3759 (aux_sym_3389 a)
  have aux_sym_7579 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => aux_sym_6612 a
  have h_step_4656 : aux_sym_343 ζ x g H = (∏ a, (d.factorial : L) / (H a).aux_sym_363 ζ x) * (Matrix.of fun a => (H a).aux_sym_5438 ζ x g).det :=
    matrix_det_eq_lem_48 _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, h_step_4656 ▸ mul_ne_zero aux_sym_7579 hG, ?_⟩
  have h1 := aux_le_lem_3868 hw (hsum ▸ mul_ne_zero P0 aux_sym_6395) hG aux_sym_6589
  rw [hsum, aux_eq_lem_1593 hw P0 aux_sym_6395, sum_prod_eq_of_finset_lem_17 hw _ p0] at h1
  rw [h_step_4656, aux_eq_lem_1593 hw aux_sym_7579 hG, sum_prod_eq_of_finset_lem_17 hw _ aux_sym_6612]
  simp only [fun a => aux_eq_lem_1593 hw aux_sym_3759 (aux_sym_10958 a).2, fun a => aux_eq_lem_12639 hw aux_sym_3759 (aux_sym_3389 a), aux_eq_zero_lem_1188 hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have aux_sym_1032 : ∀ a j, w.valuation L (auxDef_3566 (u a) (x ((π ^ j) (A a)))) = w.valuation L (auxDef_3566 (u a) (x (A a))) :=
    fun a j => by rw [aux_decl_327 hact, of_alg_hom_lem_13, eq_of_alg_hom_lem_2 (h_step_16045 L w γ hγ.1)]
  have h_step_34861 : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).aux_sym_363 ζ x) ≤ w.valuation L (auxDef_3566 (u a) (x (A a))) := fun a => by
    simp only [hH, AuxNs323.aux_sym_363, auxDef_12738, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, aux_sym_1032]
    exact mul_le_of_le_one_left' (pow_le_one' h_step_34861 _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set aux_decl_754 : Fin s → ℝ := fun a => aux_sym_7136 w q ((H a).aux_sym_363 ζ x) - aux_sym_7136 w q (auxDef_3566 (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with h_step_36525
  have s0 : ∀ a, 0 ≤ aux_decl_754 a := fun a => by
    refine add_nonneg (sub_nonneg.2 (aux_le_lem_3868 hw (aux_sym_3389 a) (aux_sym_10958 a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).aux_sym_363 ζ x) ≠ 1 → 1 ≤ aux_decl_754 a := fun a ha => by
    have low := aux_le_lem_3868 hw (aux_sym_3389 a) (aux_sym_10958 a).1 (vb a)
    simp only [h_step_36525]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨aux_sym_7358, aux_sym_7269⟩ := h_step_2472 h_step_38548 L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ aux_sym_7136 w q ((H a).aux_sym_363 ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at aux_sym_7358
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).aux_sym_363 ζ x) := aux_sym_7358
        obtain ⟨n, hn⟩ := h_step_38548 L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < aux_sym_7136 w q ((H a).aux_sym_363 ζ x) :=
          low.lt_of_ne fun h => ha (((AuxNs5246.aux_lem_15077 L w q hw).2.2 _ (aux_sym_3389 a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine aux_sym_7269 hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (aux_sym_1032 a j).trans_le (hu1 a)) (aux_sym_3389 a)
        rw [aux_decl_327 hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : auxDef_5966 ζ x w H ≤ ∑ a, aux_decl_754 a := by
    rw [auxDef_5966]
    split_ifs with aux_sym_3246
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 aux_sym_3246
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [h_step_36525, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end aux_sym_5167.aux_sym_10678.AuxNs6472
