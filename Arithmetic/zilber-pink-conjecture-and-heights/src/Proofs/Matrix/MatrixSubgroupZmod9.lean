import Proofs.Matrix.MatrixDetTrace40
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.R
open Matrix aux_sym_6671.L
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open scoped Kronecker
variable {n : ℕ} {L : MatrixSumStruct n} {y z : aux_sym_3583 n ℝ}

theorem aux_sym_27 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (aux_sym_1814 : auxDef_11512) : auxDef_12687 := fun D => by
  obtain ⟨c, hc, H⟩ := aux_lem_14144 aux_sym_3555 aux_sym_1247 D.n
  choose P χ w using fun y : D.X => H _ (aux_sym_122.aux_lem_24295 y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * aux_sym_1872 D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → aux_sym_10576 D.L (P a * (P b)⁻¹).1 := fun a b e => aux_iff_lem_423.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => aux_lem_29620 (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z aux_sym_7014 aux_sym_619 aux_sym_2634 using fun y => aux_sym_1814 _ _ _ D.mem _ ((h1 y).aux_sym_8060 (aux_eq_lem_10532 _).1 D.mem)
  have aux_sym_6603 := fun y => (aux_sym_2634 y).symm ▸ exp_mem_lem_9 (Y y) (mem_connectedComponentIn (aux_sym_7014 y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((aux_eq_lem_15369 aux_sym_7098 aux_sym_4813 D hc).prod ((aux_sym_818 D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨aux_sym_7014 y, aux_sym_619 y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, aux_sym_7858⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (aux_eq_lem_10532 (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : aux_sym_7426 ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := aux_mem_lem_1555 (h1 x) (aux_eq_lem_10532 _).1 D.mem (aux_sym_6603 x) (e2 ▸ aux_sym_6603 ⟨y, hy⟩)
    rwa [mulVec_mulVec, matrixDef_73, ← aux_eq_lem_4990, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have aux_sym_1524 : auxDef_4889 D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => aux_mem_lem_1171 (aux_lem_29620 a) i D.mem m h) fun v h =>
      ⟨_, aux_mem_lem_1555 (aux_lem_29620 a) i D.mem m h, by rw [aux_sym_47, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨aux_sym_1524, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    aux_sym_122.aux_sym_7798 aux_sym_1524 hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun aux_sym_7858 p) k).symm) _
  · have e : aux_sym_7426 ℝ (P x) = aux_sym_7426 ℝ (P x * (P ⟨y, hy⟩)⁻¹) * aux_sym_7426 ℝ (P ⟨y, hy⟩) := by rw [← aux_eq_lem_4990, inv_mul_cancel_right]
    have k := (aux_lem_29620 a).aux_sym_9261 i
    have t := (aux_lem_29620 a).aux_sym_2332 (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (aux_sym_7426 ℝ (P x))ᵀ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L (matrixDef_73 _ *ᵥ y)) * aux_sym_7426 ℝ (P x) = (aux_sym_7426 ℝ _)ᵀ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) * aux_sym_7426 ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, matrixDef_73]
    rw [← mul_assoc (aux_sym_7426 ℝ _⁻¹), (aux_eq_lem_10532 _).2, one_mul]

end aux_sym_6671.R
