import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldMvpolyPolyNeZero4

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4033.aux_sym_7037

theorem aux_sym_10644.val {K ι : Type} [Field K] [Fintype ι] {b : ℕ} {y : ι → K} {t : K} (h : aux_sym_4033.aux_sym_7037.Val b y t) (v : AbsoluteValue K ℝ) :
    v t ≤ ((Fintype.card ι + 1) ^ b * b : ℕ) * (∏ a, max (v (y a)) 1) ^ b ∧ (IsNonarchimedean v → v t ≤ (∏ a, max (v (y a)) 1) ^ b) := by
  classical
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := h
  have e : aeval y (aux_decl_54 a) = ∑ w, (a w : K) * ∏ j, (w j).elim 1 y := by
    have u : ∀ o : Option ι, aeval y (o.elim 1 X : MvPolynomial ι ℤ) = o.elim 1 y := fun o => by cases o <;> simp
    simp only [aux_decl_54, map_sum, map_mul, map_prod, eq_intCast, map_intCast, u]
  have o : ∀ s : Finset ι, 1 ≤ ∏ a ∈ s, max (v (y a)) 1 := fun s => Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => le_max_right _ _
  have m : ∀ w : Fin b → Option ι, v (∏ j, (w j).elim 1 y) ≤ (∏ a, max (v (y a)) 1) ^ b := fun w => by
    rw [map_prod, ← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => ?_
    cases w j with
    | none => exact v.map_one.trans_le (o _)
    | some i =>
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (le_max_left _ 1).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (o _))
  rw [e]
  refine ⟨(aux_sym_4033.aux_sym_7037.AuxNs4347.aux_decl_198 v a ha _ m).trans_eq ?_, fun n => aux_sym_4033.aux_sym_7037.AuxNs4347.aux_lem_123 n a (pow_nonneg (zero_le_one.trans (o _)) b) _ m⟩
  simp [mul_assoc]

theorem aux_lem_19960 : AuxStruct3 → AuxStruct338 → numberFieldFinrankSumDef_3 := fun _ e => by
  refine ⟨fun σ => (σ + 1) ^ σ * σ, ((e.fld_1204 (fun σ => (σ + 1) ^ σ) id).2 ((e.fld_1204 Nat.succ id).2 .succ .id).2.2.1 .id).2.1, ?_⟩
  rintro σ k T K _ _ y x l ⟨s, s0, p, q⟩
  have c1 : (Fintype.card (Fin T) + 1) ^ k * k ≤ (σ + 1) ^ σ * σ := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))) (by omega)
  have c2 : k ≤ (σ + 1) ^ σ * σ := (Nat.le_mul_of_pos_left k (by positivity)).trans c1
  beta_reduce
  generalize (σ + 1) ^ σ * σ = c at c1 c2 ⊢
  have m : ∀ v : AbsoluteValue K ℝ, v s * max (v x) 1 = max (v (s * x)) (v s) := fun v => by rw [mul_max_of_nonneg _ _ (v.nonneg s), mul_one, map_mul]
  have := aux_sym_4033.aux_sym_7037.AuxNs4347.aux_sym_7617 (u := x) y k c s0 (fun v => (m v).trans_le ((max_le (aux_sym_10644.val q v).1 (aux_sym_10644.val p v).1).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 c1).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (by positivity))))
    fun v n => (m v).trans_le (max_le ((aux_sym_10644.val q v).2 n) ((aux_sym_10644.val p v).2 n))
  rw [NumberField.totalWeight_eq_finrank] at this
  have t := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 c2) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Height.zero_le_logHeight₁ (y i))
  linarith
end aux_sym_7646.E
