import Proofs.NumberField.NumberFieldPlaceMvpoly67

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.One.MvpolyCoeffNs
open MvPolynomial aux_sym_349 aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306

theorem aux_sym_2272 {r : ℕ} (f : aux_sym_371 r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem aux_lem_27685 {r : ℕ} (q : AuxNs4792 r) : 0 < aux_sym_257 r q ∧ aux_sym_257 r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem aux_sym_9480 (t : ℕ) : 324 ≤ aux_sym_5647 t ^ 2 ∧
    aux_sym_4230 (auxDef_9730 3 (aux_decl_250 t)) * aux_decl_250 t ≤ auxDef_79 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ∧
    auxDef_79 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ≤ auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ∧
    1 ≤ auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ∧
    20 * aux_sym_5647 t ^ 2 * auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ≤ aux_sym_327 t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ aux_sym_5647 t by unfold aux_sym_5647 auxDef_4097; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold auxDef_12073 auxDef_79 aux_sym_4230 auxDef_10092
  exact Nat.succ_le_of_lt (by positivity)

theorem aux_le_lem_2631 (t : ℕ) : 20 * aux_sym_5647 t ^ 2 ≤ aux_sym_327 t :=
  (Nat.le_mul_of_pos_right _ (aux_sym_9480 t).2.2.2.1).trans (aux_sym_9480 t).2.2.2.2

theorem aux_le_lem_1310 (t : ℕ) (q : AuxNs4792 (aux_sym_5647 t)) : 0 < aux_sym_257 (aux_sym_5647 t) q ∧ aux_sym_257 (aux_sym_5647 t) q ≤ aux_sym_327 t := by
  have h₁ := aux_lem_27685 q
  have h₂ := aux_le_lem_2631 t
  have h₃ := (aux_sym_9480 t).1
  omega

theorem aux_le_lem_4282 (t : ℕ) : auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ≤ aux_sym_327 t :=
  (Nat.le_mul_of_pos_left _ (by have := (aux_sym_9480 t).1; omega)).trans (aux_sym_9480 t).2.2.2.2

theorem aux_sym_2026 (t : ℕ) (f : aux_sym_371 (aux_sym_5647 t)) : f.aux_sym_5421 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) ≤ aux_sym_327 t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := aux_sym_9480 t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (aux_sym_2272 f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem coeff_le_lem_15 {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem aux_lem_11544 (t : ℕ) (q : AuxNs4792 (aux_sym_5647 t)) {n : ℕ} (hn : n ≤ aux_sym_327 t) :
    AuxNs2025 (aux_sym_327 t) (aux_sym_257 (aux_sym_5647 t)) (X q ^ n) (n * aux_sym_257 (aux_sym_5647 t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (coeff_le_lem_15 _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (aux_le_lem_1310 t q).2

theorem aux_lem_12218 (t : ℕ) (f : aux_sym_371 (aux_sym_5647 t)) :
    AuxNs2025 (aux_sym_327 t) (aux_sym_257 (aux_sym_5647 t)) f.aux_sym_282 (f.aux_sym_257 2 + 1) := by
  have h₁ := aux_le_lem_2631 t
  have h₂ := (aux_sym_9480 t).1
  have h₃ := aux_sym_2272 f
  have h₄ : f.aux_sym_257 2 ≤ 12 * aux_sym_5647 t ^ 2 + 9 := (aux_lem_27685 (.inr (f, 2))).2
  have hw : f.e * f.aux_sym_257 0 + f.aux_sym_257 1 = f.aux_sym_257 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show aux_sym_5647 t * 1 + 2 = aux_sym_5647 t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.aux_sym_282 = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-aux_sym_196 f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [aux_sym_371.aux_sym_282, aux_sym_215, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have aux_sym_5102 : |-aux_sym_196 f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [aux_sym_196]
  have aux_sym_8921 : ∀ (x y : AuxNs4792 (aux_sym_5647 t)) (i : ℕ) (c : ℤ), i + 1 ≤ aux_sym_327 t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ aux_sym_327 t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : AuxNs4792 (aux_sym_5647 t)) (i : ℕ) (c : ℤ), i * aux_sym_257 (aux_sym_5647 t) x + aux_sym_257 (aux_sym_5647 t) y = f.aux_sym_257 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (aux_sym_257 (aux_sym_5647 t)) (f.aux_sym_257 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (aux_sym_8921 _ _ _ _ (by omega)) (aux_sym_8921 _ _ _ _ (by omega)))) (aux_sym_8921 _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (coeff_le_lem_15 _ a (by simp))
    (coeff_le_lem_15 _ a aux_sym_5102)) (coeff_le_lem_15 _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ aux_sym_327 t by omega))

end aux_sym_5167.Flat.One.MvpolyCoeffNs
