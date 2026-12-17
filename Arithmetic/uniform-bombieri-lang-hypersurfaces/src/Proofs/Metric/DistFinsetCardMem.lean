module

public import Proofs.Measure.MeasureTendstoNhdsLe4

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs355
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem aux_mem_lem_763 (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem aux_eq_lem_9579 (x : ℕ → X) (n : ℕ) :
    auxDef_12919 x (n + 1) = aux_sym_3431 (auxDef_12919 x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem aux_eq_lem_11645 {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : auxDef_12919 x n = auxDef_12919 y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [aux_eq_lem_9579, aux_eq_lem_9579, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem aux_le_lem_686 (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem dist_le_lem_336 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (aux_sym_3431 s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := dist_le_lem_306 s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem aux_lem_3498 (y : X) : AuxNs2133 (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := aux_lem_31132 (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact aux_lem_21884 ⟨p, hp⟩

theorem dist_lem_13 (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← aux_sym_5184 (aux_lem_3498 (G := G) y) y g, dist_smul]

theorem dist_card_le_lem_4 (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := dist_sum_le_lem_30 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [finset_card_lem_3, dist_comm (proj _ y), dist_lem_13, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem dist_card_le_lem_10 (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (aux_sym_3431 s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (aux_sym_3431 s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := dist_le_lem_306 s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist_lem_13] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (dist_card_le_lem_4 (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def auxDef_7999 (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  auxDef_12919 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem aux_eq_lem_5033 (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    auxDef_7999 y (Fin.snoc g a : Fin (n + 2) → G) = aux_sym_3431 (auxDef_7999 y g) (a • y) (1 / (n + 2)) := by
  rw [auxDef_7999, aux_eq_lem_9579, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine aux_eq_lem_11645 n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

theorem dist_card_le_lem_12 (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (auxDef_7999 y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : auxDef_7999 y g = g 0 • y := rfl
    simp [first, dist_lem_13, card.ne']
  | succ n ih =>
    refine aux_le_lem_686 n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      dist_card_le_lem_10 (G := G) y (auxDef_7999 y g) (aux_mem_lem_763 n)
    simp only [← aux_eq_lem_5033] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end AuxNs355
end aux_sym_4249
