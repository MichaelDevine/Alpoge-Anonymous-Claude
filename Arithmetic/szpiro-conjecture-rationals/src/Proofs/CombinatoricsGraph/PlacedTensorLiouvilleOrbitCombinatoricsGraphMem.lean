module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMem

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem combinatorics_graph_mem_lem_114 (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem combinatorics_graph_eq_lem_3552 (x : ℕ → X) (n : ℕ) :
    IsAbsPropPred60 x (n + 1) = polynomial_rings_eq_lem_2166 (IsAbsPropPred60 x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem abs_le_lem_1684 {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : IsAbsPropPred60 x n = IsAbsPropPred60 y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [combinatorics_graph_eq_lem_3552, combinatorics_graph_eq_lem_3552, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem combinatorics_graph_le_lem_194 (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem combinatorics_graph_le_lem_2694 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (polynomial_rings_eq_lem_2166 s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := convex_measure_le_lem_3406 s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem combinatorics_graph_eq_lem_570 (y : X) : ConvexMeasureNs650 (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := convex_measure_exists_lem_512 (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact abs_le_lem_1574 ⟨p, hp⟩

theorem combinatorics_graph_eq_lem_4064 (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← abelian_heights_mem_of_submodule_lem_2 (combinatorics_graph_eq_lem_570 (G := G) y) y g, dist_smul]

theorem combinatorics_graph_prop_of_card_sum_lem_2 (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := sum_le_lem_1230 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [card_eq_lem_222, dist_comm (proj _ y), combinatorics_graph_eq_lem_4064, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem card_le_of_sum_lem_12 (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (polynomial_rings_eq_lem_2166 s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (polynomial_rings_eq_lem_2166 s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := convex_measure_le_lem_3406 s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), combinatorics_graph_eq_lem_4064] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (combinatorics_graph_prop_of_card_sum_lem_2 (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def IsCombinatoricsGraphLtPred20 (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  IsAbsPropPred60 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem combinatorics_graph_eq_lem_1784 (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    IsCombinatoricsGraphLtPred20 y (Fin.snoc g a : Fin (n + 2) → G) = polynomial_rings_eq_lem_2166 (IsCombinatoricsGraphLtPred20 y g) (a • y) (1 / (n + 2)) := by
  rw [IsCombinatoricsGraphLtPred20, combinatorics_graph_eq_lem_3552, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine abs_le_lem_1684 n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

theorem card_sum_le_lem_162 (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (IsCombinatoricsGraphLtPred20 y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : IsCombinatoricsGraphLtPred20 y g = g 0 • y := rfl
    simp [first, combinatorics_graph_eq_lem_4064, card.ne']
  | succ n ih =>
    refine combinatorics_graph_le_lem_194 n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      card_le_of_sum_lem_12 (G := G) y (IsCombinatoricsGraphLtPred20 y g) (combinatorics_graph_mem_lem_114 n)
    simp only [← combinatorics_graph_eq_lem_1784] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end CoreArithmeticNs176
end PlacedTensorLiouville
