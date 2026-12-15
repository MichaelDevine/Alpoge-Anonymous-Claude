module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem combinatorics_graph_mem_lem_114 (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩

theorem combinatorics_graph_eq_lem_3552 (x : ℕ → X) (n : ℕ) :
    IsAbsPropPred60 x (n + 1) = polynomial_rings_eq_lem_2166 (IsAbsPropPred60 x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem abs_le_lem_1684 {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    IsAbsPropPred60 x n = IsAbsPropPred60 y n := by
  induction n with
  | zero => simp [IsAbsPropPred60, h 0 le_rfl]
  | succ n ih =>
    rw [combinatorics_graph_eq_lem_3552, combinatorics_graph_eq_lem_3552, ih (fun i hi => h i (by omega)), h (n + 1) le_rfl]

theorem combinatorics_graph_le_lem_194 (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := h.trans (by gcongr)
    _ = R / ((n + 1 : ℕ) + 1) := by
      push_cast
      field_simp
      ring

theorem combinatorics_graph_le_lem_2694 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (polynomial_rings_eq_lem_2166 s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 s u p hα
  rw [dist_comm p (polynomial_rings_eq_lem_2166 s u α), dist_comm p s, dist_comm p u] at core_arithmetic_mem_lem_832
  rw [dist_comm p u] at h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem combinatorics_graph_eq_lem_570 (y : X) : ConvexMeasureNs650 (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := convex_measure_exists_lem_512 (G := G) y (∑ g : G, dist (g • y) y)
    (fun g => Finset.single_le_sum (f := fun g : G => dist (g • y) y)
      (fun _ _ => dist_nonneg) (Finset.mem_univ g))
  exact abs_le_lem_1574 ⟨p, MulAction.mem_fixedPoints.2 hp⟩

theorem combinatorics_graph_eq_lem_4064 (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← MulAction.mem_fixedPoints.1 (abelian_heights_mem_of_submodule_lem_2 (combinatorics_graph_eq_lem_570 (G := G) y) y) g]
  exact _root_.dist_smul g _ _

theorem combinatorics_graph_prop_of_card_sum_lem_2 (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hb := sum_le_lem_1230 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [hc.ne']) s
  rw [card_eq_lem_222] at hb
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), combinatorics_graph_eq_lem_4064,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, one_div] at hb
  rwa [mul_inv_cancel_left₀ hc.ne', ← div_eq_inv_mul, le_div_iff₀' hc] at hb

theorem card_le_of_sum_lem_12 (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (polynomial_rings_eq_lem_2166 s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have hsum := Finset.sum_le_sum (s := .univ) fun (g : G) _ =>
    convex_measure_le_lem_3406 s (g • y) (proj (MulAction.fixedPoints G X) y) hα
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), combinatorics_graph_eq_lem_4064,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  nlinarith [mul_le_mul_of_nonneg_left (combinatorics_graph_prop_of_card_sum_lem_2 (G := G) y s)
    (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

def IsCombinatoricsGraphLtPred20 (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  IsAbsPropPred60 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem combinatorics_graph_eq_lem_1784 (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    IsCombinatoricsGraphLtPred20 y (Fin.snoc g a : Fin (n + 2) → G) = polynomial_rings_eq_lem_2166 (IsCombinatoricsGraphLtPred20 y g) (a • y) (1 / (n + 2)) := by
  rw [IsCombinatoricsGraphLtPred20, IsCombinatoricsGraphLtPred20, combinatorics_graph_eq_lem_3552]
  congr 1
  · exact abs_le_lem_1684 _ fun i hi => by
      simp [Fin.snoc, show i < n + 1 by omega, show i ≤ n + 1 by omega]
  · simp [Fin.snoc]

theorem card_sum_le_lem_162 (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (IsCombinatoricsGraphLtPred20 y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤
        dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [IsCombinatoricsGraphLtPred20, IsAbsPropPred60, combinatorics_graph_eq_lem_4064, hc.ne']
  | succ n ih =>
    refine combinatorics_graph_le_lem_194 n ih ?_
    have hS := Finset.sum_le_sum (s := .univ) fun (g : Fin (n + 1) → G) _ =>
      card_le_of_sum_lem_12 (G := G) y (IsCombinatoricsGraphLtPred20 y g) (combinatorics_graph_mem_lem_114 n)
    simp only [← combinatorics_graph_eq_lem_1784] at hS
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right,
      div_le_iff₀ (by positivity)]
    refine hS.trans (le_of_eq ?_)
    simp [← Finset.mul_sum, Finset.sum_add_distrib]
    field_simp
    ring

end Orbit
end CoreArithmeticNs176
end PlacedTensorLiouville
