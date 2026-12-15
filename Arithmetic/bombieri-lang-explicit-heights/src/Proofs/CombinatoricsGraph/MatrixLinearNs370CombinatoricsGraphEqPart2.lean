module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370CardZmodEq

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace MatrixLinearNs2276
open ConvexMeasureNs2026 ConvexMeasureNs2026.MatrixLinearNs2276 CoreArithmeticNs170.Sub ConvexMeasureNs826 PolynomialRingsNs662 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : Plane p M) {n : ℕ}

theorem combinatorics_graph_eq_zero_lem_500 : P.E n ≤ log_card_sum_le_lem P n 0 := fun _ hx =>
  ⟨hx, (matrix_linear_iff_lem_502 _ _).2 fun m => by simpa using ((combinatorics_graph_iff_lem_114 P).1 hx).1 m⟩

theorem combinatorics_graph_eq_zero_lem_392 {x : CombinatoricsGraphNs4 n → M.W} (hx : x ∈ (log_card_sum_le_lem P n (n + 1)).1) {m : CombinatoricsGraphNs4 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (matrix_linear_iff_lem_502 _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (submodule_iff_lem_2.1 this) ()

theorem abs_lt_lem_112 : log_card_sum_le_lem P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => submodule_iff_lem_2.2 <| funext fun m =>
  combinatorics_graph_eq_zero_lem_392 P hx (by have := polynomial_rings_eq_lem_5778 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem combinatorics_graph_mem_of_matrix_det_lem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : CombinatoricsGraphNs4 (n + 1) → M.W} (hx : x ∈ (matrixDef_664 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (matrixDef_664 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := polynomial_rings_eq_of_matrix_lem_64 hinv h₀
  rw [combinatorics_graph_eq_of_matrix_det_lem_2 hg] at e
  refine ⟨y ∘ up 1, (matrix_linear_iff_lem_502 _ _).2 fun m => ?_, ?_⟩
  · simpa [inj_eq_lem_236] using (matrix_linear_iff_lem_502 _ _).1 hy (up 1 m)
  · rw [e, core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_10, Matrix.nonsing_inv_mul g hg.isUnit, matrix_eq_lem_2904, core_arithmetic_eq_lem_248]

theorem combinatorics_graph_le_lem_698 : matrixLinearDef_900 (log_card_sum_le_lem P (n + 1) (n + 2)) ≤ matrixLinearDef_900 (P.E n) := by
  have ker : log_card_sum_le_lem P (n + 1) (n + 2) ⊓ tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (up 0)) (⊥ : M.Sub (CombinatoricsGraphNs4 n)) = ⊥ :=
    le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact combinatorics_graph_eq_zero_lem_392 P hx.1 hm
      · obtain ⟨m', rfl⟩ := polynomial_rings_exists_of_inj_lem hm
        exact congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_lem_450.1 hx.2)) m'
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K (up 0 : CombinatoricsGraphNs4 n → _)), ker, convex_measure_eq_zero_lem_754, add_zero]
  refine core_arithmetic_le_lem_1328 fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_lem_948.1 hy
  refine (combinatorics_graph_iff_lem_114 P).2 ⟨fun m => ?_, fun j a => combinatorics_graph_mem_of_matrix_det_lem (matrix_det_zmod_ne_zero_lem_2 j a) (zmod_lt_lem_34 j a)
    (((combinatorics_graph_iff_lem_114 P).1 hx.1).2 j a) fun _ => combinatorics_graph_eq_zero_lem_392 P hx⟩
  have hm : m.1 0 < n + 1 := by have := polynomial_rings_eq_lem_5778 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [inj_eq_lem_236, hm, ← sub_sub] using (matrix_linear_iff_lem_502 _ _).1 hx.2 (up 0 m)

def matrix_lt_lem {k : ℕ} (D : Data2 M k) : Data2 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  IsMatrixLePred24 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.IsMatrixLePred24 h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def poly_eq_lem_2 : Data2 M (zmodZmodDef_272 p K).card := matrix_lt_lem (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R))

theorem combinatorics_graph_eq_lem_3186 : (poly_eq_lem_2 P).matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0) = cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [cardDef_78, IsConvexMeasureExistsPred2] using convex_measure_eq_of_matrix_det_lem_16 _ (poly_eq_lem_2 P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem card_exists_lem_84 : (poly_eq_lem_2 P).PolynomialRingsNs1248 = (p + 1) * ((p + 1) * P.c.R) := card_zmod_exists_lem_10 (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R)

theorem combinatorics_graph_eq_of_card_lem_6 (v : Fin (zmodZmodDef_272 p K).card) :
    ∃ j, ∃ c : K, matrixZmodDef_24 K j 0 = c • (poly_eq_lem_2 P).g v 0 ∧ (poly_eq_lem_2 P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := matrix_linear_eq_of_zmod_lem_102 (combinatorics_graph_eq_of_zmod_lem_98 P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [poly_eq_lem_2, matrix_lt_lem]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [matrixZmodDef_24, matrixDef_26, linear_recurrence_le_lem, Algebra.algebraMap_eq_smul_one]

theorem combinatorics_graph_mem_lem_206 {i : ℕ} (hi : i ≤ n) {x : CombinatoricsGraphNs4 n → M.W} (hx : x ∈ (log_card_sum_le_lem P n i).1) {π}
    (hπ : MatrixLinearNs80 P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine matrix_linear_mem_lem_1722 _ ((matrix_linear_iff_lem_502 _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := combinatorics_graph_eq_of_card_lem_6 P v
  obtain ⟨y, -, rfl⟩ := ((combinatorics_graph_iff_lem_114 P).1 hx.1).2 j 0
  refine matrix_linear_le_of_matrix_det_lem_4 ((poly_eq_lem_2 P).det v) hg
    (fun r r' h => FilteredRingGrading.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (matrix_linear_iff_lem_502 _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := polynomial_rings_eq_lem_3930 (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (polynomial_rings_eq_lem_712 (Equiv.swap 1 2) _ r).trans (by omega)
    have := combinatorics_graph_prop_of_zmod_lem_2 P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_794]
    exact funext fun r => congrArg π (congrFun ((combinatorics_graph_prop_of_zmod_lem_36 j).polynomial_rings_eq_lem_3934 (Nat.sub_le n i) y).symm r)

theorem combinatorics_graph_le_lem_1150 {i : ℕ} (hi : i ≤ n) : matrixLinearDef_900 (log_card_sum_le_lem P n i) ≤ matrixLinearDef_900 (log_card_sum_le_lem P n (i + 1)) +
    matrixLinearDef_900 (absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := polynomial_rings_prop_of_abs_lem_38 P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (polynomial_rings_eq_lem_712 (finRotate 3) _ r).trans (by omega)
  refine (matrix_linear_le_of_matrix_lem_32 (IsCoreArithmeticExistsPred526 K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1))
    (Z := sum_eq_of_has_deriv_lem fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (core_arithmetic_le_lem_1328 fun x hx => ⟨hx.1.1, (matrix_linear_iff_lem_502 _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_lem_948.1 hy
    refine submodule_matrix_iff_lem.2 ⟨_, combinatorics_graph_mem_lem_206 P hi hx hπ, fun r => _ - π _, (matrix_linear_iff_lem_502 _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (matrix_linear_iff_lem_502 _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := polynomial_rings_exists_lem_798 (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (matrix_linear_iff_lem_502 _ _).1 (matrix_linear_iff_lem_450.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (matrix_linear_iff_lem_502 _ _).1 hx.1.2 m

theorem convex_measure_eq_lem_882 :
    ConvexMeasureNs836 (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← combinatorics_graph_eq_lem_3186, ← card_exists_lem_84]
  exact (poly_eq_lem_2 P).convex_measure_eq_lem_882 (by simp)

theorem card_le_lem_1096 (i r : ℕ) :
    matrixLinearDef_1364 P.c (P.c.R - i) ⊓ ((poly_eq_lem_2 P).matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).step ((poly_eq_lem_2 P).PolynomialRingsNs1248 - ((zmodZmodDef_272 p K).card * i + r : ℕ)) ≤
      P.ConvexMeasureNs86.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [card_exists_lem_84, combinatorics_graph_eq_lem_3186, card_zmod_eq_lem_26]
  refine le_trans (inf_le_inf_left _ (FilteredRingGrading.anti _ (le_of_eq ?_))) ((matrix_linear_le_lem_1540 P.c (convex_measure_eq_lem_882 P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (FilteredRingGrading.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem sum_le_lem_416 (n : ℕ) : matrixLinearDef_900 (P.E n) ≤ matrixLinearDef_900 (log_card_sum_le_lem P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), matrixLinearDef_900 (P.ConvexMeasureNs86.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    matrixLinearDef_1364 P.c (P.c.R - i) ⊓ ((poly_eq_lem_2 P).matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).step ((poly_eq_lem_2 P).PolynomialRingsNs1248 - ((zmodZmodDef_272 p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, matrixLinearDef_900 (P.E n) ≤ matrixLinearDef_900 (log_card_sum_le_lem P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), matrixLinearDef_900 (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using core_arithmetic_le_lem_1328 (combinatorics_graph_eq_zero_lem_500 P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), combinatorics_graph_le_lem_1150 P (n := n) (i := N) (by omega),
        sum_le_lem_960 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => matrixLinearDef_900 (Y i r)]
  refine Finset.sum_le_sum fun d _ => sum_le_lem_1526 P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using card_le_lem_1096 P i (d - i)

end MatrixLinearNs2276
end PlacedTensorLiouville.MatrixLinearNs370
