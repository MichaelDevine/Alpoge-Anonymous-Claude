module
public import Proofs.MatrixLinear.MatrixLinearNs370CardZmodEq

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace MatrixLinearNs2276
open ConvexMeasureNs2026 ConvexMeasureNs2026.MatrixLinearNs2276 CoreArithmeticNs170.Sub ConvexMeasureNs826 PolynomialRingsNs662 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : Plane p M) {n : ℕ}
private theorem matrix_linear_le_lem_1644 (m : CombinatoricsGraphNs4 n) (k : Fin 3) : m.1 k ≤ n := by
  have h := mvpoly_poly_eq_lem_348 m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem matrix_linear_lt_lem_308 {i : ℕ} {x : CombinatoricsGraphNs4 n → M.W} : x ∈ (log_card_sum_le_lem P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : CombinatoricsGraphNs4 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [log_card_sum_le_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_502]

theorem combinatorics_graph_eq_zero_lem_500 : P.E n ≤ log_card_sum_le_lem P n 0 := fun x hx =>
  (matrix_linear_lt_lem_308 P).2 ⟨hx, fun m => by simpa using ((combinatorics_graph_iff_lem_114 P).1 hx).1 m⟩
theorem combinatorics_graph_eq_zero_lem_392 {x : CombinatoricsGraphNs4 n → M.W} (hx : x ∈ (log_card_sum_le_lem P n (n + 1)).1) {m : CombinatoricsGraphNs4 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((matrix_linear_lt_lem_308 P).1 hx).2 m
theorem abs_lt_lem_112 : log_card_sum_le_lem P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    combinatorics_graph_eq_zero_lem_392 P hx (Nat.le_zero.1 (matrix_linear_le_lem_1644 m 0))
theorem combinatorics_graph_mem_of_matrix_det_lem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : CombinatoricsGraphNs4 (n + 1) → M.W} (hx : x ∈ (matrixDef_664 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (matrixDef_664 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := polynomial_rings_eq_of_matrix_lem_64 hinv h₀
  rw [combinatorics_graph_eq_of_matrix_det_lem_2 hg] at hq
  refine ⟨y ∘ up 1, (matrix_linear_iff_lem_502 _ _).2 fun m => ?_, ?_⟩
  · simpa [inj_eq_lem_236] using (matrix_linear_iff_lem_502 _ _).1 hy (up 1 m)
  · rw [hq, core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_10, Matrix.nonsing_inv_mul g hg.isUnit, matrix_eq_lem_2904, core_arithmetic_eq_lem_248]
theorem combinatorics_graph_le_lem_698 : matrixLinearDef_900 (log_card_sum_le_lem P (n + 1) (n + 2)) ≤ matrixLinearDef_900 (P.E n) := by
  have det_exists_lem_30 : log_card_sum_le_lem P (n + 1) (n + 2) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact combinatorics_graph_eq_zero_lem_392 P hA hm
    · obtain ⟨m', rfl⟩ := polynomial_rings_exists_of_inj_lem hm
      exact congrFun ((matrix_linear_eq_lem_7196 _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (log_card_sum_le_lem P (n + 1) (n + 2)).map (IsCoreArithmeticExistsPred526 K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matrix_linear_eq_lem_7196]
    obtain ⟨hE, hc⟩ := (matrix_linear_lt_lem_308 P).1 hx
    refine (combinatorics_graph_iff_lem_114 P).2 ⟨fun m => ?_, fun j a => combinatorics_graph_mem_of_matrix_det_lem (matrix_det_zmod_ne_zero_lem_2 j a) (zmod_lt_lem_34 j a)
      (((combinatorics_graph_iff_lem_114 P).1 hE).2 j a) fun _ => combinatorics_graph_eq_zero_lem_392 P hx⟩
    have := matrix_linear_le_lem_1644 m 0
    simpa [inj_eq_lem_236, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 K (up (n := n) 0)) _, det_exists_lem_30, convex_measure_eq_zero_lem_754, add_zero]
  exact tendsto_mono_exists_lem_2.monotone hle

def matrix_lt_lem {k : ℕ} (D : Data2 M k) : Data2 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  IsMatrixLePred24 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.IsMatrixLePred24 h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def poly_eq_lem_2 : Data2 M (zmodZmodDef_272 p K).card := matrix_lt_lem (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R))
theorem combinatorics_graph_eq_lem_3186 : (poly_eq_lem_2 P).matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0) = cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [poly_eq_lem_2, cardDef_78, convex_measure_eq_of_matrix_det_lem_16 _ (matrix_lt_lem _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [IsConvexMeasureExistsPred2]
theorem card_exists_lem_84 : (poly_eq_lem_2 P).PolynomialRingsNs1248 = (p + 1) * ((p + 1) * P.c.R) := card_zmod_exists_lem_10 (M := M) (zmodZmodDef_100 p P.H) _
theorem combinatorics_graph_eq_of_card_lem_6 (v : Fin (zmodZmodDef_272 p K).card) :
    ∃ j, ∃ c : K, matrixZmodDef_24 K j 0 = c • (poly_eq_lem_2 P).g v 0 ∧ (poly_eq_lem_2 P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := matrix_linear_eq_of_zmod_lem_102 (K := K) (combinatorics_graph_eq_of_zmod_lem_98 P) v
  have hg' : (poly_eq_lem_2 P).g v = matrixDef_26 (linear_recurrence_le_lem p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [matrixZmodDef_24, matrixDef_26, linear_recurrence_le_lem], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [matrixZmodDef_24, matrixDef_26, linear_recurrence_le_lem, Algebra.algebraMap_eq_smul_one], hz⟩
theorem combinatorics_graph_mem_lem_206 {i : ℕ} (hi : i ≤ n) {x : CombinatoricsGraphNs4 n → M.W} (hx : x ∈ (log_card_sum_le_lem P n i).1) {π}
    (hπ : MatrixLinearNs80 P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine matrix_linear_mem_lem_1722 (poly_eq_lem_2 P) ((matrix_linear_iff_lem_502 _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := combinatorics_graph_eq_of_card_lem_6 P v
  rw [hz, show (poly_eq_lem_2 P).R v = (p + 1) * P.c.R from rfl]
  refine matrix_linear_le_of_matrix_det_lem_4 ((poly_eq_lem_2 P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0)⁻¹ n) x
  have hxy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y = x := by
    rw [core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_10, Matrix.nonsing_inv_mul _ (matrix_det_zmod_ne_zero_lem_2 j 0).isUnit, matrix_eq_lem_2904, core_arithmetic_eq_lem_248]
  have hs := (combinatorics_graph_prop_of_zmod_lem_36 (K := K) j).polynomial_rings_eq_lem_3934 hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (matrix_linear_iff_lem_502 _ _).2 fun r => ?_, ?_⟩
  · have h2 := polynomial_rings_eq_lem_712 (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := polynomial_rings_eq_lem_3930 (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := combinatorics_graph_prop_of_zmod_lem_2 P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [matrix_sum_iff_lem_12, map_sum]
theorem combinatorics_graph_le_lem_1150 {i : ℕ} (hi : i ≤ n) : matrixLinearDef_900 (log_card_sum_le_lem P n i) ≤ matrixLinearDef_900 (log_card_sum_le_lem P n (i + 1)) +
    matrixLinearDef_900 (absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := polynomial_rings_prop_of_abs_lem_38 P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have IsConvexMeasureExistsPred82 : log_card_sum_le_lem P n i ⊓ (sum_eq_of_has_deriv_lem fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (slice (finRotate 3) hd)) ≤ log_card_sum_le_lem P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_7196, matrix_linear_iff_lem_502] at hz
    obtain ⟨hE, hm⟩ := (matrix_linear_lt_lem_308 P).1 hc
    refine (matrix_linear_lt_lem_308 P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := matrix_linear_le_lem_1644 m 0
      obtain ⟨r, rfl⟩ := polynomial_rings_exists_lem_798 (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (log_card_sum_le_lem P n i).map (IsCoreArithmeticExistsPred526 K (slice (finRotate 3) hd)) ≤ absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1) ⊔
        sum_eq_of_has_deriv_lem fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matrix_linear_eq_lem_7196]
    refine Submodule.mem_sup.2 ⟨_, combinatorics_graph_mem_lem_206 P hi hx hπ, _, (matrix_linear_iff_lem_502 _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using polynomial_rings_eq_lem_712 (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((matrix_linear_lt_lem_308 P).1 hx).2 (slice (finRotate 3) hd r))
  exact (matrix_linear_le_of_matrix_lem_32 _ hle).trans (add_le_add_left (tendsto_mono_exists_lem_2.monotone IsConvexMeasureExistsPred82) _)
theorem convex_measure_eq_lem_882 :
    ConvexMeasureNs836 (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p P.H) ((p + 1) * P.c.R)).convex_measure_eq_lem_882 (p := IsConvexMeasureExistsPred2 OnePoint.infty) (by simp [IsConvexMeasureExistsPred2])
  rwa [card_zmod_exists_lem_10] at h
theorem card_le_lem_1096 (i r : ℕ) :
    matrixLinearDef_1364 P.c (P.c.R - i) ⊓ ((poly_eq_lem_2 P).matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).step ((poly_eq_lem_2 P).PolynomialRingsNs1248 - ((zmodZmodDef_272 p K).card * i + r : ℕ)) ≤
      P.ConvexMeasureNs86.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := matrix_linear_le_lem_1540 P.c (convex_measure_eq_lem_882 P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [combinatorics_graph_eq_lem_3186, card_exists_lem_84, card_zmod_eq_lem_26, Plane.ConvexMeasureNs86]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem sum_lt_lem_138 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem sum_le_lem_416 (n : ℕ) : matrixLinearDef_900 (P.E n) ≤ matrixLinearDef_900 (log_card_sum_le_lem P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), matrixLinearDef_900 (P.ConvexMeasureNs86.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have h_finrank_sum_mem_hyp : ∀ k ≤ n + 1, matrixLinearDef_900 (P.E n) ≤ matrixLinearDef_900 (log_card_sum_le_lem P n k) +
      ∑ i ∈ Finset.range k, matrixLinearDef_900 (absDef_436 (poly_eq_lem_2 P) (matrixLinearDef_1364 P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using tendsto_mono_exists_lem_2.monotone (combinatorics_graph_eq_zero_lem_500 P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), combinatorics_graph_le_lem_1150 P (n := n) (i := k) (by omega)]
  refine (h_finrank_sum_mem_hyp (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => sum_le_lem_960 (poly_eq_lem_2 P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [sum_lt_lem_138]
  refine Finset.sum_le_sum fun d _ => sum_le_lem_1526 P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using card_le_lem_1096 P i (d - i)
end MatrixLinearNs2276
end PlacedTensorLiouville.MatrixLinearNs370
