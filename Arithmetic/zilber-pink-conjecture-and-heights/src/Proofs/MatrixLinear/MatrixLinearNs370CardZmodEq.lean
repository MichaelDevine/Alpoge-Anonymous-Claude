module
public import Proofs.MatrixLinear.ConvexMeasureNs2026MatrixLinear1364Part2
public import Proofs.PolynomialRings.MatrixLinearNs370MvpolyPolyEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace MatrixLinearNs2276
open ConvexMeasureNs2026 ConvexMeasureNs2026.MatrixLinearNs2276 CoreArithmeticNs170.Sub ConvexMeasureNs826 PolynomialRingsNs662
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_zmod_eq_lem_26 : (zmodZmodDef_272 p K).card = p + 1 := by
  simp [zmodZmodDef_272]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem card_zmod_exists_lem_10 (z : OnePoint K → M.F) (R : ℕ) : (cardDef_34 (zmodZmodDef_272 p K) z R).PolynomialRingsNs1248 = (p + 1) * R := by
  simp [Data2.PolynomialRingsNs1248, cardDef_34, card_zmod_eq_lem_26]

theorem matrix_linear_eq_of_zmod_lem_102 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) (v : Fin (zmodZmodDef_272 p K).card) :
    ∃ t, (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).g v = matrixDef_26 (linear_recurrence_le_lem p t) ∧
      (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((zmodZmodDef_272 p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show convex_measure_eq_lem_3002 R (y (Function.invFun (linear_recurrence_le_lem p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective t, (hy t).convex_measure_eq_lem_3002]

variable (K) in
def matrixZmodDef_24 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def wittSubspaceDef_454 (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem det_zmod_ne_zero_lem_4 (j : OnePoint (ZMod p)) : (matrixZmodDef_24 K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [matrixZmodDef_24, Matrix.det_fin_two]
theorem matrix_det_zmod_ne_zero_lem_2 (j : OnePoint (ZMod p)) (a : ZMod p) : (matrixZmodZmodDef_8 (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [matrixZmodZmodDef_8, Matrix.det_fin_three]
theorem zmod_lt_lem_34 (j : OnePoint (ZMod p)) (a : ZMod p) : matrixZmodZmodDef_8 (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [matrixZmodZmodDef_8]
theorem combinatorics_graph_prop_of_zmod_lem_18 (j : OnePoint (ZMod p)) (a : ZMod p) :
    matrixZmodZmodDef_8 (K := K) p j a = wittSubspaceDef_454 (algebraMap _ K a) * matrixZmodZmodDef_8 p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [matrixZmodZmodDef_8, wittSubspaceDef_454, Matrix.mul_apply, Fin.sum_univ_three]
theorem combinatorics_graph_prop_of_zmod_lem_36 (j : OnePoint (ZMod p)) :
    PolynomialRingsNs156 (matrixZmodZmodDef_8 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (matrixZmodDef_24 K j) := by
  unfold PolynomialRingsNs156
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [matrixZmodZmodDef_8, matrixZmodDef_24, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem matrix_det_ne_zero_lem_54 (a : K) : PolynomialRingsNs156 (wittSubspaceDef_454 a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold PolynomialRingsNs156
  ext i k; fin_cases i <;> fin_cases k <;> simp [wittSubspaceDef_454, Equiv.swap_apply_of_ne_of_ne]
theorem combinatorics_graph_eq_of_matrix_det_lem_2 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : CombinatoricsGraphNs4 n → M.W) :
    arithmeticAction M.W (mvpolyPolyMatrixDef_74 g⁻¹ n) (arithmeticAction M.W (mvpolyPolyMatrixDef_74 g n) y) = y := by
  rw [core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_10, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_eq_lem_2904,
      core_arithmetic_eq_lem_248]
private theorem sum_mem_lem_36 {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem abs_lt_lem_320 {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (sum_eq_of_has_deriv_lem X).1) :
    arithmeticAction M.W (matrixDef_736 !![-1, 0; 0, (1 : K)] e) w ∈ (sum_eq_of_has_deriv_lem X).1 := by
  rw [matrix_linear_iff_lem_502] at hw ⊢
  intro i
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : matrixMatrixDef_274 !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [matrixMatrixDef_274]
    have h1 : matrixMatrixDef_274 !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [matrixMatrixDef_274]
    rw [show matrixDef_736 !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [matrixDef_736, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : Plane p M) {n : ℕ}
theorem combinatorics_graph_iff_lem_114 {x : CombinatoricsGraphNs4 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : CombinatoricsGraphNs4 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (matrixDef_664 (matrixZmodZmodDef_8 p j a) (P.z j a) P.c.R n).1 := by
  simp only [Plane.E, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_iff_lem_2]
  rw [matrixDef_664, matrix_eq_lem_2904, CoreArithmeticNs170.Sub.matrix_eq_lem, matrix_linear_iff_lem_502]
def log_card_sum_le_lem (n i : ℕ) : M.Sub (CombinatoricsGraphNs4 n) :=
  P.E n ⊓ sum_eq_of_has_deriv_lem fun m : CombinatoricsGraphNs4 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem combinatorics_graph_prop_of_zmod_lem_34 {i : ℕ} {j : OnePoint (ZMod p)} {y : CombinatoricsGraphNs4 n → M.W}
    (hy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (log_card_sum_le_lem P n i).1) (m : CombinatoricsGraphNs4 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using mvpoly_poly_eq_lem_348 m
  obtain ⟨d, hd, h_finrank_le_hyp_74⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := polynomial_rings_exists_lem_798 (Equiv.swap 1 2) hd (m := m) (by simpa using h_finrank_le_hyp_74)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = arithmeticAction M.W (matrixDef_736 (matrixZmodDef_24 K j)⁻¹ (d + 1))
      (arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(combinatorics_graph_prop_of_zmod_lem_36 j).polynomial_rings_eq_lem_3934 hd y, core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_104,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_zmod_ne_zero_lem_4 j)), matrix_det_coeff_ne_zero_lem,
      core_arithmetic_eq_lem_248]
  have hx := (matrix_linear_iff_lem_502 _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, matrix_sum_iff_lem_12, h_finrank_le_hyp_74]
  refine sum_mem_lem_36 _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using polynomial_rings_eq_lem_712 (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : Data2 M (zmodZmodDef_272 p K).card := cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_222 P.c.z P.z j) P.c.R
theorem combinatorics_graph_prop_of_zmod_lem_28 {j : OnePoint (ZMod p)} {y : CombinatoricsGraphNs4 n → M.W}
    (hy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    arithmeticAction M.W (matrixDef_736 (matrixDef_26 (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).polynomialRingsDef_1168 (d + 1)).1 := by
  refine ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_iff_lem_2.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = matrixDef_26 (linear_recurrence_le_lem p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    matrix_linear_eq_of_zmod_lem_102 (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((sum_eq_of_has_deriv_lem fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (matrixDef_736 ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (matrix_linear_iff_lem_502 _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using polynomial_rings_eq_lem_3930 (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (log_card_sum_le_lem P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (matrix_linear_iff_lem_502 _ _).2 fun m => by simpa using ((combinatorics_graph_iff_lem_114 P).1 hy).1 m⟩
    simpa [h1] using combinatorics_graph_prop_of_zmod_lem_34 P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((combinatorics_graph_iff_lem_114 P).1 hy).2 j s
    rw [combinatorics_graph_prop_of_zmod_lem_18, polynomial_rings_eq_of_matrix_lem_10, core_arithmetic_eq_lem_24950] at hwy
    have hy' : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (wittSubspaceDef_454 (algebraMap _ K s)) n) w = y := by
      simpa [combinatorics_graph_eq_of_matrix_det_lem_2 (matrix_det_zmod_ne_zero_lem_2 j 0)] using congrArg (arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * matrixDef_26 OnePoint.infty =
        !![-1, 0; 0, 1] * matrixDef_26 (linear_recurrence_le_lem p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [matrixDef_26, linear_recurrence_le_lem, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (matrix_det_ne_zero_lem_54 _).polynomial_rings_eq_lem_3934 hd w, core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_104, hB, polynomial_rings_eq_of_matrix_lem_104, ← core_arithmetic_eq_lem_6568]
    refine ⟨_, abs_lt_lem_320 ((matrix_linear_iff_lem_502 _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using polynomial_rings_eq_lem_3930 (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (matrix_linear_iff_lem_502 _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem combinatorics_graph_eq_of_zmod_lem_114 (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).matrixLinearDef_1052 ((star P j).IsArtinGaloisLtPred2 a)).convexMeasureDef_436 (matrixDef_26 OnePoint.infty) P.c :=
  ConvexMeasureRingNs.convex_measure_eq_lem_1106 (CoreArithmeticNs2430.convex_measure_eq_of_matrix_det_lem_20 _ (by simp [det_ne_zero_lem_108]) _) a
theorem combinatorics_graph_eq_of_zmod_lem_98 (j : OnePoint (ZMod p)) : ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R) := by
  have hR := card_zmod_exists_lem_10 (K := K) (p := p) (zmodZmodDef_222 P.c.z P.z j) P.c.R
  have hinf : (matrixDef_26 (K := K) OnePoint.infty).det ≠ 0 := by simp [det_ne_zero_lem_108]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [combinatorics_graph_eq_of_zmod_lem_114, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast], ?_, ?_⟩ <;> rw [combinatorics_graph_eq_of_zmod_lem_114]
  · refine top_unique ?_
    calc ⊤ = (MatrixLinearNs1896.const ⊤).convexMeasureDef_436 (matrixDef_26 OnePoint.infty) P.c := by rw [MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 hinf,
        ConvexMeasureNs20.convex_measure_eq_lem_4608]
      _ ≤ _ := MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 (c := P.c) (MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => le_top.trans_eq (Data2.abs_le_lem_1034 _ ?_ e).symm)
    simp only [Data2.IsArtinGaloisLtPred2, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (MatrixLinearNs1896.const ⊥).convexMeasureDef_436 (matrixDef_26 OnePoint.infty) P.c := MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 (c := P.c) (MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => ?_)
      _ = ⊥ := by rw [MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 hinf, ConvexMeasureNs20.matrix_le_lem_14]
    have h0 : (star P j).IsArtinGaloisLtPred2 (N + 1) = 0 := by
      simp [Data2.IsArtinGaloisLtPred2, hR]
    rw [h0]
    exact (Data2.matrix_linear_eq_lem_8132 _ e).trans_le bot_le
theorem combinatorics_graph_prop_of_zmod_lem_2 {j : OnePoint (ZMod p)} {y : CombinatoricsGraphNs4 n → M.W} {m : CombinatoricsGraphNs4 n}
    (hy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (log_card_sum_le_lem P n (m.1 1)).1) {π}
    (hπ : MatrixLinearNs80 P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using mvpoly_poly_eq_lem_348 m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := polynomial_rings_exists_lem_798 (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using polynomial_rings_eq_lem_3930 (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := card_zmod_exists_lem_10 (K := K) (p := p) (zmodZmodDef_222 P.c.z P.z j) P.c.R
  have hidx : (star P j).IsArtinGaloisLtPred2 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [Data2.IsArtinGaloisLtPred2, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := MatrixLinearNs80.matrix_linear_mem_of_matrix_det_lem_4 P.c (𝔟 := (star P j).matrixLinearDef_1052 (m.1 0 + m.1 1 + 1))
    (by simp [det_ne_zero_lem_108]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (Data2.matrix_linear_ne_zero_lem_210 _ le_rfl (combinatorics_graph_prop_of_zmod_lem_28 P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using combinatorics_graph_prop_of_zmod_lem_34 P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [combinatorics_graph_eq_of_zmod_lem_114, hidx]
  simpa [hr] using key

end MatrixLinearNs2276
end PlacedTensorLiouville.MatrixLinearNs370
