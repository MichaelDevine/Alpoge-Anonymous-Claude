module

public import Proofs.MatrixLinear.ConvexMeasureNs2026MatrixLinear1364
public import Proofs.PolynomialRings.MatrixLinearNs370MvpolyPolyEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace MatrixLinearNs2276
open ConvexMeasureNs2026 ConvexMeasureNs2026.MatrixLinearNs2276 CoreArithmeticNs170.Sub ConvexMeasureNs826 PolynomialRingsNs662
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_zmod_eq_lem_26 : (zmodZmodDef_272 p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [zmodZmodDef_272, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem card_zmod_exists_lem_10 (z : OnePoint K → M.F) (R : ℕ) : (cardDef_34 (zmodZmodDef_272 p K) z R).PolynomialRingsNs1248 = (p + 1) * R := by
  simp [Data2.PolynomialRingsNs1248, cardDef_34, card_zmod_eq_lem_26]

theorem matrix_linear_eq_of_zmod_lem_102 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) (v : Fin (zmodZmodDef_272 p K).card) :
    ∃ t, (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).g v = matrixDef_26 (linear_recurrence_le_lem p t) ∧
      (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((zmodZmodDef_272 p K).equivFin.symm v).2
  refine ⟨t, congrArg matrixDef_26 ht.symm, ?_⟩
  change convex_measure_eq_lem_3002 R (y (Function.invFun (linear_recurrence_le_lem p) ((zmodZmodDef_272 p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective, (hy t).convex_measure_eq_lem_3002]

variable (K) in
def matrixZmodDef_24 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def wittSubspaceDef_454 (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem det_zmod_ne_zero_lem_4 (j : OnePoint (ZMod p)) : (matrixZmodDef_24 K j).det ≠ 0 := by
  cases j <;> simp [matrixZmodDef_24]

theorem matrix_det_zmod_ne_zero_lem_2 (j : OnePoint (ZMod p)) (a : ZMod p) : (matrixZmodZmodDef_8 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [matrixZmodZmodDef_8, Matrix.det_fin_three]

theorem zmod_lt_lem_34 (j : OnePoint (ZMod p)) (a : ZMod p) : matrixZmodZmodDef_8 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [matrixZmodZmodDef_8]

theorem combinatorics_graph_prop_of_zmod_lem_18 (j : OnePoint (ZMod p)) (a : ZMod p) :
    matrixZmodZmodDef_8 (K := K) p j a = wittSubspaceDef_454 (algebraMap _ K a) * matrixZmodZmodDef_8 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [matrixZmodZmodDef_8, wittSubspaceDef_454, Matrix.mul_apply, Fin.sum_univ_three]

theorem combinatorics_graph_prop_of_zmod_lem_36 (j : OnePoint (ZMod p)) :
    PolynomialRingsNs156 (matrixZmodZmodDef_8 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (matrixZmodDef_24 K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [matrixZmodZmodDef_8, matrixZmodDef_24, Equiv.swap_apply_def]

theorem matrix_det_ne_zero_lem_54 (a : K) : PolynomialRingsNs156 (wittSubspaceDef_454 a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [wittSubspaceDef_454, Equiv.swap_apply_def]

theorem combinatorics_graph_eq_of_matrix_det_lem_2 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : CombinatoricsGraphNs4 n → M.W) :
    arithmeticAction M.W (mvpolyPolyMatrixDef_74 g⁻¹ n) (arithmeticAction M.W (mvpolyPolyMatrixDef_74 g n) y) = y := by
  rw [core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_10, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_2904, core_arithmetic_eq_lem_248]

variable (P : Plane p M) {n : ℕ}

theorem combinatorics_graph_iff_lem_114 {x : CombinatoricsGraphNs4 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : CombinatoricsGraphNs4 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (matrixDef_664 (matrixZmodZmodDef_8 p j a) (P.z j a) P.c.R n).1 := by
  rw [Plane.E, matrix_linear_iff_lem_16, matrixDef_664, matrix_eq_lem_2904, CoreArithmeticNs170.Sub.matrix_eq_lem, matrix_linear_iff_lem_502]
  simp only [MatrixLinearNs254.matrix_linear_iff_lem_2]

def log_card_sum_le_lem (n i : ℕ) : M.Sub (CombinatoricsGraphNs4 n) :=
  P.E n ⊓ sum_eq_of_has_deriv_lem fun m : CombinatoricsGraphNs4 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem combinatorics_graph_prop_of_zmod_lem_34 {i : ℕ} {j : OnePoint (ZMod p)} {y : CombinatoricsGraphNs4 n → M.W}
    (hy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (log_card_sum_le_lem P n i).1) (m : CombinatoricsGraphNs4 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := polynomial_rings_eq_lem_5778 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := polynomial_rings_exists_lem_798 (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (sum_eq_of_has_deriv_lem fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine matrix_linear_mem_of_matrix_det_lem (det_ne_zero_of_matrix_lem_50 (det_zmod_ne_zero_lem_4 j) _) ?_
    rw [← (combinatorics_graph_prop_of_zmod_lem_36 j).polynomial_rings_eq_lem_3934 hd]
    refine (matrix_linear_iff_lem_502 _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (polynomial_rings_eq_lem_712 (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (matrix_linear_iff_lem_502 _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (matrix_linear_iff_lem_502 _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : Data2 M (zmodZmodDef_272 p K).card := cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_222 P.c.z P.z j) P.c.R

theorem combinatorics_graph_prop_of_zmod_lem_28 {j : OnePoint (ZMod p)} {y : CombinatoricsGraphNs4 n → M.W}
    (hy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    arithmeticAction M.W (matrixDef_736 (matrixDef_26 (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).polynomialRingsDef_1168 (d + 1)).1 := by
  refine MatrixLinearNs254.matrix_linear_iff_lem_2.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := matrix_linear_eq_of_zmod_lem_102 (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (CoreArithmeticNs112.complex_analytic_mem_lem ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (matrix_linear_iff_lem_502 _ _).2 fun r => ?_, rfl⟩
    have hy' : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (log_card_sum_le_lem P n 0).1 :=
      ⟨hy, (matrix_linear_iff_lem_502 _ _).2 fun m => by simpa using ((combinatorics_graph_iff_lem_114 P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := polynomial_rings_eq_lem_3930 (Equiv.swap 0 1) hd r
    simpa [e] using combinatorics_graph_prop_of_zmod_lem_34 P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((combinatorics_graph_iff_lem_114 P).1 hy).2 j a
    rw [combinatorics_graph_prop_of_zmod_lem_18, polynomial_rings_eq_of_matrix_lem_10, core_arithmetic_eq_lem_24950] at e
    obtain rfl : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (wittSubspaceDef_454 (algebraMap _ K a)) n) y' = y := by
      rw [← combinatorics_graph_eq_of_matrix_det_lem_2 (matrix_det_zmod_ne_zero_lem_2 j 0) y, ← e, combinatorics_graph_eq_of_matrix_det_lem_2 (matrix_det_zmod_ne_zero_lem_2 j 0)]
    rw [(matrix_det_ne_zero_lem_54 _).polynomial_rings_eq_lem_3934 hd, core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_104]
    refine matrix_linear_le_of_matrix_det_lem_4 (c := -1) (by rw [det_ne_zero_lem_108]; exact one_ne_zero) ?_
      (fun r r' h => FilteredRingGrading.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (matrix_linear_iff_lem_502 _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [matrixDef_26, linear_recurrence_le_lem, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := polynomial_rings_eq_lem_3930 1 hd r
      simpa [e] using (matrix_linear_iff_lem_502 _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem combinatorics_graph_eq_of_zmod_lem_114 (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).matrixLinearDef_1052 ((star P j).IsArtinGaloisLtPred2 a)).convexMeasureDef_436 (matrixDef_26 OnePoint.infty) P.c := rfl

theorem combinatorics_graph_eq_of_zmod_lem_98 (j : OnePoint (ZMod p)) : ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R) := by
  have hg : (matrixDef_26 (K := K) OnePoint.infty).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  rw [← card_zmod_exists_lem_10 (K := K) (zmodZmodDef_222 P.c.z P.z j)]
  refine ⟨fun a => by simp only [combinatorics_graph_eq_of_zmod_lem_114, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).matrixLinearDef_1052 ((star P j).IsArtinGaloisLtPred2 (-(star P j).PolynomialRingsNs1248)) = MatrixLinearNs1896.const ⊤ := MatrixLinearNs1896.ext (funext fun e =>
      (Data2.abs_le_lem_1034 _ (by rw [Data2.IsArtinGaloisLtPred2, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e).symm)
    rw [combinatorics_graph_eq_of_zmod_lem_114, this, MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 hg, ConvexMeasureNs20.convex_measure_eq_lem_4608]
  · have h₀ : (star P j).IsArtinGaloisLtPred2 ((star P j).PolynomialRingsNs1248 + 1) = 0 := by
      rw [Data2.IsArtinGaloisLtPred2, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).matrixLinearDef_1052 0 = MatrixLinearNs1896.const ⊥ :=
      MatrixLinearNs1896.ext (funext fun e => (Data2.matrix_linear_eq_lem_8132 _ e).trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e).symm)
    rw [combinatorics_graph_eq_of_zmod_lem_114, h₀, this, MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 hg, ConvexMeasureNs20.matrix_le_lem_14]

theorem combinatorics_graph_prop_of_zmod_lem_2 {j : OnePoint (ZMod p)} {y : CombinatoricsGraphNs4 n → M.W} {m : CombinatoricsGraphNs4 n}
    (hy : arithmeticAction M.W (mvpolyPolyMatrixDef_74 (matrixZmodZmodDef_8 (K := K) p j 0) n) y ∈ (log_card_sum_le_lem P n (m.1 1)).1) {π}
    (hπ : MatrixLinearNs80 P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := polynomial_rings_eq_lem_5778 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := polynomial_rings_exists_lem_798 (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := polynomial_rings_eq_lem_3930 (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).IsArtinGaloisLtPred2 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast, Int.ceil_natCast, card_zmod_exists_lem_10]
    omega
  rw [combinatorics_graph_eq_of_zmod_lem_114, idx]
  have := MatrixLinearNs80.matrix_linear_mem_of_matrix_det_lem_4 P.c (𝔟 := (star P j).matrixLinearDef_1052 _) (by rw [det_ne_zero_lem_108]; exact one_ne_zero)
    ((star P j).matrix_linear_ne_zero_lem_210 le_rfl (combinatorics_graph_prop_of_zmod_lem_28 P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using combinatorics_graph_prop_of_zmod_lem_34 P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end MatrixLinearNs2276
end PlacedTensorLiouville.MatrixLinearNs370
