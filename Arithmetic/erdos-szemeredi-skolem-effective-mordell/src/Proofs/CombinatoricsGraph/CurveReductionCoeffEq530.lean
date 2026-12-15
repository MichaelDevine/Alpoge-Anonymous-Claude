module
public import Proofs.CoreArithmetic.CurveReductionLevelCoreArithmeticExists
public import Proofs.CoreArithmetic.CurveReductionPolynomialRingsEq
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758
public import Proofs.MatrixLinear.CurveReductionTriangleMatrixLinearLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2110

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace IsSubadditiveTensorNorm

private theorem coeff_eq_lem_530 {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem nat_deg_le_of_coeff_lem_10 {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem combinatorics_graph_le_of_coeff_lem_2 (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size u ≤ G^[i + 2] b := by
  refine ν.core_arithmetic_le_of_coeff_nat_deg_lem hG (nat_deg_le_of_coeff_lem_10 fun l hl => ?_) (fun l => nat_deg_le_of_coeff_lem_10 fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem combinatorics_graph_le_of_coeff_lem_14 (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.nat_deg_abs_le_lem_2 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hu)) (by omega)⟩

private theorem coeff_le_lem_76 (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.coeff_abs_le_of_finrank_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hu l) k

theorem matrix_le_lem_2 (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.combinatorics_graph_le_of_coeff_lem_2 hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [coeff_eq_lem_530] at h
    obtain ⟨h1, h2⟩ := ν.combinatorics_graph_le_of_coeff_lem_14 hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [coeff_eq_lem_530]
    exact ν.coeff_le_lem_76 hG hu l k

theorem combinatorics_graph_le_lem_368 (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_2266 u) ≤ G^[i + 16] b := by
  unfold polynomial_rings_eq_lem_2266
  exact hG.up (ν.matrix_le_lem_2 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (ν.matrix_le_lem_2 hG hu))) (by omega)

theorem combinatorics_graph_le_lem_1424 (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) :
    ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_660 q u) ≤ G^[i + 18] b := by
  unfold polynomial_rings_eq_lem_660
  exact hG.up (ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG
    (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hq) (by omega)) (ν.combinatorics_graph_le_lem_368 hG hu))
    (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (ν.combinatorics_graph_le_lem_368 hG hq) (hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hu) (by omega)))) (by omega)

theorem combinatorics_graph_le_lem_1010 (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b)
    (core_arithmetic_eq_lem_15176 : ν.CombinatoricsGraphNs350.size v ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_1032 q u v) ≤ G^[i + 20] b := by
  unfold polynomial_rings_eq_lem_1032
  exact hG.up (ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG
    (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up hu (by omega)) (ν.combinatorics_graph_le_lem_1424 hG hq core_arithmetic_eq_lem_15176))
    (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up core_arithmetic_eq_lem_15176 (by omega)) (ν.combinatorics_graph_le_lem_1424 hG hq hu))) (by omega)

omit ν in
theorem _root_.Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170.card_le_lem_222 (hd : d ≤ G^[i] b) : Nat.card (CoreArithmeticStruct2 d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (CoreArithmeticStruct2 d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.core_arithmetic_le_lem_5132 (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem combinatorics_graph_le_lem_2714 {A : CoreArithmeticStruct2 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_4146 A) ≤ G^[i + 4] b := by
  unfold polynomial_rings_eq_lem_4146
  have hc : (Finset.univ : Finset (CoreArithmeticStruct2 d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.card_le_lem_222 hd
  refine hG.up (ν.CombinatoricsGraphNs350.log_card_sum_le_lem_2 hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_nat_deg_exists_lem_2 hG (hG.up h2 (by omega)) (ν.coeff_nat_deg_exists_lem_2 hG h1 (hA t))

theorem combinatorics_graph_le_lem_432 {A : CoreArithmeticStruct2 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.CombinatoricsGraphNs350.size (polynomial_rings_eq_lem_2550 A) ≤ G^[i + 5] b := by
  unfold polynomial_rings_eq_lem_2550
  have h1 := ν.combinatorics_graph_le_lem_2714 hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.combinatorics_graph_le_lem_2024 hG (hA t) (ν.convex_measure_le_lem_52 hG))
  have h2 := ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4300 hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.CombinatoricsGraphNs350.log_le_lem_14 hG h2 h1

theorem combinatorics_graph_le_lem_2622 (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) (t : CoreArithmeticStruct2 d) :
    ν.size (coeffDef_94 d u t) ≤ G^[i + 2] b := by
  unfold coeffDef_94
  exact ν.coeff_le_lem_76 hG hu _ _

theorem combinatorics_graph_le_lem_2608 {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.CombinatoricsGraphNs350.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_nat_deg_exists_lem_2 hG (hG.up hl (by omega)) (ν.coeff_nat_deg_exists_lem_2 hG hk (ν.matrix_linear_le_lem_14 hG))

theorem combinatorics_graph_le_lem_2836 (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.CombinatoricsGraphNs350.size (polynomial_rings_prop_lem_984 R n a) ≤ G^[i + 2] b := by
  unfold polynomial_rings_prop_lem_984
  exact ν.combinatorics_graph_le_lem_2608 hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem combinatorics_graph_le_lem_1954 {S : Type} [CommRing S] [Algebra R S] (μ : IsSubadditiveTensorNorm S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (coeffNatDegSumDef_20 d q x y z) ≤ G^[i + 8] b := by
  unfold coeffNatDegSumDef_20
  have core_arithmetic_eq_lem_3242 : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.core_arithmetic_le_lem_5132 (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.log_card_sum_le_lem_2 hG (i := i + 7) ?_ fun j hj => μ.log_card_sum_le_lem_2 hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up core_arithmetic_eq_lem_3242 (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans core_arithmetic_eq_lem_3242) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have h_lt_hyp_170 : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have abs_exists_lem_270 : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have h_diff_hyp_86 : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.coeff_le_lem_76 hG hq k j)
    have hy' := μ.artin_galois_le_of_nat_deg_lem hG (hG.up hy (show i ≤ i + 2 by omega)) abs_exists_lem_270
    have hz' := μ.artin_galois_le_of_nat_deg_lem hG (hG.up hz (show i ≤ i + 2 by omega)) h_lt_hyp_170
    have hx' := μ.artin_galois_le_of_nat_deg_lem hG (hG.up hx (show i ≤ i + 2 by omega)) h_diff_hyp_86
    have h1 := μ.tensor_liouville_le_lem_8 hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.tensor_liouville_le_lem_8 hG h1 (hG.up hz' (by omega))
    exact μ.tensor_liouville_le_lem_8 hG h2 (hG.up hx' (by omega))

theorem combinatorics_graph_le_lem_748 (hd : d ≤ G^[i] b) (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) (hw : ν.CombinatoricsGraphNs350.size w ≤ G^[i] b)
    (hu : ν.CombinatoricsGraphNs350.size u ≤ G^[i] b) (core_arithmetic_eq_lem_15176 : ν.CombinatoricsGraphNs350.size v ≤ G^[i] b) :
    ν.CombinatoricsGraphNs350.size (coeffNatDegSumDef_20 d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.CombinatoricsGraphNs350.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4606 _).trans (ν.core_arithmetic_le_lem_4606 r)
  exact ν.combinatorics_graph_le_lem_1954 hG ν.CombinatoricsGraphNs350 hμ hd hq hw hu core_arithmetic_eq_lem_15176

theorem combinatorics_graph_le_of_card_lem_10 {ι : Type} [Fintype ι] [DecidableEq ι] {r : CoreArithmeticNs2110 ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : CoreArithmeticStruct4 ι) : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (coreArithmeticDef_1456 r a) ≤ G^[i + 5] b := by
  simp only [coreArithmeticDef_1456, WittSubspaceNs32.mvpolyPolyCoeffDef_46]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.prod_le_lem hG hc fun l _ => ?_) (by omega)
  unfold WittSubspaceNs32.wittSubspaceDef_452
  refine ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2024 hG ?_ ?_
  · exact hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG (ν.core_arithmetic_le_lem_4300 hG (i := i)) (hG.up (ν.core_arithmetic_le_lem_4586 hG (hr _)) (by omega))) (by omega)
  · exact ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.matrix_linear_le_lem_14 hG)
      (ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ν.core_arithmetic_le_lem_4586 hG (hr _)) (show i ≤ i + 1 by omega)) (ν.core_arithmetic_le_lem_4300 hG (i := i)))

theorem combinatorics_graph_le_of_coeff_lem_8 (hu : ArtinGaloisNs2758 d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.CombinatoricsGraphNs350.size u ≤ G^[i + 2] b := by
  refine ν.combinatorics_graph_le_of_coeff_lem_2 hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end IsSubadditiveTensorNorm

end Arithmetic2.CurveReduction
