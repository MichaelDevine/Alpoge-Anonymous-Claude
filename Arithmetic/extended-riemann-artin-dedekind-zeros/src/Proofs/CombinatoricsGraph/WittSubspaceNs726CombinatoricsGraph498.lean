module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.WittSubspace.AnalyticZeroFreePadicPrimeLe
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs726

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs254

section General

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

def combinatoricsGraphDef_498 (D : ConvexMeasureNs2026.Data2 M k) (v : Fin k) : ConvexMeasureNs2026.Data2 M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  IsMatrixLePred24 := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem combinatorics_graph_eq_lem_1196 (D : ConvexMeasureNs2026.Data2 M k) (v : Fin k) (N : ℕ) :
    (combinatoricsGraphDef_498 D v).polynomialRingsDef_1168 N = (matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (D.g v) (2 * D.R v) N) := by
  rw [Data2.det_eq_lem_26]
  show (⨅ _ : Fin 1, (matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem combinatorics_graph_ne_lem_14 (D : ConvexMeasureNs2026.Data2 M k) (v : Fin k) (N : ℕ) : D.polynomialRingsDef_1168 N ≤ (combinatoricsGraphDef_498 D v).polynomialRingsDef_1168 N :=
  le_iInf fun _ => iInf_le _ v

theorem combinatorics_graph_prop_lem_1600 (D : ConvexMeasureNs2026.Data2 M k) {v w : Fin k} (h : w ≠ v) :
    (combinatoricsGraphDef_498 D v).MatrixLinearNs2764 (D.g w 0 1, -D.g w 0 0) := by
  have coeff_ne_zero_of_val_lem : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.IsMatrixLePred24 (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => coeff_ne_zero_of_val_lem ?_, fun _ => coeff_ne_zero_of_val_lem⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem card_eq_lem_618 (D : ConvexMeasureNs2026.Data2 M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((combinatoricsGraphDef_498 D v).polynomialRingsDef_1168 (n + Multiset.card r)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 D r) n (n + Multiset.card r)) =
      (combinatoricsGraphDef_498 D v).polynomialRingsDef_1168 n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [AnalyticZeroFree.combinatoricsGraphDef_328, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, matrix_coeff_nat_deg_lt_lem]
    exact CoreArithmeticNs170.Sub.matrix_eq_lem_2506 _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : AnalyticZeroFree.combinatoricsGraphDef_328 D (w ::ₘ r) = matrixMatrixDef_274 (D.g w) 0 * AnalyticZeroFree.combinatoricsGraphDef_328 D r := by
      simp only [AnalyticZeroFree.combinatoricsGraphDef_328, Multiset.map_cons, Multiset.prod_cons]
    have hmul : matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        matrixDef_328 (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 D r) n (n + Multiset.card r) := by
      rw [matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ (by have := AnalyticZeroFree.card_nat_deg_abs_le_lem D r; omega), matrix_linear_eq_of_mvpoly_poly_lem_444]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      (combinatoricsGraphDef_498 D v).det_eq_lem_368 (combinatorics_graph_prop_lem_1600 D hw), ih']

theorem combinatorics_graph_le_of_card_lem_2 (D : ConvexMeasureNs2026.Data2 M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : AnalyticZeroFree.IsCardNatDegLePred D e m N ≤ AnalyticZeroFree.IsCardNatDegLePred D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (AnalyticZeroFree.combinatorics_graph_le_of_card_lem_4 D (by rw [Multiset.card_add]; omega) w)

theorem card_eq_lem_394 (D : ConvexMeasureNs2026.Data2 M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    AnalyticZeroFree.IsCardNatDegLePred D e (a + b) n =
      (AnalyticZeroFree.IsCardNatDegLePred D e a (n + Multiset.card b)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 D b) n (n + Multiset.card b)) := by
  have hP : AnalyticZeroFree.combinatoricsGraphDef_328 D (a + b) = AnalyticZeroFree.combinatoricsGraphDef_328 D a * AnalyticZeroFree.combinatoricsGraphDef_328 D b := by
    simp only [AnalyticZeroFree.combinatoricsGraphDef_328, Multiset.map_add, Multiset.prod_add]
  rw [AnalyticZeroFree.IsCardNatDegLePred, AnalyticZeroFree.IsCardNatDegLePred, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    core_arithmetic_eq_of_nat_deg_lem_4 _ (by have := AnalyticZeroFree.card_nat_deg_abs_le_lem D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem combinatorics_graph_eq_lem_1874 (D : ConvexMeasureNs2026.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.PolynomialRingsNs1248 + 1) (N : ℕ) :
    AnalyticZeroFree.IsCardNatDegLePred D e (AnalyticZeroFree.combinatoricsGraphDef_600 D) N = D.matrix_linear_le_lem_2438 e N := by
  have hcard : Multiset.card (AnalyticZeroFree.combinatoricsGraphDef_600 D) = 2 * D.PolynomialRingsNs1248 := by
    rw [AnalyticZeroFree.combinatoricsGraphDef_600, Multiset.card_bind, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have mvpoly_poly_tot_deg_le_lem_206 : AnalyticZeroFree.combinatoricsGraphDef_328 D (AnalyticZeroFree.combinatoricsGraphDef_600 D) = D.matrix_linear_le_lem_1336 := by
    simp [AnalyticZeroFree.combinatoricsGraphDef_328, AnalyticZeroFree.combinatoricsGraphDef_600, Multiset.map_bind, Multiset.prod_bind, ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1336,
      Finset.prod_eq_multiset_prod]
  simp only [AnalyticZeroFree.IsCardNatDegLePred, mvpoly_poly_tot_deg_le_lem_206, ConvexMeasureNs2026.Data2.matrix_linear_le_lem_2438, min_eq_left he]
  rw [hcard]

theorem combinatorics_graph_ne_zero_lem_454 (D : ConvexMeasureNs2026.Data2 M k) (r : Multiset (Fin k)) : AnalyticZeroFree.combinatoricsGraphDef_328 D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply ConvexMeasureNs168.matrix_det_sum_ne_zero_lem_4 D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [matrixMatrixDef_274] at h1 h2
  simp [h1, h2]

theorem card_eq_lem_34 (D : ConvexMeasureNs2026.Data2 M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    ConvexMeasureNs826.matrixLinearDef_900 (A.map (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 D r) n (n + Multiset.card r))) = ConvexMeasureNs826.matrixLinearDef_900 A := by
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 D r) n (n + Multiset.card r)) A,
    matrix_linear_prop_of_nat_deg_lem_2 (combinatorics_graph_ne_zero_lem_454 D r) n _ (AnalyticZeroFree.card_nat_deg_abs_le_lem D r), inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
    add_zero]

variable [Infinite K]

theorem artin_galois_eq_lem_2258 (D : ConvexMeasureNs2026.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.PolynomialRingsNs1248) {m : Multiset (Fin k)}
    (hm : m ≤ AnalyticZeroFree.combinatoricsGraphDef_600 D) {p : K × K} (hp : D.MatrixLinearNs2764 p) {N : ℕ} (hN : e ≤ N) :
    (AnalyticZeroFree.IsCardNatDegLePred D e m N).map (matrixDef_770 p N) = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : AnalyticZeroFree.IsCardNatDegLePred D e m N ≤ D.matrix_linear_le_lem_2438 e N := by
      have := combinatorics_graph_le_of_card_lem_2 D (e := e) (N := N) (m := m) (by omega) (AnalyticZeroFree.combinatoricsGraphDef_600 D - m)
      rwa [add_tsub_cancel_of_le hm, combinatorics_graph_eq_lem_1874 D (by omega)] at this
    refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h1).trans ?_
    rw [← D.matrix_le_lem_62 e hp]
    exact le_iSup (fun e' => ((D.matrixLinearDef_1052 e).b e').map (matrixDef_770 p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := combinatorics_graph_le_of_card_lem_2 D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, AnalyticZeroFree.card_le_lem_1102] at h0
      exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (isUnit_iff_ne_zero.2 hαβ), ← CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_5736, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (AnalyticZeroFree.combinatorics_graph_le_of_card_lem_12 D (by omega) α β)

theorem combinatorics_graph_eq_lem_5448 (D : ConvexMeasureNs2026.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.PolynomialRingsNs1248) {m : Multiset (Fin k)}
    (hm : m ≤ AnalyticZeroFree.combinatoricsGraphDef_600 D) {N : ℕ} (hN : e ≤ N) :
    ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred D e m (N + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred D e m N) + D.rho e := by
  obtain ⟨p, hp⟩ := ConvexMeasureNs168.prod_ne_zero_lem_50 D
  have hq : D.MatrixLinearNs2764 (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h ⊢
      linear_combination -h
  have hC : (AnalyticZeroFree.IsCardNatDegLePred D e m (N + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) N) = AnalyticZeroFree.IsCardNatDegLePred D e m N :=
    AnalyticZeroFree.combinatorics_graph_eq_of_card_lem D (α := p.2) (β := -p.1) hq (by omega)
  have coeff_ne_zero_of_val_lem : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have det_exists_lem_30 : AnalyticZeroFree.IsCardNatDegLePred D e m (N + 1) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_770 p (N + 1)) ⊥ =
      (AnalyticZeroFree.IsCardNatDegLePred D e m N).map (matrixDef_328 p.2 (-p.1) N) := by
    rw [matrix_linear_prop_lem_1500 hp.1 N, inf_comm, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, hC]
  have hinj : ConvexMeasureNs826.matrixLinearDef_900 ((AnalyticZeroFree.IsCardNatDegLePred D e m N).map (matrixDef_328 p.2 (-p.1) N)) = ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred D e m N) := by
    rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixDef_328 p.2 (-p.1) N) (AnalyticZeroFree.IsCardNatDegLePred D e m N), CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_6244 coeff_ne_zero_of_val_lem N,
      inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixDef_770 p (N + 1)) (AnalyticZeroFree.IsCardNatDegLePred D e m (N + 1)), det_exists_lem_30, hinj,
    artin_galois_eq_lem_2258 D he hm hp (by omega), D.witt_subspace_eq_lem_1346 hp e]
  ring

theorem combinatorics_graph_eq_lem_4826 (D : ConvexMeasureNs2026.Data2 M k) {e : ℕ} (he : e ≤ 2 * D.PolynomialRingsNs1248) {m : Multiset (Fin k)}
    (hm : m ≤ AnalyticZeroFree.combinatoricsGraphDef_600 D) {N : ℕ} (hN : e ≤ N) :
    ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred D e m N) = ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred D e m e) + (N - e : ℕ) * D.rho e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [combinatorics_graph_eq_lem_5448 D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end General

open PlacedTensorLiouville.MatrixLinearNs110

theorem combinatorics_graph_le_lem_1698 {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.PolynomialRingsNs1248) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ AnalyticZeroFree.combinatoricsGraphDef_600 E.toData2) :
    (E.R v : ℝ) * (E.matrixLinearDef_1052 e).artinGaloisDef_56 - (E.matrixLinearDef_1052 e).matrixDef_630 (E.g v) (E.z v) (E.R v) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e (m + Multiset.replicate (2 * E.R v) v) e) -
        ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set IsCombinatoricsGraphLtPred14 := AnalyticZeroFree.combinatoricsGraphDef_600 E.toData2 - m' with h_prod_mem_hyp_4
  have hsum : m' + IsCombinatoricsGraphLtPred14 = AnalyticZeroFree.combinatoricsGraphDef_600 E.toData2 := add_tsub_cancel_of_le hm
  have hmn : m ≤ AnalyticZeroFree.combinatoricsGraphDef_600 E.toData2 := le_trans (Multiset.le_add_right m _) hm
  have h_step_hyp_51620 : Multiset.count v (AnalyticZeroFree.combinatoricsGraphDef_600 E.toData2) = 2 * E.R v := by
    rw [AnalyticZeroFree.combinatoricsGraphDef_600, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have h_step_hyp_56182 : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have h_step_hyp_868 : ∀ w ∈ IsCombinatoricsGraphLtPred14, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [h_prod_mem_hyp_4, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' N) - ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m N) =
      ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' e) - ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m e) := by
    intro N hN
    rw [combinatorics_graph_eq_lem_4826 E.toData2 he hm hN, combinatorics_graph_eq_lem_4826 E.toData2 he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card IsCombinatoricsGraphLtPred14 →
      ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).b n) - ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).b n ⊓
          (matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) n)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' e) - ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m e) := by
    intro n hn
    change ConvexMeasureNs826.matrixLinearDef_900 (E.matrix_linear_le_lem_2438 e n) - ConvexMeasureNs826.matrixLinearDef_900 (E.matrix_linear_le_lem_2438 e n ⊓
      (matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) n)) ≤ _
    have hF : AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m (n + Multiset.card IsCombinatoricsGraphLtPred14) ≤
        (matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) (n + Multiset.card IsCombinatoricsGraphLtPred14)) := by
      calc AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m (n + Multiset.card IsCombinatoricsGraphLtPred14)
          ≤ ((combinatoricsGraphDef_498 E.toData2 v).polynomialRingsDef_1168 (n + Multiset.card IsCombinatoricsGraphLtPred14 + Multiset.card m)).tensorLiouvilleDef_10
              (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 E.toData2 m) (n + Multiset.card IsCombinatoricsGraphLtPred14)
                (n + Multiset.card IsCombinatoricsGraphLtPred14 + Multiset.card m)) :=
            CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((E.matrix_linear_ne_zero_lem_528 (by omega)).trans (combinatorics_graph_ne_lem_14 E.toData2 v _))
        _ = _ := by rw [card_eq_lem_618 E.toData2 v m hvm, combinatorics_graph_eq_lem_1196]
    have h_mem_hyp_2840 : AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m (n + Multiset.card IsCombinatoricsGraphLtPred14) ≤
        AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' (n + Multiset.card IsCombinatoricsGraphLtPred14) := combinatorics_graph_le_of_card_lem_2 E.toData2 (by omega) _
    have hH : E.matrix_linear_le_lem_2438 e n = (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' (n + Multiset.card IsCombinatoricsGraphLtPred14)).tensorLiouvilleDef_10
        (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 E.toData2 IsCombinatoricsGraphLtPred14) n (n + Multiset.card IsCombinatoricsGraphLtPred14)) := by
      rw [← combinatorics_graph_eq_lem_1874 E.toData2 (by omega) n, ← hsum, card_eq_lem_394]
    have hY : (E.matrix_linear_le_lem_2438 e n).map (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 E.toData2 IsCombinatoricsGraphLtPred14) n (n + Multiset.card IsCombinatoricsGraphLtPred14)) ≤
        AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' (n + Multiset.card IsCombinatoricsGraphLtPred14) := by
      rw [hH]
      exact CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _
    have h_le_hyp_4622 : (E.matrix_linear_le_lem_2438 e n).map (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 E.toData2 IsCombinatoricsGraphLtPred14) n (n + Multiset.card IsCombinatoricsGraphLtPred14)) ⊓
          (matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) (n + Multiset.card IsCombinatoricsGraphLtPred14)) =
        (E.matrix_linear_le_lem_2438 e n ⊓ (matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) n)).map
          (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 E.toData2 IsCombinatoricsGraphLtPred14) n (n + Multiset.card IsCombinatoricsGraphLtPred14)) := by
      rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, ← combinatorics_graph_eq_lem_1196, ← combinatorics_graph_eq_lem_1196, card_eq_lem_618 E.toData2 v IsCombinatoricsGraphLtPred14 h_step_hyp_868 n]
    have h_step_hyp_1826 := ConvexMeasureNs826.convex_measure_eq_lem_6674 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' (n + Multiset.card IsCombinatoricsGraphLtPred14))
      ((matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) (n + Multiset.card IsCombinatoricsGraphLtPred14)))
    have h_eq_hyp_9494 := ConvexMeasureNs826.convex_measure_eq_lem_6674
      ((E.matrix_linear_le_lem_2438 e n).map (matrixCoeffDef_6 (AnalyticZeroFree.combinatoricsGraphDef_328 E.toData2 IsCombinatoricsGraphLtPred14) n (n + Multiset.card IsCombinatoricsGraphLtPred14)))
      ((matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) (n + Multiset.card IsCombinatoricsGraphLtPred14)))
    have hsup := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (sup_le_sup_right hY
      ((matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) (n + Multiset.card IsCombinatoricsGraphLtPred14))))
    have hinf := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_inf h_mem_hyp_2840 hF)
    rw [h_le_hyp_4622, card_eq_lem_34, card_eq_lem_34] at h_eq_hyp_9494
    have hc := hconst (n + Multiset.card IsCombinatoricsGraphLtPred14) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.matrixLinearDef_1052 e).tendsto_eq_of_matrix_det_lem (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => matrixDef_52 (E.z v) (E.R v))
  have MatrixLinearNs352 := (E.matrixLinearDef_1052 e).tendsto_eq_of_matrix_det_lem (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 MatrixLinearNs352
  simp only [Fin.sum_univ_one, iInf_const, CoreArithmeticNs170.Sub.matrix_mem_lem, inf_top_eq] at T1 MatrixLinearNs352
  have hlim := le_of_tendsto (MatrixLinearNs352.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).b (n + 2 * E.R v)) - ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).b n) -
      (ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).b (n + 2 * E.R v) ⊓
        (matrixDef_52 (E.z v) (E.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).b n)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m' e) - ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 e m e)
    linarith⟩)
  have matrix_eq_zero_lem_168 := (E.matrixLinearDef_1052 e).convex_measure_eq_lem_3672 hg (2 * E.R v)
  unfold MatrixLinearNs1896.matrixDef_630
  push_cast at matrix_eq_zero_lem_168
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs726

