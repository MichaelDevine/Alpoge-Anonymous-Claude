module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiPadicLe26
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1266SumProdEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def IsPolyCoeffSumEqPred (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (IsPolyCoeffSumIffPred A t x).coeff k

private theorem coeff_prod_prop_of_poly_sum_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    IsPolyCoeffSumEqPred A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [IsPolyCoeffSumEqPred, IsPolyCoeffSumIffPred, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem log_le_of_poly_nat_deg_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (core_arithmetic_eq_lem_4396 (IsPolyCoeffSumEqPred A k t) y) ≤ F.val (core_arithmetic_eq_lem_4396 t y) + F.g y * Real.log (N + 1) := by
  have diff_on_diff_exists_lem_8 : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.log_le_lem_16 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.matrix_linear_prop_lem_2592 _ y fun u => hV.elim u, F.matrix_linear_prop_lem_2592 t y fun u => hV.elim u]
    simpa using diff_on_diff_exists_lem_8
  by_cases h0 : IsPolyCoeffSumEqPred A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.tensor_liouville_le_lem_6 _) diff_on_diff_exists_lem_8
  have hsum : IsPolyCoeffSumEqPred A k t = ∑ j : Fin (N + 1), (CoreArithmeticNs1266.norm_le_lem_1096 j).coeff k •
      tensorLiouvilleDef_120 (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (CoreArithmeticNs1266.coreArithmeticDef_22 j)) t := funext fun x => by
    have IsPolyCoeffNatDegLePred6 : (IsPolyCoeffSumIffPred A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [IsPolyCoeffSumEqPred, CoreArithmeticNs1266.coeff_prop_of_nat_deg_lem_2 _ IsPolyCoeffNatDegLePred6, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (CoreArithmeticNs1266.core_arithmetic_eq_lem_5916 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.log_card_sum_le_lem_2 _ y (s := F.val (core_arithmetic_eq_lem_4396 t y)) (fun j _ => F.tensor_liouville_le_lem_2 ((TensorRestricts.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
include hG h_ne_zero_hyp_1506

private theorem WittSubspaceNs1116.IsPolyCoeffSumEqPred (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : WittSubspaceNs1116 F ℓ G y T r) :
    WittSubspaceNs1116 F ℓ G y (IsPolyCoeffSumEqPred A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map h_ne_zero_hyp_1506 (LiouvilleMeasureExtraction.IsPolyCoeffSumEqPred A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.witt_subspace_prop_of_sum_lem_4 _ (coeff_prod_prop_of_poly_sum_lem A k t)) fun t => ?_).mono h_ne_zero_hyp_1506 (by simp)
  · simp only [coeff_prod_prop_of_poly_sum_lem, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (log_le_of_poly_nat_deg_lem A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem WittSubspaceNs1116.core_arithmetic_le_of_poly_lem {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CoreArithmeticNs3546 A e S T) (h0 : S ≠ 0)
    (h : WittSubspaceNs1116 F ℓ G y T r) : core_arithmetic_eq_lem_154 F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine core_arithmetic_le_of_log_lem_36 (C := G) (n := D) fun n _ => WittSubspaceNs1116.witt_subspace_le_lem_568 h_ne_zero_hyp_1506 ?_ h0
  have hn := (h.tensorPower h_ne_zero_hyp_1506 n).IsPolyCoeffSumEqPred hG h_ne_zero_hyp_1506 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.tensorPower n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG h_ne_zero_hyp_1506 in
theorem CoreArithmeticNs3546.poly_prop_lem_2 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CoreArithmeticNs3546 A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, CoreArithmeticNs3546 B e (tensorKronecker S U) (tensorKronecker T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, poly_coeff_eq_lem_6.2 fun x => ?_⟩
  obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := poly_coeff_eq_lem_6.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [polynomial_rings_eq_lem_1442, tensorKronecker]⟩
  rw [← mul_assoc, ← hq, IsPolyCoeffSumIffPred, IsPolyCoeffSumIffPred, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [core_arithmetic_eq_lem_15176]), zero_mul]
  · simp [tensorKronecker, mul_assoc]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
