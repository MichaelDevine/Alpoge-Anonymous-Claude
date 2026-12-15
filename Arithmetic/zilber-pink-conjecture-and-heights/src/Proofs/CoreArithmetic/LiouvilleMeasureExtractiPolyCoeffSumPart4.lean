module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiCoreArithmeticEq
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1266SumProdEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def IsPolyCoeffSumEqPred (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (IsPolyCoeffSumIffPred A t x).coeff k

private theorem coeff_prod_prop_of_poly_sum_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    IsPolyCoeffSumEqPred A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [IsPolyCoeffSumEqPred, IsPolyCoeffSumIffPred, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem log_le_of_poly_nat_deg_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (core_arithmetic_eq_lem_4396 (IsPolyCoeffSumEqPred A k t) y) ≤ F.val (core_arithmetic_eq_lem_4396 t y) + F.g y * Real.log (N + 1) := by
  have diff_on_diff_exists_lem_8 : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.log_le_lem_16 y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.matrix_linear_prop_lem_2592 _ y isEmptyElim, F.matrix_linear_prop_lem_2592 t y isEmptyElim, zero_add]
    exact diff_on_diff_exists_lem_8
  by_cases h0 : IsPolyCoeffSumEqPred A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.tensor_liouville_le_lem_6 _) diff_on_diff_exists_lem_8
  have he : IsPolyCoeffSumEqPred A k t =
      ∑ ρ : Fin (N + 1), (CoreArithmeticNs1266.norm_le_lem_1096 ρ).coeff k • fun x => (IsPolyCoeffSumIffPred A t x).eval (CoreArithmeticNs1266.coreArithmeticDef_22 ρ) := by
    funext x
    rw [Finset.sum_apply, IsPolyCoeffSumEqPred, CoreArithmeticNs1266.coeff_prop_of_nat_deg_lem_2 (IsPolyCoeffSumIffPred A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.log_card_sum_le_lem_2 _ y (s := F.val (core_arithmetic_eq_lem_4396 t y)) (fun ρ _ => F.tensor_liouville_le_lem_2 ((TensorRestricts.smul _ _).trans
    ⟨_, fun x => CoreArithmeticNs1266.core_arithmetic_eq_lem_5916 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
include hG h_ne_zero_hyp_1506

private theorem WittSubspaceNs1116.IsPolyCoeffSumEqPred (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : WittSubspaceNs1116 F ℓ G y T r) :
    WittSubspaceNs1116 F ℓ G y (IsPolyCoeffSumEqPred A k T) (r + G * Real.log (N + 1)) := by
  simpa using WittSubspaceNs1116.map h_ne_zero_hyp_1506 (PlacedTensorLiouville.LiouvilleMeasureExtraction.IsPolyCoeffSumEqPred A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [coeff_prod_prop_of_poly_sum_lem, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.witt_subspace_prop_of_sum_lem_4 _ (coeff_prod_prop_of_poly_sum_lem A k s))
    (fun t => (log_le_of_poly_nat_deg_lem A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem WittSubspaceNs1116.core_arithmetic_le_of_poly_lem {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CoreArithmeticNs3546 A e S T)
    (h0 : S ≠ 0) (h : WittSubspaceNs1116 F ℓ G y T r) : core_arithmetic_eq_lem_154 F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine core_arithmetic_le_of_log_lem_36 (C := G) (n := D) fun m _ => WittSubspaceNs1116.witt_subspace_le_lem_568 h_ne_zero_hyp_1506 ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : PlacedTensorLiouville.LiouvilleMeasureExtraction.IsPolyCoeffSumEqPred B (e * m) (tensorPower m T) = tensorPower m S := by
    funext x
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := poly_coeff_eq_lem_6.1 (hA.tensorPower m) x
    rw [PlacedTensorLiouville.LiouvilleMeasureExtraction.IsPolyCoeffSumEqPred, hq, Polynomial.coeff_X_pow_mul']
    simp [polynomial_rings_eq_lem_1442]
  rw [← hS]
  refine WittSubspaceNs1116.IsPolyCoeffSumEqPred hG h_ne_zero_hyp_1506 B (e * m) (fun a b => ?_) (h.tensorPower h_ne_zero_hyp_1506 m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG h_ne_zero_hyp_1506 in
theorem CoreArithmeticNs3546.poly_prop_lem_2 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CoreArithmeticNs3546 A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, CoreArithmeticNs3546 B e (tensorKronecker S U) (tensorKronecker T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, poly_coeff_eq_lem_6.2 fun x => ?_⟩
  obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := poly_coeff_eq_lem_6.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, polynomial_rings_eq_lem_1442]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [IsPolyCoeffSumIffPred, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [tensorKronecker, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [core_arithmetic_eq_lem_15176]), zero_mul]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
