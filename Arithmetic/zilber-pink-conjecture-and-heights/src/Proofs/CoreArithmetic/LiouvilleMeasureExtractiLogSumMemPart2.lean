module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCompactAbsLePart2
public import Proofs.WittSubspace.LiouvilleMeasureExtractiClProdNeZeroPart2
import Proofs.CoreArithmetic.CoreArithmeticOrientedNsOrientedSum404Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem log_sum_mem_of_exp_lem_2 (C : MinimalFlatLiouvilleBundle) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlaneR2) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_eq_hyp_66 j h G : ℝ} (val_fld_4128 : 0 < h_eq_hyp_66) (hj : 0 ≤ j)
    (hG : Flat.PolynomialRingsNs1990 y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
    (h_step_hyp_7972 : MatrixLinearReductionNs T y (C.F.val (core_arithmetic_eq_lem_4396 T y) - h_eq_hyp_66) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → WittSubspaceNs78 V) :
    ∑ ℓ ∈ S, Real.log ℓ *
      (C.F.val (core_arithmetic_eq_lem_4396 (tensorKronecker T (z ℓ).sum_iff_lem_44) y) - core_arithmetic_eq_lem_154 C.F.toLogPlacedTensorCost ℓ G (tensorKronecker T (z ℓ).sum_iff_lem_44) y) ≤ h + j := by
  haveI : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := WittSubspaceNs78.prod_ne_zero_lem_8 fun i : S => z i
  obtain ⟨ord, h_step_hyp_30152, ht⟩ := CoreArithmeticOrientedNs.mvpoly_poly_mem_lem_6 t
  have matrix_eq_of_mvpoly_poly_lem_14 : CoreArithmeticOrientedNs.CoreArithmeticUnitNs (tensorKronecker T w.sum_iff_lem_44) y ord (h + 0) (j + 0)
      {F | C.F.val (core_arithmetic_eq_lem_4396 (tensorKronecker T w.sum_iff_lem_44) y) - h_eq_hyp_66 ≤ F.val (core_arithmetic_eq_lem_4396 (tensorKronecker T w.sum_iff_lem_44) y)} := by
    refine (CoreArithmeticOrientedNs.core_arithmetic_prop_of_log_exp_lem h_step_hyp_30152 ht A hA (fun F hF => h_step_hyp_7972 F ?_) hh).tensorKronecker
      (CoreArithmeticOrientedNs.inj_exists_lem_32 h_step_hyp_30152 w) h0 w.witt_subspace_ne_zero_lem_298
    rw [Set.mem_setOf_eq, C.F.mul _ _ y h0 w.witt_subspace_ne_zero_lem_298, F.mul _ _ y h0 w.witt_subspace_ne_zero_lem_298] at hF
    linarith [CoreArithmeticOrientedNs.abs_eventually_lem_38 C.F F w y]
  have hsum := CoreArithmeticOrientedNs.CoreArithmeticUnitNs.log_sum_le_lem_172 C (hT.tensorKronecker w.witt_subspace_eq_lem_48)
    (core_arithmetic_ne_zero_lem_108 h0 w.witt_subspace_ne_zero_lem_298) val_fld_4128 (by linarith) hG h_ne_zero_hyp_1506 matrix_eq_of_mvpoly_poly_lem_14 hS
  simp only [add_zero] at hsum
  refine le_trans (sum_le_sum fun ℓ hℓ => ?_) hsum
  exact mul_le_mul_of_nonneg_left (CoreArithmeticOrientedNs.core_arithmetic_le_lem_4898 (hS ℓ hℓ)
    ((C.F.convex_measure_eq_lem_3028 y).trans_le hG) h_ne_zero_hyp_1506 hw h0 ⟨ℓ, hℓ⟩) (Real.log_natCast_nonneg ℓ)

theorem core_arithmetic_prop_of_prime_lem_8 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlaneR2) {G : ℝ}
    (hG : Flat.PolynomialRingsNs1990 y ≤ G)
    (h_ne_zero_hyp_1506 : 0 < G) : ArtinGaloisNs2378 C.F.toLogPlacedTensorCost ℓ G y := by
  intro z
  have h1 := log_sum_mem_of_exp_lem_2 (h_eq_hyp_66 := 1) (j := 0) (h := 0) C (core_arithmetic_exists_lem_546 (A := Unit) univ)
    (core_arithmetic_ne_zero_lem_664 univ) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _) one_pos le_rfl
    hG h_ne_zero_hyp_1506 (fun F _ => by simpa using combinatorics_graph_prop_lem_414 (M := Unit) F univ_nonempty y)
    (fun a => by simp [core_arithmetic_prop_lem_1934]) {ℓ} (by simpa using hℓ) fun _ => z
  have he : CoreArithmeticNs1324 (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Unit) (univ : Finset V)) z.sum_iff_lem_44) z.sum_iff_lem_44 :=
    CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.uniqueProd _ _) fun x => by simp [tensorKronecker, core_arithmetic_prop_lem_1934]
  have hd := CoreArithmeticOrientedNs.core_arithmetic_ne_zero_lem_384 hℓ ((C.F.convex_measure_eq_lem_3028 y).trans_le hG) h_ne_zero_hyp_1506 he z.witt_subspace_ne_zero_lem_298
  simp only [CoreArithmeticOrientedNs.sumDef_404] at hd
  simp only [sum_singleton, add_zero, hd] at h1
  by_contra hc
  linarith [mul_pos (Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt)) (sub_pos.2 (not_le.1 hc))]

theorem log_sum_mem_of_exp_lem (C : MinimalFlatLiouvilleBundle) {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (y : V → EuclideanPlaneR2) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_eq_hyp_66 j h G : ℝ} (val_fld_4128 : 0 < h_eq_hyp_66) (hj : 0 ≤ j)
    (hG : Flat.PolynomialRingsNs1990 y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
    (h_step_hyp_7972 : MatrixLinearReductionNs T y (C.F.val (core_arithmetic_eq_lem_4396 T y) - h_eq_hyp_66) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (core_arithmetic_eq_lem_4396 T y) - IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, h_le_hyp_2984⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz : ∀ ℓ : ℕ, ∃ z : WittSubspaceNs78 V, core_arithmetic_eq_lem_154 C.F.toLogPlacedTensorCost ℓ G (tensorKronecker T z.sum_iff_lem_44) y - C.F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) <
      IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ G T y + ε := fun ℓ => by
    obtain ⟨r, ⟨z, rfl⟩, hr⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : WittSubspaceNs78 V, r = core_arithmetic_eq_lem_154 C.F.toLogPlacedTensorCost ℓ G (tensorKronecker T z.sum_iff_lem_44) y - C.F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y)})
      ⟨_, ⟨0, finZeroElim, finZeroElim⟩, rfl⟩ hε
    exact ⟨z, hr⟩
  choose z hz using hz
  have key := log_sum_mem_of_exp_lem_2 C hT h0 y t A hA val_fld_4128 hj hG h_ne_zero_hyp_1506 h_step_hyp_7972 hh S hS z
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (core_arithmetic_eq_lem_4396 T y) - IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ G T y) ≤
      ∑ ℓ ∈ S, (Real.log ℓ *
        (C.F.val (core_arithmetic_eq_lem_4396 (tensorKronecker T (z ℓ).sum_iff_lem_44) y) - core_arithmetic_eq_lem_154 C.F.toLogPlacedTensorCost ℓ G (tensorKronecker T (z ℓ).sum_iff_lem_44) y) +
        Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [C.F.mul _ _ y h0 (z ℓ).witt_subspace_ne_zero_lem_298, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith

def _root_.PlacedTensorLiouville.MinimalFlatLiouvilleBundle.primeDef_236 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : V → EuclideanPlaneR2) (hy : 0 < Flat.PolynomialRingsNs1990 y) : CoreArithmeticNs1488 V :=
  LiouvilleMeasureExtraction.primeDef_236 hℓ (C.F.convex_measure_eq_lem_3028 y).le hy (core_arithmetic_prop_of_prime_lem_8 C hℓ y le_rfl hy)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
