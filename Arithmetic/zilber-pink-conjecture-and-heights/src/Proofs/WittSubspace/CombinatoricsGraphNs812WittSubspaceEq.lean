import Proofs.WittSubspace.CoreArithmeticNs156SumExistsPred48
import Proofs.WittSubspace.WittSubspaceNs404Matrix228Part2

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812
open Arithmetic2.E.CoreArithmeticNs156

open WittJetPolynomials WittJetPolynomials.WittSubspacePolyNs in
theorem witt_subspace_eq_lem_608 : IsWittSubspaceEqPred1352 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 (A := CombinatoricsGraphNs4 n m) (C := Option (Fin q) × IsMvpolyPolyIdealExistsPred180 p n m l c T)
    (k := k) (fun a => a.wt (wittSubspaceDef_598 p)) (fun cc => core_arithmetic_eq_of_matrix_lem_476 p n m l c T cc.2) hx0 hx1
    (by rw [sum_eq_lem_2632]; simpa [mass_2] using hx)
    (fun cc a' => matrixDef p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => witt_subspace_le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * matrixDef p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨witt_subspace_eq_of_mvpoly_poly_lem u, witt_subspace_ne_zero_lem_88 hu0, supp_abs_le_lem u, ?_, fun b i => witt_subspace_prop_lem_944 (hsome b) i,
    fun b e i0 i => mvpoly_poly_prop_of_witt_lem_6 (B' b) e i0 i (core_arithmetic_prop_of_prime_zmod_lem_10 (hsome b) i),
    fun b e i0 => mvpoly_poly_sum_prop_lem_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_lem u) hd
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, a.wt (wittSubspaceDef_654 p i) ≤ (l + c) * T := fun i => by
    have := witt_subspace_prop_lem_944 hnone i (IsCoreArithmeticEqPred10 a) (by rwa [core_arithmetic_eq_lem_248, witt_subspace_eq_lem_1172])
    rwa [supp_exists_lem_42] at this
  rw [supp_exists_lem_42, sum_eq_lem_1808]
  calc ∑ i, a.wt (wittSubspaceDef_654 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => mvpoly_poly_ideal_exists_lem_42 i
    _ = n * ((l + c) * T) := by simp

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem witt_subspace_eq_lem_2812 : IsWittSubspaceEqPred892 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (WittSubspaceNs404.matrixDef_228 (WittVector p K))
  obtain ⟨Q, rfl⟩ := WittSubspaceNs404.combinatorics_graph_iff_lem_18 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have val_fld_2864 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), witt_subspace_iff_lem_44.2 ⟨fun i => supp_iff_lem_50.2 fun a ha => ?_, ?_⟩⟩
  · have mvpoly_poly_ideal_exists_lem_42 := hP.up 0 i
    rw [show WittSubspaceNs404.matrixDef_228 (WittVector p K) 0 = 1 from rfl, WittJetPolynomials.core_arithmetic_eq_lem_248, WittJetPolynomials.witt_subspace_eq_lem_1172] at mvpoly_poly_ideal_exists_lem_42
    have hinj : Function.Injective fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := mvpoly_poly_ideal_exists_lem_42 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [WittSubspaceNs404.witt_subspace_eq_lem_2946, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he matrix_linear_eq_lem_4016
    refine witt_subspace_iff_lem_34.2 fun I a ha => ?_
    have h := WittSubspaceNs404.witt_subspace_le_of_witt_supp_lem hP v (Nat.not_dvd_of_pos_of_lt he (matrix_linear_eq_lem_4016.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg val_fld_2864 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [WittSubspaceNs404.witt_subspace_eq_lem_3048, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812
