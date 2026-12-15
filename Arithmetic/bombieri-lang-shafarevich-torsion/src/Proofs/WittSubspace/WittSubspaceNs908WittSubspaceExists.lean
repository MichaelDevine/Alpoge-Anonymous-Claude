import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs908WittSubspaceNe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple ConstantTuple.MatrixLinearNs1690 Arithmetic2.E.WittSubspaceNs908.WittSubspaceNs272
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 absDef_130 wittDef wittSubspaceDef_96 IsSubmoduleAbsLtPred IsSubmoduleAbsLePred12 polynomial_rings_eq_of_mvpoly_poly_lem_1040 WittSubspaceHomNs PrimeStruct134 PrimeStruct24 IsWittPrimeSuppEqZeroPred wittSubspaceDef_510 wittSumDef_2 absDef_464)

theorem witt_subspace_exists_lem_84 : IsWittSubspaceEqPred974 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn combinatoricsGraphDef_634 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, val_fld_3706, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p)
  have h_eq_hyp_7078 := fun l => Arithmetic2.E.WittSubspaceNs908.PolynomialRingsNs398.artin_galois_le_lem_42 (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, h_step_hyp_19754⟩ := (hΦ ι Unit (m + 1) s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_eq_hyp_7078 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (Nat.cast_nonneg _))
        simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := factor_zeros_in_closed_ball (r := wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (MatrixLinearNs370.AlgClosureLoc6 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have exp_eventually_lem_18 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ wittSubspaceDef_510 (m + 1) k := by
    have tensorPower : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := tensorPower 4 (by norm_num)
    have h3 := tensorPower 3 (by norm_num)
    have h4 := tensorPower 1 (by norm_num)
    rw [wittSubspaceDef_510, polynomialRingsDef_772]
    nlinarith
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 2 * k ≤ polynomialRingsDef_150 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [polynomialRingsDef_150]
    omega
  generalize wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k τ = Φ at dA h_step_hyp_19754 phi ⊢
  generalize hz : (Sum.elim (fun i => wittSumDef_2 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (E i))
    fun i => WittVector.map (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) m.succ_pos).toRingHom
      (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMvpolyPolyDef_66 p (m + 1) ρ) B) = ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl i) *
        threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr i)) B) := by
    rw [witt_eq_lem_238, witt_eq_lem_238]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) B
    have t := fun y => witt_eq_lem_228 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1))
          (mvpolyPolySuppDef_24 (s := s) (ackermannBound (m + 1) k τ) (E i) (ρ i))) :=
      WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [ArtinGaloisNs1088.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (wittSubspaceDef_510 (m + 1) k) ∧ wittDef p _ (m + 1) k hn τ (wittSubspaceDef_510 (m + 1) k) (X * Φ A) ∈
        submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u)) *
          IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 (m + 1) k : ℝ)) :=
    ⟨(IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (wittSubspaceDef_510 (m + 1) k) ⊓
      (submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (s := s) (m + 1) k τ E ρ u)) *
        IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 (m + 1) k : ℝ))).comap ({
          toFun := wittDef p _ (m + 1) k hn τ (wittSubspaceDef_510 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← IsConvexMeasureExistsPred82, e]
  refine MatrixLinearNs1690.matrix_linear_mem_of_mvpoly_poly_lem _ fun a ha => ?_
  have lo := supp_iff_lem_72.1 (witt_subspace_mem_lem_156 val_fld_3706).1 a ha
  have hi := supp_iff_lem_50.1 (witt_subspace_mem_lem_156 val_fld_3706).2 a ha
  obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 matrix_linear_eq_lem_662).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have polynomial_rings_not_lem_24 := mul_le_mul_of_nonneg_left hi m0
  have prop_fld_1942 := (Nat.cast_le (α := ℝ)).2 exp_eventually_lem_18
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 polynomial_rings_not_lem_24 prop_fld_1942 dA h_step_hyp_19754 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * wittSubspaceDef_510 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ wittSubspaceDef_510 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have convexMeasureDef_106 : (N' : ℝ) / (p : ℝ) ^ m = wittSubspaceDef_510 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have abelianHeightsDef_260 := witt_subspace_mem_lem_50 e2
  have complexAnalyticDef_38 : β * Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 (m + 1) k τ) (N' / (p : ℝ) ^ m) := matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 matrix_linear_eq_lem_8308 dA)
  rw [IsConvexMeasureExistsPred82, e1, mul_assoc]
  refine ⟨matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_iff_lem_48.1 abelianHeightsDef_260) complexAnalyticDef_38), ?_⟩
  rw [wittDef, Nat.add_sub_cancel, hN', (law N N' _ _).1 abelianHeightsDef_260 (witt_subspace_iff_lem_48.2 complexAnalyticDef_38), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨supp_iff_lem_72.2 fun x hx => ?_, supp_iff_lem_50.2 fun x hx => ?_⟩, rfl⟩
    (matrix_linear_le_lem_748 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (witt_subspace_mem_lem_190 core_arithmetic_eq_lem_18972 h_step_hyp_19754)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940]
    refine ((sum_le_lem_1482 (fun l => ?_) a).trans hi).trans (by exact_mod_cast matrix_linear_mem_of_mvpoly_poly_lem_134)
    unfold wittSubspaceDef_564
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
