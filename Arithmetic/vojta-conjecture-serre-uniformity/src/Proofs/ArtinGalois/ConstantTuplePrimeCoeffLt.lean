import Proofs.MatrixLinear.ConstantTupleMatrixLinearLe
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open MatrixLinearNs1690

namespace Place
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def IsPrimeCoeffLtPred (l : L) (h : 0 < dep l) : ConvexMeasureNs106 dep := ⟨(l, 0), h⟩

theorem coeff_eq_lem_426 (l : L) (h : 0 < dep l) : (threeSiteGhzOrWittVar p dep K l).coeff 0 = X (IsPrimeCoeffLtPred l h) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  exact dif_pos h

theorem artin_galois_eq_lem_1462 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K y) (X (IsPrimeCoeffLtPred l h)) = (y l : CoreArithmeticNs16 K dep) + X (IsPrimeCoeffLtPred l h) := by
  rw [mvpoly_poly_eq_lem_4, ArtinGaloisNs1088.witt_eq_lem_34, ideal_eq_lem_354]
  show ((wittDef_82 p (CoreArithmeticNs16 K dep) y + threeSiteGhzOrWittVar p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_coeff_eq_lem_84, coeff_eq_lem_426 l h]

theorem artin_galois_mem_of_mvpoly_poly_lem_132 {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* CoreArithmeticNs16 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω 1 := by
  have mul : ∀ {Q : CoreArithmeticNs16 K dep} (R : CoreArithmeticNs16 K dep), Q ∈ IsSubmoduleAbsLePred4 p dep K ω 1 → Q * R ∈ IsSubmoduleAbsLePred4 p dep K ω 1 := fun R hQ => by
    simpa using witt_subspace_mem_lem_158 hQ (supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 hω a : R ∈ IsSubmoduleAbsLePred4 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : CoreArithmeticNs16 K dep) =
        (ψ F - ((eval g F : ℤ) : CoreArithmeticNs16 K dep)) * ψ (X l) + (ψ (X l) - (g l : CoreArithmeticNs16 K dep)) * ((eval g F : ℤ) : CoreArithmeticNs16 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem matrix_linear_mem_lem_1114 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (IsPrimeCoeffLtPred l h) ^ p ^ m) ^ j : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := K) (ω := ω) (IsPrimeCoeffLtPred l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * val_iff_lem_160 p (IsPrimeCoeffLtPred l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact supp_abs_exists_lem_4 (e ▸ h1) j

theorem artin_galois_mem_lem_384 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : ArtinGaloisNs1088 p L K} {Q : CoreArithmeticNs16 K dep} (h : mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred4 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : CoreArithmeticNs16 K dep) : R * Q ^ a * R' ∈ submoduleDef_36 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine witt_subspace_mem_lem_166 hω ?_ _
  rw [submoduleDef_36, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact WittSubspaceNs372.matrix_linear_le_lem_1962 (abs_mem_lem_22 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem mvpoly_poly_mem_lem_228 {T : Finset (CombinatoricsGraphNs618 ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : CombinatoricsGraphNs618 ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    mvpoly_poly_eq_lem_4 (absDef_140 ι κ φ (m + 1) s) _ (wittDef_82 p _ y) (IsCoreArithmeticEqPred10 p (m + 1) (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) ∈ IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 T) 1 := by
  refine artin_galois_mem_of_mvpoly_poly_lem_132 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 T)
    ((((mvpoly_poly_eq_lem_4 (absDef_140 ι κ φ (m + 1) s) _ (wittDef_82 p _ y)).comp ((IsCoreArithmeticEqPred10 p (m + 1)).comp
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < absDef_140 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) ((threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0) =
      X (IsPrimeCoeffLtPred _ h0) := by
    rw [coeff_eq_lem_426 l (Nat.succ_pos m)]
    exact rename_X _ _
  have matrix_linear_eq_lem_9940 : ((y (.inl l) : ℤ) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) p m) _
  show mvpoly_poly_eq_lem_4 (absDef_140 ι κ φ (m + 1) s) _ (wittDef_82 p _ y) (IsCoreArithmeticEqPred10 p (m + 1) (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, IsPolynomialRingsExistsPred102, aeval_X, map_pow, map_pow, e2, artin_galois_eq_lem_1462, Nat.add_sub_cancel, add_pow_char_pow, matrix_linear_eq_lem_9940,
    add_sub_cancel_left]
  have := WittSubspaceNs372.matrix_linear_lt_lem_114 (matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := wittSubspaceDef_564 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, wittSubspaceDef_564, if_pos (hT l)] at this
end Place
open Place

theorem matrix_linear_eq_lem_11390 : IsMvpolyPolyPrimeLePred16 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ combinatoricsGraphDef_634 combinatoricsGraphDef_290 _ z ρ u p _ N y' hu _ _ hy i f gg E A complex_analytic_eq_lem_248 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ v l, artinGaloisDef_864 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold absDef_140; split <;> omega))
  have matrix_linear_eq_lem_1834 := (mvpoly_poly_supp_subset_lem_2 ι κ φ (m + 1) s k (fun _ => 0) u p combinatoricsGraphDef_634 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : CombinatoricsGraphNs618 ι κ φ s → ℤ => mvpoly_poly_mem_lem_228 (p := p) (m := m) (T := IsAbsLePred118 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [IsAbsLePred118]) y (u i f)
  generalize IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p (m + 1) (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at matrix_linear_eq_lem_1834 iU ⊢
  have h0 : 0 < absDef_140 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_eq_hyp_5042 := fun y => artin_galois_eq_lem_1462 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) y _ h0
  have h_eq_zero_hyp_74 := fun ω j => matrix_linear_mem_lem_1114 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_eq_zero_hyp_74
  generalize (X (IsPrimeCoeffLtPred _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ (m + 1) s)) = π at h_eq_hyp_5042 h_eq_zero_hyp_74
  have h_step_hyp_9896 : π ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (h_eq_zero_hyp_74 1 1)
    rw [pow_one] at this
    exact matrix_linear_le_lem_748 (by simpa using hk) this
  refine matrix_linear_mem_lem_1196.1 ?_
  have combinatoricsGraphDef_120 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodule_mem_lem_220, combinatoricsGraphDef_120, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_hyp_9772 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_prod_mem_hyp_44 : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_258 p (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_9896 j) (abs_mem_lem_232 (Submodule.sub_mem _ matrix_linear_eq_lem_1834 h_step_hyp_9896) _)) hA) (by
      rw [Nat.cast_sub h_le_hyp_9772]
      linarith)
  by_cases hj' : (gg + artinGaloisDef_1422 k s) * N < j
  · refine Submodule.mem_sup_right (matrix_linear_mem_lem_1196.2 ⟨h_prod_mem_hyp_44, h1f p _ _ _ _ _ _ (fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_702 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, witt_subspace_le_lem_392, mul_assoc]
    refine WittSubspaceNs372.witt_subspace_mem_lem_300 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _)
      (WittSubspaceNs372.matrix_linear_le_lem_1962 (WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 _ j)) ?_) _
    rwa [wittSubspaceDef_564, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : CombinatoricsGraphNs618 ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_36 (absDef_140 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y)
          (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (2 * artinGaloisDef_1422 k s * N) := fun y e => by
      have h1 := WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 (wittSubspaceDef_564 (IsAbsLePred118 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, wittSubspaceDef_564, if_pos (by simp [IsAbsLePred118])] at h1
      refine artin_galois_mem_lem_384 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _) ?_ ?_ _ _
      · rw [map_sub, h_eq_hyp_5042, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_le_hyp_9772]
        linarith
    have measurableDef_6 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ IsSubmoduleIffPred42 p (absDef_140 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (IsAbsLePred118 κ i) (2 * artinGaloisDef_1422 k s))) := fun g =>
      matrix_linear_mem_lem_1196.2 ⟨h_prod_mem_hyp_44, h1f p _ _ _ _ _ _ (fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_702 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [artinGaloisDef_864]))⟩
    refine Submodule.mem_sup_left (matrix_linear_mem_lem_602 (measurableDef_6 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact measurableDef_6 g

end Arithmetic2.ConstantTuple
