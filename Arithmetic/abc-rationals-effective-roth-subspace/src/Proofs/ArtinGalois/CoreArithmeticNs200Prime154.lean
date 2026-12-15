import Proofs.MatrixLinear.CoreArithmeticNs200DegreeWittSubspaceMem
import Proofs.MatrixLinear.CoreArithmeticNs200MatrixLinear2558
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open scoped NNReal BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def primeDef_154 (l : L) (h : 0 < dep l) : ConvexMeasureNs106 dep := ⟨(l, 0), h⟩

omit [Fact p.Prime] in
private theorem coeff_eq_lem_426 (l : L) (h : 0 < dep l) :
    (threeSiteGhzOrWittVar p dep K l).coeff 0 = X (primeDef_154 l h) := by
  simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, h, primeDef_154]

theorem artin_galois_eq_lem_9742 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K y) (X (primeDef_154 l h)) = (y l : CoreArithmeticNs16 K dep) + X (primeDef_154 l h) := by
  rw [mvpoly_poly_eq_lem_4, ArtinGaloisNs1088.witt_eq_lem_34, ideal_eq_lem_354]
  change ((wittDef_82 p (CoreArithmeticNs16 K dep) y + threeSiteGhzOrWittVar p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_coeff_eq_lem_84, coeff_eq_lem_426 l h]

private theorem artin_galois_mem_of_mvpoly_poly_lem_24 {ι : Type} (hω : ∀ l, 0 ≤ ω l)
    (ψ : MvPolynomial ι ℤ →+* CoreArithmeticNs16 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω 1 := by
  have mul {Q : CoreArithmeticNs16 K dep} (R : CoreArithmeticNs16 K dep) (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K ω 1) : Q * R ∈ IsSubmoduleAbsLePred4 p dep K ω 1 := by
    simpa using witt_subspace_mem_lem_158 hQ (supp_iff_lem_72.2 fun a _ => witt_subspace_le_lem_98 hω a : R ∈ IsSubmoduleAbsLePred4 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : CoreArithmeticNs16 K dep) =
        (ψ F - ((eval g F : ℤ) : CoreArithmeticNs16 K dep)) * ψ (X l) +
          (ψ (X l) - (g l : CoreArithmeticNs16 K dep)) * ((eval g F : ℤ) : CoreArithmeticNs16 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))

theorem artin_galois_mem_lem_1338 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1)
    (j : ℕ) : ((X (primeDef_154 l h) ^ p ^ m) ^ j : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * val_iff_lem_160 p (primeDef_154 l h)) = ω l := by
    change ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact supp_abs_exists_lem_4 (e ▸ WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := K) (ω := ω) (primeDef_154 l h) (p ^ m)) j

theorem artin_galois_mem_lem_102 [Finite L] (hω : ∀ l, 0 ≤ ω l)
    {y : ArtinGaloisNs1088 p L K} {Q : CoreArithmeticNs16 K dep} (h : mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred4 p dep K ω 1) {a : ℕ} {θ : ℝ}
    (hθ : θ < a) (R R' : CoreArithmeticNs16 K dep) : R * Q ^ a * R' ∈ submoduleDef_36 dep K y ω θ := by
  classical
  have := Fintype.ofFinite L
  rw [mul_comm R, mul_assoc]
  refine witt_subspace_mem_lem_166 hω ?_ _
  rw [submoduleDef_36, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact WittSubspaceNs372.matrix_linear_le_lem_1962 (abs_mem_lem_22 h a) (by rwa [mul_one])

variable {ι κ φ : Type} {m s : ℕ}

theorem mvpoly_poly_mem_lem_196 {T : Finset (PolynomialRingsNs2322 ι κ φ s)}
    (hT : ∀ l, Sum.inl l ∈ T) (y : PolynomialRingsNs2322 ι κ φ s → ℤ) (F : MvPolynomial ι ℤ) :
    mvpoly_poly_eq_lem_4 (primeDef_182 ι κ φ (m + 1) s) _ (wittDef_82 p _ y) (primeDef_264 p (m + 1)
             (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)) ∈
        IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 T) 1 := by
  refine artin_galois_mem_of_mvpoly_poly_lem_24 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 T)
    ((((mvpoly_poly_eq_lem_4 (primeDef_182 ι κ φ (m + 1) s) _ (wittDef_82 p _ y)).comp ((primeDef_264 p (m + 1)).comp
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0 : 0 < primeDef_182 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : primeDef_264 (κ := κ) (φ := φ) (s := s) p (m + 1)
      ((threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0) = X (primeDef_154 _ h0) := by
    rw [coeff_eq_lem_426 l (Nat.succ_pos m)]
    exact rename_X _ _
  have matrix_linear_eq_lem_9940 : ((y (.inl l) : ℤ) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)) ^ p ^ m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)) p m) _
  change mvpoly_poly_eq_lem_4 (primeDef_182 ι κ φ (m + 1) s) _ (wittDef_82 p _ y) (primeDef_264 p (m + 1)
    (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, IsPolynomialRingsExistsPred102, aeval_X, map_pow, map_pow, e2, artin_galois_eq_lem_9742, Nat.add_sub_cancel,
    add_pow_char_pow, matrix_linear_eq_lem_9940, add_sub_cancel_left]
  have := WittSubspaceNs372.matrix_linear_lt_lem_114
    (artin_galois_mem_lem_1338 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := wittSubspaceDef_564 T) h0 rfl 1)
  simpa [wittSubspaceDef_564, hT l] using this

theorem matrix_linear_eq_lem_10744 : IsMvpolyPolyPrimeLePred42 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A complex_analytic_eq_lem_248 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ v l, matrixDef_224 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ primeDef_182 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold primeDef_182; split <;> omega))
  have matrix_linear_eq_lem_1834 := (supp_eq_lem_34 ι κ φ (m + 1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y : PolynomialRingsNs2322 ι κ φ s → ℤ => mvpoly_poly_mem_lem_196 (p := p) (m := m)
    (T := IsAbsLePred146 (ι := ι) (φ := φ) κ i) (fun l => by simp [IsAbsLePred146]) y (u i f)
  generalize primeDef_264 (κ := κ) (φ := φ) (s := s) p (m + 1)
    (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at matrix_linear_eq_lem_1834 iU ⊢
  have h0 : 0 < primeDef_182 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_eq_hyp_5042 := fun y => artin_galois_eq_lem_9742 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) y _ h0
  have h_eq_zero_hyp_74 := fun ω j => artin_galois_mem_lem_1338 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at h_eq_zero_hyp_74
  generalize (X (primeDef_154 _ h0) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ (m + 1) s)) = π at h_eq_hyp_5042 h_eq_zero_hyp_74
  have h_step_hyp_9896 : π ∈ IsSubmoduleAbsLePred p _ _ 1 k := by
    have := WittSubspaceNs372.matrix_linear_mem_lem_370 (h_eq_zero_hyp_74 1 1)
    rw [pow_one] at this
    exact witt_subspace_mem_lem_538 (by simpa using hk) this
  refine matrix_linear_mem_lem_2436.1 ?_
  rw [matrix_linear_eq_lem_2986, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_le_hyp_9772 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_prod_mem_hyp_44 : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_258 p (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    WittSubspaceNs372.witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_9896 j) (abs_mem_lem_232 (sub_mem matrix_linear_eq_lem_1834 h_step_hyp_9896) _)) hA) (by
      rw [Nat.cast_sub h_le_hyp_9772]
      linarith)
  by_cases hj' : (gg + polynomialRingsDef_56 k s) * N < j
  · refine Submodule.mem_sup_right (matrix_linear_mem_lem_2436.2 ⟨h_prod_mem_hyp_44, hmono p _ _ _ _ _ _
      (fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_702 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p)
        (matrixDef_224 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, witt_subspace_le_lem_392, mul_assoc]
    refine WittSubspaceNs372.witt_subspace_mem_lem_300 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _)
      (WittSubspaceNs372.matrix_linear_le_lem_1962 (WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 _ j)) ?_) _
    simpa [wittSubspaceDef_564] using hj'
  · have idx (y : PolynomialRingsNs2322 ι κ φ s → ℤ)
        (e : y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_36 (primeDef_182 ι κ φ (m + 1) s) (MatrixLinearNs370.AlgClosureLoc6 p)
          (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) (wittSubspaceDef_564 (IsAbsLePred146 κ i)) (2 * polynomialRingsDef_56 k s * N) := by
      have h1 : π ∈ IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 (IsAbsLePred146 κ i)) 1 := by
        simpa [wittSubspaceDef_564, IsAbsLePred146] using WittSubspaceNs372.matrix_linear_lt_lem_114 (h_eq_zero_hyp_74 (wittSubspaceDef_564 (IsAbsLePred146 κ i)) 1)
      refine artin_galois_mem_lem_102 (WittSubspaceNs372.core_arithmetic_ne_zero_lem_34 _) ?_ ?_ _ _
      · rw [map_sub, h_eq_hyp_5042, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub h_le_hyp_9772]
        linarith
    have measurableDef_6 (g) : π ^ j * (U - π) ^ (E - j) * A ∈ IsSubmoduleIffPred10 p (primeDef_182 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (IsAbsLePred146 κ i) (2 * polynomialRingsDef_56 k s))) :=
      matrix_linear_mem_lem_2436.2 ⟨h_prod_mem_hyp_44, hmono p _ _ _ _ _ _ (fun l _ => polynomial_rings_prop_of_mvpoly_poly_lem_702 (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [matrixDef_224]))⟩
    refine Submodule.mem_sup_left (matrix_linear_mem_lem_1856 (measurableDef_6 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact measurableDef_6 g

end ExplicitBounds.CoreArithmeticNs200
