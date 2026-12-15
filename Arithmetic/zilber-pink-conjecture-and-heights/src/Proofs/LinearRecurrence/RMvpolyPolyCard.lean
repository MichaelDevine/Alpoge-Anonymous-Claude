import Proofs.MatrixLinear.RMatrixLinearExists
import Proofs.MatrixLinear.ArtinGaloisNs1886SubmoduleIff208

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Complex Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT PureShimura.E.MatrixLinearNs1048
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

theorem MvpolyPolyCardStruct48 {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : PolynomialRingsNs280} {U V W 𝔱 : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {e : CoreArithmeticNs1920 D.n ℂ}
theorem linear_recurrence_iff_lem_86 {a : IsPolynomialRingsEqPred490 D.n ℚ} : matrixLinearDef_828 D.n a ∈ core_arithmetic_le_lem W ↔ a ∈ W := ⟨fun h => matrix_linear_iff_lem_854.1 (matrix_linear_iff_lem_1258.2 fun φ => by
  rw [matrix_linear_eq_lem_13572] at h; exact convex_measure_iff_lem_52.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), submodule_le_lem_132⟩
theorem matrixDef_316 (h : x ∈ D.X) {a : IsPolynomialRingsEqPred490 D.n ℚ} (u : CoreArithmeticNs3214 D x a) {z} (k : matrix_linear_le_of_matrix_lem_2 D.L (matrixLinearDef_828 D.n a) (matrix_linear_le_of_matrix_lem_2 D.L (matrixLinearDef_828 D.n a) z) = 0) :
    matrix_linear_le_of_matrix_lem_2 D.L (matrixLinearDef_828 D.n a) z = 0 := by
  rw [matrix_linear_eq_lem_13572] at k ⊢
  exact (mvpolyPolySumDef_28 (l := 0) (WittSubspaceNs26.matrix_mem_lem_114 h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → IsPolynomialRingsEqPred490 D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, CoreArithmeticNs3214 D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := MvpolyPolyCardStruct48 (toLin'.toLinearMap ∘ₗ matrixDef_478 D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (linear_recurrence_iff_lem_86 (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((matrix_linear_eq_lem_12662 _ b).trans (matrixDef_316 h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_lem_12662, ← matrix_linear_eq_lem_12662, u, map_zero]))) (zero_mem (core_arithmetic_le_lem ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (matrix_linear_eq_lem_128 (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, sum_eq_zero_lem_176, zero_mulVec, zero_add]; rfl)
theorem matrix_linear_le_lem_430 (h : U ≤ D.cen V) : V ≤ D.cen U := fun a u => matrix_linear_iff_lem_1120.2 fun b v => by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 (h v) a u, neg_zero]
theorem linear_recurrence_exists_lem_8 (l : W ≤ V) (c : W ≤ D.cen W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.cen 𝔱 ∧ V ⊓ D.cen 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.cen A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (matrix_linear_le_lem_430 (sup_le m.1.2 k))
    (matrix_linear_le_lem_430 (sup_le (matrix_linear_le_lem_430 k) ((Submodule.span_singleton_le_iff_mem z _).2 (ArtinGaloisNs1886.submodule_iff_lem_152.2 (matrix_linear_eq_zero_lem_986 z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem linear_recurrence_iff_lem_90 (l : U ≤ V) : core_arithmetic_le_lem U ≤ core_arithmetic_le_lem V := submodule_le_lem_38.2 fun _ u => submodule_le_lem_132 (l u)
theorem linear_recurrence_iff_lem_44 {z} : z ∈ core_arithmetic_le_lem (D.cen W) ↔ ∀ t ∈ W, matrix_linear_le_of_matrix_lem_2 D.L (matrixLinearDef_828 D.n t) z = 0 := convex_measure_iff_lem_52.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((matrix_linear_eq_lem_13454 t ▸ matrix_linear_eq_lem_12494 φ _ z :).trans (matrix_linear_iff_lem_1120.1 (k φ) t u)) i,
  fun k φ => matrix_linear_iff_lem_1120.2 fun t u => by rw [← matrix_linear_eq_lem_12494, ← matrix_linear_eq_lem_13454, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem matrix_linear_le_lem_368 (h : x ∈ D.X) (m : x ∈ matrixLinearDef_666 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.cen 𝔱) (h3 : W ⊓ D.cen 𝔱 ≤ 𝔱) :
    CoreArithmeticNs3552 D.L (core_arithmetic_le_lem W) (core_arithmetic_le_lem 𝔱) :=
  ⟨fun t u => ⟨matrix_linear_mem_lem_540 h1 t u, fun _ v => linear_recurrence_eq_zero_lem_28 (S := ⊥) (linear_recurrence_iff_lem_44.1 (linear_recurrence_iff_lem_90 h2 v)) t u⟩, fun _ u k => linear_recurrence_iff_lem_90 h3 (submodule_iff_lem_50.ge
    ⟨u, linear_recurrence_iff_lem_44.2 fun t v => matrixDef_316 h (matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (h2 v)) x m) (k _ (submodule_le_lem_132 v))⟩)⟩
theorem submodule_mem_lem_216 (h : x ∈ D.X) (m : x ∈ matrixLinearDef_666 𝔱) (h2 : 𝔱 ≤ D.cen 𝔱) (h3 : ⊤ ⊓ D.cen 𝔱 ≤ 𝔱) : CoreArithmeticNs3552 D.L ⊤ (core_arithmetic_le_lem 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.submodule_eq_lem_112 x : core_arithmetic_le_lem (⊤ : MatrixLinearNs1520 D.n) = ⊤) ▸ matrix_linear_le_lem_368 h m (fun _ _ _ _ => trivial) h2 h3
theorem submodule_mem_lem_342 {X : CoreArithmeticNs1920 D.n ℂ} (h : X ∈ coeff_eq_lem_6 D.L ℂ) : X ∈ Submodule.span ℂ (polynomial_rings_eq_of_matrix_lem_166 '' PureShimura.W.IsMvpolyPolyExistsPred54 D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    IsPolynomialRingsEqPred490 (D.n * D.n) K →ₗ[K] CoreArithmeticNs1920 D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (submodule_le_lem_38 (W := (coeff_eq_lem_6 D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (polynomial_rings_eq_of_matrix_lem_166 '' PureShimura.W.IsMvpolyPolyExistsPred54 D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, mvpoly_poly_eq_lem_914.1 u, rfl⟩) (convex_measure_iff_lem_52.2 fun φ => show (r ℂ v).map φ ∈ coeff_eq_lem_6 D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact mvpoly_poly_eq_lem_914.2 fun a => Matrix.ext fun i j => by
    simpa only [matrix_linear_eq_lem_13454, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (mvpoly_poly_eq_lem_914.1 h (matrixLinearDef_828 D.n a)) i j)
theorem expDef_4 (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))) (h : MatrixLinearNs1762 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e) : ∃ ε, MatrixLinearNs1762 D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (polynomial_rings_eq_of_matrix_lem_166 '' PureShimura.W.IsMvpolyPolyExistsPred54 D) ∧ ∀ ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D, ∃ z : ℂ, ε * polynomial_rings_eq_of_matrix_lem_166 ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.matrix_linear_exists_lem_22
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne core_arithmetic_le_lem_5742)
  have f := (t1 ε).1 u
  have c : ε ∈ coeff_eq_lem_6 D.L ℂ := mvpoly_poly_eq_lem_914.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.matrix_linear_mem_lem_14 s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.cen s c fun a v => (Submodule.span_le (p := (core_arithmetic_le_lem (coreArithmeticDef_62 D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => matrix_linear_exists_lem_486 (mvpoly_poly_eq_lem_914.2 w) a v) (submodule_mem_lem_342 c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), submodule_mem_lem_342 c,
    fun ω w => (f.cen s.top (ω := polynomial_rings_eq_of_matrix_lem_166 ω) (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem matrix_linear_eq_lem_5466 (h : x ∈ D.X) (m : x ∈ matrixLinearDef_666 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • mvpoly_poly_eq_lem_10 x) ∈ core_arithmetic_le_lem 𝔱 ∧ ∀ y, matrix_linear_le_of_matrix_lem_2 D.L (σ ∘ (-I • mvpoly_poly_eq_lem_10 x))
    (matrix_linear_le_of_matrix_lem_2 D.L (σ ∘ (-I • mvpoly_poly_eq_lem_10 x)) (matrix_linear_le_of_matrix_lem_2 D.L (σ ∘ (-I • mvpoly_poly_eq_lem_10 x)) y)) = matrix_linear_le_of_matrix_lem_2 D.L (σ ∘ (-I • mvpoly_poly_eq_lem_10 x)) y :=
  ⟨matrix_linear_mem_lem_1146 σ (Submodule.smul_mem _ _ (matrix_linear_iff_lem_426 m)), matrix_linear_eq_lem_8118 σ fun y => by
    simp only [matrix_linear_le_of_matrix_lem_2, ← matrix_eq_lem_910]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', matrix_linear_eq_zero_lem_1314, smul_pow, matrix_linear_eq_lem_2648 (WittSubspaceNs26.matrix_mem_lem_114 h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem linear_recurrence_eq_lem_606 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (S : WittSubspaceNs1120) : IsLinearRecurrenceEqPred194 S := fun X D U y ex => by
  have s := matrix_linear_mem_lem_1614 val_fld_3346 ex.1
  have key := fun e ε V x 𝔱 h_step_hyp_9442 (h : MatrixLinearNs1762 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e) (h₀ : MatrixLinearNs1762 D.L ⊤ ε) (complexAnalyticDef_42 : ε * e = e) (a : D.ConvexMeasureNs1540 V y)
    (o : ∀ a ∈ V, ∀ b ∈ coreArithmeticDef_62 D U, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D U) (w : x ∈ D.submoduleAbsDef V y) (m : x ∈ matrixLinearDef_666 h_step_hyp_9442) (l : h_step_hyp_9442 ≤ 𝔱) (l' : h_step_hyp_9442 ≤ V)
    (c1 : 𝔱 ≤ D.cen 𝔱) (c2 : ⊤ ⊓ D.cen 𝔱 ≤ 𝔱) (matrix_linear_eq_lem_12938 : coreArithmeticDef_62 D U ⊓ D.cen h_step_hyp_9442 ≤ h_step_hyp_9442) =>
    matrix_linear_prop_of_matrix_lem_296 X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ complexAnalyticDef_42 (submodule_mem_lem_216 w.1 (matrix_linear_iff_lem_238.2 l m) c1 c2) (matrix_linear_le_lem_368 w.1 m (fun t u => o t (l' u))
      (l.trans (matrix_linear_le_lem_430 (l.trans c1))) matrix_linear_eq_lem_12938) (linear_recurrence_iff_lem_90 l) (matrix_linear_eq_lem_5466 w.1 m) fun ι _ _ R r1 r2 matrix_linear_le_lem_238 => LinearMap.ext fun b =>
        have ho : WittSubspaceNs114 D.L R (core_arithmetic_le_lem V) := fun a u b _ => r2 a (matrix_linear_mem_lem_540 o a u) b
        (h.combinatorics_graph_eq_lem_462 s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact witt_subspace_eq_zero_lem_90 X core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 on ex (ex.2.1.trans (matrix_linear_le_lem_1848 a)) ho
            (CombinatoricsGraphNs618.move a w ho fun σ => (matrix_linear_le_lem_238 σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := matrix_linear_eq_lem_5026 ex.1.1
    have a := matrix_linear_le_lem_222 n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (abs_subset_lem D).2.2 _ y a⟩
    obtain ⟨h_step_hyp_9442, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := linear_recurrence_exists_lem_8 (matrix_linear_le_lem_1848 ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      matrix_linear_iff_lem_1120.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := linear_recurrence_exists_lem_8 le_top a3
    have m := matrix_linear_iff_lem_238.2 a1 (matrix_linear_eq_lem_13516 w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (coreArithmeticDef_62 D U ⊓ h_step_hyp_9442))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.matrix_linear_exists_lem_22
    refine ⟨_, c1.1, fun b u => matrix_linear_le_lem_2146 n (submodule_iff_lem_46.2 fun d v => linear_recurrence_iff_lem_86.1 ?_)⟩
    rw [matrix_linear_eq_lem_12662, ← t2 _ (submodule_le_lem_132 v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := expDef_4 s f
    obtain ⟨_, ⟨p, rfl⟩, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 h_step_hyp_9442 f e1 e2 a (fun _ => submodule_iff_lem_46.1) w m mvpoly_poly_eq_lem_1986 a2 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
      fun z v => polynomial_rings_le_lem_1128 ⟨submodule_iff_lem_46.2 (n.2.1 z v.1), v.2⟩).1 (matrixLinearDef_828 D.n b) fun t v v' => linear_recurrence_eq_zero_lem_28 (S := ⊥) (fun z k => (matrix_linear_eq_lem_12662 z b).symm.trans (by
        rw [c2 z k (matrix_linear_iff_lem_1120.1 (a3 c1.2) z k.2) b u, map_zero])) t (submodule_iff_lem_50.ge ⟨v' ▸ f.le t, v⟩))
    rw [← core_arithmetic_exists_lem_182, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 q, show ad D.L ℂ (e *ᵥ matrixLinearDef_828 D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 witt_subspace_eq_lem_336 _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := expDef_4 s (submodule_iff_lem_190.1 f)
    obtain ⟨-, linear_recurrence_eq_lem_486, σ, ν, linear_recurrence_eq_lem_500⟩ := key e ε V x 𝔱 𝔱 (submodule_iff_lem_190.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨linear_recurrence_eq_lem_486, ε, σ, _, ν, e1.id, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, rfl, linear_recurrence_eq_lem_500⟩

end PureShimura.PolynomialRingsNs606.R
