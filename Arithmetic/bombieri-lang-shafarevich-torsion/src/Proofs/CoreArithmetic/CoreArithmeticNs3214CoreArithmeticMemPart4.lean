import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696
import Proofs.CoreArithmetic.PolynomialRingsNs2256PairCombinatoricsGraph36
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs696
namespace PolynomialRingsNs2256
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : MatrixLinearNs696 S} {P₀ : MatrixLinearNs696 S₀}

theorem core_arithmetic_mem_lem_184 (P : MatrixLinearNs696 S) : P.N ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (.inl rfl)

theorem convexMeasureDef_2 (h : P.SchemesCurvesNs918) (u a z c : Completion S) (h1 : MatrixLinearNs2860 P.d u a) (h2 : MatrixLinearNs2860 P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => matrix_linear_eq_zero_lem_1342 P.σ P.d h.prop_fld_1966 p.1 p.2 q.1 q.2

theorem matrix_linear_le_lem_378 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.MatrixLinearStruct14 P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪sumDef_32 e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (sumDef_32 e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem norm_le_lem_532 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖sumDef_32 e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem cont_eq_lem_42 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : sumDef_32 e e' (y + y') = sumDef_32 e e' y + sumDef_32 e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem mvpoly_poly_eq_lem (matrix_linear_eq_lem_7212 : IsMatrixLinearMemPred6) (artin_galois_le_lem_818 : IsFinrankMemPred4) (h : P.IsMatrixLinearExistsPred410) {r : ℕ} {b : Fin r → Completion S} (f : P.IsFrame b) :
    matrixLinearDef_1188 b P.T = matrixLinearDef_1188 b P.N + I • (matrixLinearDef_1188 b P.L - matrixLinearDef_1188 b P.Λ) ∧ star (matrixLinearDef_1188 b P.T) = matrixLinearDef_1188 b P.T ∧ matrixLinearDef_1188 b P.σ = (matrixLinearDef_1188 b P.σ)ᴴ ∧ matrixLinearDef_1188 b P.σ * matrixLinearDef_1188 b P.σ = 1 ∧
    Commute (matrixLinearDef_1188 b P.N) (matrixLinearDef_1188 b P.L - matrixLinearDef_1188 b P.Λ) ∧ (∀ y c, ConvexMeasureNs1494 P.N y c → matrixLinearDef_1188 b P.N * matrixLinearDef_1188 b y - matrixLinearDef_1188 b y * matrixLinearDef_1188 b P.N = c • matrixLinearDef_1188 b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → matrixLinearDef_1188 b y' = matrixLinearDef_1188 b P.σ * (matrixLinearDef_1188 b y)ᴴ * matrixLinearDef_1188 b P.σ) ∧
    ∃ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, -⟩ := artin_galois_le_lem_818 S P h r b f
  obtain ⟨-, -, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := matrix_linear_eq_lem_7212 S P h.1
  have e : matrixLinearDef_1188 b P.T = matrixLinearDef_1188 b P.N + I • (matrixLinearDef_1188 b P.L - matrixLinearDef_1188 b P.Λ) := by rw [MatrixLinearNs696.T, map_add, map_smul, map_sub]
  have matrixLinearDef_1370 : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) linear_recurrence_eq_lem_500
  have s2 : matrixLinearDef_1188 b P.σ * matrixLinearDef_1188 b P.σ = 1 := by rw [← ((log_sum_prod_exists_lem _ linear_recurrence_eq_lem_320).1 P.σ).1, linear_recurrence_eq_lem_500, m1]
  have cm : ∀ y, Commute P.N y → Commute (matrixLinearDef_1188 b P.N) (matrixLinearDef_1188 b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((log_sum_prod_exists_lem _ (core_arithmetic_mem_lem_184 P)).1 y).1, ← ((log_sum_prod_exists_lem _ (core_arithmetic_mem_lem_184 P)).1 y).2, c.eq]
  refine ⟨e, ?_, abelian_heights_eq_lem_2914 _ _ linear_recurrence_eq_lem_486, s2, (cm _ h.1.val_fld_682).sub_right (cm _ h.1.val_fld_3842), fun y c w => ?_, fun y y' a => val_exists_lem_92 s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem linear_recurrence_eq_lem_320 (core_arithmetic_mem_lem_184 P)) linear_recurrence_eq_lem_320, fun u w => ?_⟩
  · rw [e]
    exact core_arithmetic_eq_lem_19180 (abelian_heights_eq_lem_2914 _ _ h.1.val_fld_1368) (abelian_heights_eq_lem_2914 _ _ h.1.val_fld_524)
  · rw [← ((log_sum_prod_exists_lem _ (core_arithmetic_mem_lem_184 P)).1 y).1, ← ((log_sum_prod_exists_lem _ (core_arithmetic_mem_lem_184 P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((log_sum_prod_exists_lem _ linear_recurrence_eq_lem_320).1 y').1, ← ((log_sum_prod_exists_lem _ linear_recurrence_eq_lem_320).1 (P.σ * y')).2]
    refine abelian_heights_eq_lem_2914 _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [matrixLinearDef_1370] at q
    exact q
  · have witt_subspace_eq_lem_336 : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := linear_recurrence_eq_lem_486 _ _
    have core_arithmetic_exists_lem_182 : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.val_fld_1368 _ _
    have matrix_linear_ne_zero_lem_334 : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := linear_recurrence_eq_lem_486 _ _
    rw [matrixLinearDef_1370] at witt_subspace_eq_lem_336
    exact witt_subspace_eq_lem_336.trans (core_arithmetic_exists_lem_182.trans matrix_linear_ne_zero_lem_334)
end PolynomialRingsNs2256
open PolynomialRingsNs2256

theorem core_arithmetic_eq_lem_8170 : TensorLiouvilleStruct28 → IsMatrixLinearMemPred6 → IsFinrankMemPred4 → IsMatrixLinearExistsPred6 → IsContEqPred → IsMatrixNormExistsPred14 := by
  intro pl matrix_linear_eq_lem_7212 artin_galois_le_lem_818 tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb linear_recurrence_eq_lem_96 θ hθ IsMvpolyPolyCardExistsPred10
  have A := fun t (h : t ∈ O) => mvpoly_poly_eq_lem matrix_linear_eq_lem_7212 artin_galois_le_lem_818 (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (artin_galois_le_lem_818 (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.val_fld_2256 (F.iso t h) (fb t h) linear_recurrence_eq_lem_96).2
  have IsNormNormLePred := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb linear_recurrence_eq_lem_96
  have hM : ∀ t ∈ O, matrixDef_164 b₀ (b t) (e t) * (matrixLinearDef_1188 (b t) (P t).L - matrixLinearDef_1188 (b t) (P t).Λ) * matrixDef_164 (b t) b₀ (e' t) = matrixLinearDef_1188 b₀ P₀.L - matrixLinearDef_1188 b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (matrixDef_164 b₀ (b t) (e t) * matrixLinearDef_1188 (b t) (P t).N * matrixDef_164 (b t) b₀ (e' t) - matrixDef_164 b₀ (b s) (e s) * matrixLinearDef_1188 (b s) (P s).N * matrixDef_164 (b s) b₀ (e' s) -
      (2 : ℂ) • (matrixDef_164 b₀ (b s) (e s) * (θ s (t - s) + matrixLinearDef_1188 (b s) (P s).σ * (θ s (t - s))ᴴ * matrixLinearDef_1188 (b s) (P s).σ) * matrixDef_164 (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := IsMvpolyPolyCardExistsPred10 s h
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine matrix_eq_zero_lem_220 (mvpoly_poly_eq_lem matrix_linear_eq_lem_7212 artin_galois_le_lem_818 F.val_fld_2256 linear_recurrence_eq_lem_96).2.2.2.1 fun i j => (matrix_linear_prop_of_matrix_lem s P₀.σ (fun t => sumDef_32 (e t) (e' t) (P t).N) (fun v => sumDef_32 (e s) (e' s) (x s v))
      (fun v => sumDef_32 (e s) (e' s) (x' s v)) (fun v => sumDef_32 (e s) (e' s) (x s v + x' s v)) (fun v => cont_eq_lem_42 _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((IsNormNormLePred j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => norm_le_lem_532 _ _ (hC v))
      fun v => matrix_linear_le_lem_378 (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (matrix_linear_eq_lem_2540 P₀.σ.completion (convexMeasureDef_2 F.val_fld_2256.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (core_arithmetic_mem_lem_184 _))).1
    have e2 := (matrix_linear_eq_lem_2540 P₀.σ.completion (convexMeasureDef_2 F.val_fld_2256.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ core_arithmetic_le_lem_1694)).2
    rw [tendsto_abs_eq_lem_10 (matrix_linear_le_lem_378 (F.iso s h) y2), tendsto_abs_eq_lem_10 (matrix_linear_le_lem_378 (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, matrix_det_eq_zero_lem_2, matrix_det_eq_zero_lem_2, matrix_det_eq_zero_lem_2, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, ConvexMeasureNs1494 (matrixLinearDef_1188 (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := core_arithmetic_exists_lem_318 (θ s) (M := matrixLinearDef_1188 (b s) (P s).L - matrixLinearDef_1188 (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (matrix_eq_lem_2652 (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact matrix_eq_lem_2652 (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (matrixDef_164 (b t) b₀ (e' t)) * sumDef_8 P₀.n (matrixLinearDef_1188 (b t) (P t).T) * matrixDef_164 (b t) b₀ (e' t) = matrixLinearDef_1188 b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (matrixLinearDef_1188 (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [mvpoly_poly_eq_lem_14 (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, prod_mem_of_submodule_lem_12 (hM t ht), prod_mem_of_submodule_lem_12 (hM s h), add_sub_add_right_eq_sub]

end ProjectiveVarieties.CoreArithmeticNs3214
