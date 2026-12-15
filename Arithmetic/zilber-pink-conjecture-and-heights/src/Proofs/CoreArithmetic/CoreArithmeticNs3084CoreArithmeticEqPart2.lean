module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem core_arithmetic_eq_lem_11424 (e : TensorLiouvilleTellNs A) (a b : ℝ) : (e.tensorLiouvilleDef_6 a).tensorLiouvilleDef_6 b = e.tensorLiouvilleDef_6 (b * a) := by
  simp only [TensorLiouvilleTellNs.tensorLiouvilleDef_6, smul_smul, mul_assoc]

omit [Fintype A] in
theorem tensor_liouville_eq_lem_944 (e : TensorLiouvilleTellNs A) : e.up 0 = e := by
  simp only [TensorLiouvilleTellNs.up, add_zero]

omit [Fintype A] in
theorem core_arithmetic_eq_lem_20840 (e : TensorLiouvilleTellNs A) (c t : ℝ) : (e.up c).tensorLiouvilleDef_6 t = (e.tensorLiouvilleDef_6 t).up (t * c) := by
  simp only [TensorLiouvilleTellNs.tensorLiouvilleDef_6, TensorLiouvilleTellNs.up, mul_add]
  rfl

theorem core_arithmetic_eq_zero_lem_710 (t : ℝ) : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).tensorLiouvilleDef_6 t = TensorLiouvilleTellNs.polynomialRingsDef_20 A := by
  simp only [TensorLiouvilleTellNs.polynomialRingsDef_20, TensorLiouvilleTellNs.tensorLiouvilleDef_6, smul_zero, mul_zero]

theorem norm_eq_zero_lem_22 : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).sum_mem_of_ideal_lem_10 = 0 := by
  simp only [TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20, norm_zero, ciSup_const]

theorem sum_eq_lem_976 {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, TensorLiouvilleTellNs (B p)) (c : P → ℝ) :
    (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => (e p).up (c p)) = (TensorLiouvilleTellNs.coreArithmeticDef_34 e).up (∑ p, c p) := by
  simp only [TensorLiouvilleTellNs.coreArithmeticDef_34, TensorLiouvilleTellNs.up, sum_add_distrib]
  rfl

theorem core_arithmetic_exists_lem_1190 [Nonempty A] : ∃ ω, (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [TensorLiouvilleTellNs.polynomialRingsDef_20, ite_true] at this
    exact this⟩

theorem core_arithmetic_ne_zero_lem_112 (s : ℝ) {u : TensorLiouvilleTellNs A} (hu : ∃ ω, u.T ω ≠ 0) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.polynomialRingsDef_20] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem abs_le_lem_1436 (s t : ℝ) (τ u : TensorLiouvilleTellNs A) :
    mvpoly_poly_eq_lem_28 (t * s) (τ.tensorLiouvilleDef_6 t) (u.tensorLiouvilleDef_6 t) = (mvpoly_poly_eq_lem_28 s τ u).tensorLiouvilleDef_6 t := by
  unfold mvpoly_poly_eq_lem_28 core_arithmetic_eq_of_matrix_zmod_lem CoreArithmeticNs3752.up CoreArithmeticNs3752.tensorLiouvilleDef_6 CoreArithmeticNs3752.core_arithmetic_mem_lem_676 TensorLiouvilleTellNs.tensorLiouvilleDef_6
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem core_arithmetic_eq_lem_12396 (hF : F.WittSubspaceNs908) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 (t * s) (τ.tensorLiouvilleDef_6 t) (u.tensorLiouvilleDef_6 t)).IsMatrixDetNeZeroPred8 F = t * (mvpoly_poly_eq_lem_28 s τ u).IsMatrixDetNeZeroPred8 F := by
  rw [abs_le_lem_1436, CoreArithmeticNs3752.combinatorics_graph_lt_lem_448 F hF _ ht]

theorem core_arithmetic_le_lem_6442 (s c : ℝ) (τ u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 s (τ.up c) u).IsMatrixDetNeZeroPred8 F = (mvpoly_poly_eq_lem_28 s τ u).IsMatrixDetNeZeroPred8 F + c := by
  rw [← CoreArithmeticNs3752.exp_eq_lem_26]
  congr 1
  unfold mvpoly_poly_eq_lem_28 core_arithmetic_eq_of_matrix_zmod_lem CoreArithmeticNs3752.up TensorLiouvilleTellNs.up
  congr 1
  dsimp only
  ring

theorem core_arithmetic_eq_lem_6632 (hF : F.WittSubspaceNs908) {t : ℝ} (ht : 0 ≤ t) (τ : TensorLiouvilleTellNs A) :
    (τ.tensorLiouvilleDef_6 t).wittSubspaceDef_534 F = t * τ.wittSubspaceDef_534 F := by
  simpa only [TensorLiouvilleTellNs.wittSubspaceDef_534, mul_zero, core_arithmetic_eq_zero_lem_710] using core_arithmetic_eq_lem_12396 F hF 0 ht τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)

theorem exp_ne_zero_lem_14 (c : ℝ) (τ : TensorLiouvilleTellNs A) : (τ.up c).wittSubspaceDef_534 F = τ.wittSubspaceDef_534 F + c :=
  core_arithmetic_le_lem_6442 F 0 c τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)

theorem complex_analytic_eq_lem_660 {a : CoreArithmeticNs3752} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.IsMatrixDetNeZeroPred8 F / G) :=
  CoreArithmeticNs3752.exp_eq_zero_lem_12 F G h

theorem core_arithmetic_eq_zero_lem_150 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F = 0 := by
  have h := tensor_liouville_eq_lem_458 (A := A) F hs 1
  rwa [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_112 s (core_arithmetic_exists_lem_1190 (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem core_arithmetic_le_lem_3600 (s : ℝ) {τ u : TensorLiouvilleTellNs A} (h : (mvpoly_poly_eq_lem_28 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (mvpoly_poly_eq_lem_28 0 τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).T ≠ 0) :
    (mvpoly_poly_eq_lem_28 s τ u).IsMatrixDetNeZeroPred8 F ≤ (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).IsMatrixDetNeZeroPred8 F + τ.wittSubspaceDef_534 F := by
  refine (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_76 F (core_arithmetic_prop_lem_1980 s τ u) h).trans_eq ?_
  rw [CoreArithmeticNs3752.core_arithmetic_eq_lem_13226 F (b := (mvpoly_poly_eq_lem_28 0 τ _).shift !₂[0, s]) (core_arithmetic_ne_zero_lem_112 s hu) hτ,
    CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F _ hτ]
  rfl

private theorem core_arithmetic_le_lem_1688 (a : CoreArithmeticNs3752) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlaneR2) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.core_arithmetic_mem_lem_676 (s • y + t • y') (s • w + t • w') (s * c + t * c')).IsMatrixDetNeZeroPred8 F ≤
      s * (a.core_arithmetic_mem_lem_676 y w c).IsMatrixDetNeZeroPred8 F + t * (a.core_arithmetic_mem_lem_676 y' w' c').IsMatrixDetNeZeroPred8 F := by
  have := (convex_measure_eq_of_convex_lem_4 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (coreArithmeticDef_2422 F.toLogPlacedTensorCost (s • y + t • y')).IsAbsExistsPred88 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 a.T w + c) + t * ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y').IsAbsExistsPred88 a.T w' + c')
  linarith

private theorem tensor_liouville_eq_lem_584 (a : CoreArithmeticNs3752) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.core_arithmetic_mem_lem_676 y w c = a.core_arithmetic_mem_lem_676 y' w' c' := by
  subst hy hw hc
  rfl

theorem core_arithmetic_le_lem_5864 {τ u : TensorLiouvilleTellNs A} (h : (mvpoly_poly_eq_lem_28 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (mvpoly_poly_eq_lem_28 ((1 - θ) * s + θ * s') τ (u.tensorLiouvilleDef_6 ((1 - θ) * a + θ * a'))).IsMatrixDetNeZeroPred8 F ≤
      (1 - θ) * (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).IsMatrixDetNeZeroPred8 F + θ * (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).IsMatrixDetNeZeroPred8 F := by
  refine (congrArg (CoreArithmeticNs3752.IsMatrixDetNeZeroPred8 F) ?_).trans_le <| core_arithmetic_le_lem_1688 F (mvpoly_poly_eq_lem_28 0 τ u) h
    (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).y (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).y (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).wt
    (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).wt (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).polynomial_rings_lt_lem_158 (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).polynomial_rings_lt_lem_158
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine tensor_liouville_eq_lem_584 (mvpoly_poly_eq_lem_28 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.tensorLiouvilleDef_6]
    ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
