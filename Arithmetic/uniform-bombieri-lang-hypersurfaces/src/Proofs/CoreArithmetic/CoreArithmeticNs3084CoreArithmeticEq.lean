module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiExpLe656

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
  simp only [TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.tensorLiouvilleDef_6, mul_add]
  rfl

theorem core_arithmetic_eq_zero_lem_710 (t : ℝ) : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).tensorLiouvilleDef_6 t = TensorLiouvilleTellNs.polynomialRingsDef_20 A := by
  simp only [TensorLiouvilleTellNs.polynomialRingsDef_20, TensorLiouvilleTellNs.tensorLiouvilleDef_6, smul_zero, mul_zero]

theorem norm_eq_zero_lem_22 : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).sum_mem_of_ideal_lem_10 = 0 := by
  simp [TensorLiouvilleTellNs.polynomialRingsDef_20, TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10]

theorem sum_eq_lem_976 {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, TensorLiouvilleTellNs (B p)) (c : P → ℝ) :
    (TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => (e p).up (c p)) = (TensorLiouvilleTellNs.coreArithmeticDef_34 e).up (∑ p, c p) := by
  simp only [TensorLiouvilleTellNs.coreArithmeticDef_34, TensorLiouvilleTellNs.up, sum_add_distrib]
  rfl

theorem core_arithmetic_exists_lem_1190 [Nonempty A] : ∃ ω, (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [TensorLiouvilleTellNs.polynomialRingsDef_20] at h1

theorem core_arithmetic_ne_zero_lem_112 (s : ℝ) {u : TensorLiouvilleTellNs A} (hu : ∃ ω, u.T ω ≠ 0) : (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.polynomialRingsDef_20, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem abs_le_lem_1436 (s t : ℝ) (τ u : TensorLiouvilleTellNs A) : mvpoly_poly_eq_lem_28 (t * s) (τ.tensorLiouvilleDef_6 t) (u.tensorLiouvilleDef_6 t) = (mvpoly_poly_eq_lem_28 s τ u).tensorLiouvilleDef_6 t := by
  simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, CoreArithmeticNs3752.tensorLiouvilleDef_6, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, TensorLiouvilleTellNs.tensorLiouvilleDef_6]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem core_arithmetic_eq_lem_12396 (hF : F.WittSubspaceNs908) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 (t * s) (τ.tensorLiouvilleDef_6 t) (u.tensorLiouvilleDef_6 t)).IsMatrixDetNeZeroPred8 F = t * (mvpoly_poly_eq_lem_28 s τ u).IsMatrixDetNeZeroPred8 F := by
  rw [abs_le_lem_1436, CoreArithmeticNs3752.combinatorics_graph_lt_lem_448 F hF _ ht]

theorem core_arithmetic_le_lem_6442 (s c : ℝ) (τ u : TensorLiouvilleTellNs A) : (mvpoly_poly_eq_lem_28 s (τ.up c) u).IsMatrixDetNeZeroPred8 F = (mvpoly_poly_eq_lem_28 s τ u).IsMatrixDetNeZeroPred8 F + c := by
  rw [← CoreArithmeticNs3752.exp_eq_lem_26]
  congr 1
  simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.up]
  congr 1
  ring

theorem core_arithmetic_eq_lem_6632 (hF : F.WittSubspaceNs908) {t : ℝ} (ht : 0 ≤ t) (τ : TensorLiouvilleTellNs A) : (τ.tensorLiouvilleDef_6 t).wittSubspaceDef_534 F = t * τ.wittSubspaceDef_534 F := by
  have h := core_arithmetic_eq_lem_12396 F hF 0 ht τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)
  rwa [mul_zero, core_arithmetic_eq_zero_lem_710] at h

theorem exp_ne_zero_lem_14 (c : ℝ) (τ : TensorLiouvilleTellNs A) : (τ.up c).wittSubspaceDef_534 F = τ.wittSubspaceDef_534 F + c := core_arithmetic_le_lem_6442 F 0 c τ _

theorem complex_analytic_eq_lem_660 {a : CoreArithmeticNs3752} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.IsMatrixDetNeZeroPred8 F / G) := by simp [CoreArithmeticNs3752.ex, h]

theorem core_arithmetic_eq_zero_lem_150 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F = 0 := by
  have h := tensor_liouville_eq_lem_458 (A := A) F hs 1
  rwa [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_112 s core_arithmetic_exists_lem_1190), div_one, Real.exp_eq_one_iff] at h

theorem core_arithmetic_le_lem_3600 (s : ℝ) {τ u : TensorLiouvilleTellNs A} (h : (mvpoly_poly_eq_lem_28 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (mvpoly_poly_eq_lem_28 0 τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).T ≠ 0) :
    (mvpoly_poly_eq_lem_28 s τ u).IsMatrixDetNeZeroPred8 F ≤ (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).IsMatrixDetNeZeroPred8 F + τ.wittSubspaceDef_534 F := by
  have cut := CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_76 F (core_arithmetic_prop_lem_1980 s τ u) h
  rwa [CoreArithmeticNs3752.core_arithmetic_eq_lem_13226 F (core_arithmetic_ne_zero_lem_112 s hu) (by exact hτ), CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F _ hτ] at cut

theorem core_arithmetic_le_lem_5730 (a : CoreArithmeticNs3752) (h : a.T ≠ 0) (y y' : a.V → EuclideanPlaneR2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.core_arithmetic_mem_lem_676 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).IsMatrixDetNeZeroPred8 F ≤
      (1 - θ) * (a.core_arithmetic_mem_lem_676 y w c).IsMatrixDetNeZeroPred8 F + θ * (a.core_arithmetic_mem_lem_676 y' w' c').IsMatrixDetNeZeroPred8 F := by
  have key := CoreArithmeticNs3752.combinatorics_graph_le_lem_906 F a y y' w w' c c' hθ one_pos
  rw [complex_analytic_eq_lem_660 F (by exact h), complex_analytic_eq_lem_660 F (by exact h), complex_analytic_eq_lem_660 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem core_arithmetic_le_lem_5864 {τ u : TensorLiouvilleTellNs A} (h : (mvpoly_poly_eq_lem_28 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (mvpoly_poly_eq_lem_28 ((1 - θ) * s + θ * s') τ (u.tensorLiouvilleDef_6 ((1 - θ) * a + θ * a'))).IsMatrixDetNeZeroPred8 F ≤
      (1 - θ) * (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).IsMatrixDetNeZeroPred8 F + θ * (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).IsMatrixDetNeZeroPred8 F := by
  refine le_of_eq_of_le ?_ (core_arithmetic_le_lem_5730 F (mvpoly_poly_eq_lem_28 0 τ u) h (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).y (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).y
    (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).wt (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).wt (mvpoly_poly_eq_lem_28 s τ (u.tensorLiouvilleDef_6 a)).polynomial_rings_lt_lem_158 (mvpoly_poly_eq_lem_28 s' τ (u.tensorLiouvilleDef_6 a')).polynomial_rings_lt_lem_158 hθ)
  congr 1
  simp only [mvpoly_poly_eq_lem_28, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, CoreArithmeticNs3752.core_arithmetic_mem_lem_676, TensorLiouvilleTellNs.tensorLiouvilleDef_6]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
