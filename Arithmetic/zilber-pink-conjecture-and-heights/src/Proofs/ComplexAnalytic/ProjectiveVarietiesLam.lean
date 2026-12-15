import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsNs1866
import Proofs.ComplexAnalytic.ProjectiveVarietiesCoreArithmeticNs1934

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.ProjectiveVarieties
open Matrix Complex MvPolynomial Filter Topology
open MatrixLinearNs2372 OptimalSubvarieties MatrixLinearNs2372.MatrixLinearNs1854.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

def lam {a b c : ℕ} (A : Fin a → AbelianHeightsNs14 g ℤ) (B : Fin b → MatrixLinearNs2262 g r ℤ) (C : Fin c → MatrixLinearNs1734 r ℤ) (y : MatrixLinearNs2262 g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • matrixLinearDef_962 y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, matrixLinearDef_962, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, matrixLinearDef_962, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → AbelianHeightsNs14 g ℤ} {β : Fin k₁ → MatrixLinearNs2262 g r ℤ} {μ : Fin k₂ → MatrixLinearNs1734 r ℤ} {y : MatrixLinearNs2262 g r ℝ} {c : MatrixLinearNs1734 r ℝ}

theorem complex_analytic_prop_lem_92 {N q : ℕ} (core_arithmetic_le_lem_1694 : PolynomialRingsNs1866 ((q : ℝ) • y)) (c1 : PolynomialRingsNs1866 ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : PolynomialRingsNs1866 ((N : ℝ) • (lam a β μ y x).1) ∧
      PolynomialRingsNs1866 (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ PolynomialRingsNs1866 (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := PolynomialRingsNs1866.core_arithmetic_prop_lem_8 (fun i => n (.inl i)) a
  have matrix_linear_mem_lem_1776 := PolynomialRingsNs1866.core_arithmetic_prop_lem_8 (fun i => n (.inr (.inl i))) β
  have matrix_linear_ne_zero_lem_38 := PolynomialRingsNs1866.core_arithmetic_prop_lem_8 (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • matrixLinearDef_962 y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at matrix_linear_mem_lem_1776 e2
  rw [eq_sub_of_add_eq e2] at matrix_linear_ne_zero_lem_38
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (core_arithmetic_le_lem_1694.smul (2 * N)).add (matrix_linear_mem_lem_1776.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (matrix_linear_ne_zero_lem_38.smul (2 * q))).add (core_arithmetic_le_lem_1694.matrixLinearDef_962 matrix_linear_mem_lem_1776) using 1
    simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem abs_le_of_card_lem_8 (h1 : coefficientNorm) {N Y : ℕ} {X : ℝ} (MatrixLinearNs996 : (N : ℝ) ≠ 0) {u : AbelianHeightsNs14 g ℝ} (z : PolynomialRingsNs1866 ((N : ℝ) • u)) (x1 : ArtinGaloisNs2926 1 u)
    (core_arithmetic_le_lem_5742 : ∀ i j, |u i j| ≤ X) (witt_subspace_eq_lem_2272 : (Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : ArtinGaloisNs1088 g}
    (h : IsMatrixLinearEqZeroPred28 u τ) : ∃ t : AbelianHeightsNs14 g ℤ, PolynomialRingsNs660 t ∧ MatrixLinearNs1854.MatrixLinearNs946 ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change matrixMatrixDef_80 t = _ at ht
  refine ⟨t, matrix_iff_lem_6.1 ?_, ⟨trivial, fun B _ e => matrix_linear_eq_lem_11396 h1 x1 h (smul_right_injective _ MatrixLinearNs996 ?_)⟩, ?_⟩
  · rw [ht, PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.coreArithmeticDef_62, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← core_arithmetic_eq_lem_9436, ← matrix_eq_lem_766, e, matrix_eq_lem_766]
  · have b : ∀ i j, |matrixMatrixDef_80 t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_5742 i j) N.cast_nonneg
    have : |(matrixMatrixDef_80 t * matrixMatrixDef_80 t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => abs_le_of_matrix_lem_44 b b i i).trans_eq (nsmul_eq_mul _ _))).trans witt_subspace_eq_lem_2272
    rw [artin_galois_eq_lem_3380] at this
    exact_mod_cast this

theorem sum_eq_zero_of_mvpoly_poly_lem_14 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ) (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (S : ArtinGaloisNs1088 r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, IsConvexMeasureExistsPred2 τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ absDef_574 g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (OptimalSubvarieties.co M (IsConvexMeasureExistsPred2 τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (OptimalSubvarieties.co M (IsConvexMeasureExistsPred2 τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun z : ℂ => eval (OptimalSubvarieties.co M (IsConvexMeasureExistsPred2 τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [IsConvexMeasureExistsPred2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := matrix_linear_eq_lem_6810.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem complex_analytic_prop_of_submodule_lem_2 (f : MatrixLinearNs1854.Frame) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (core_arithmetic_le_lem_1308 : IsMatrixLinearIffPred138) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L : OptimalSubvarieties.Sub r}
    {N q Y R : ℕ} {X : ℝ} (MatrixLinearNs996 : (N : ℝ) ≠ 0) (core_arithmetic_le_lem_1694 : PolynomialRingsNs1866 ((q : ℝ) • y)) (c1 : PolynomialRingsNs1866 ((q : ℝ) • c))
    (d1 : ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → ∃ τ v s, s.IsSymm ∧ (MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ ∧ v ∈ submoduleMatrixSubmoduleDef ℝ B ∧ s ∈ submoduleMatrixSubmoduleDef ℂ L) ∧
      T = IsConvexMeasureExistsPred2 τ (v + y) (s + matrixMatrixDef_14 (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 y v)))
    (d2 : ∀ τ v s, s.IsSymm → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ ∧ v ∈ submoduleMatrixSubmoduleDef ℝ B ∧ s ∈ submoduleMatrixSubmoduleDef ℂ L →
      OptimalSubvarieties.ConvexMeasureNs1540 𝔩 (IsConvexMeasureExistsPred2 τ (v + y) (s + matrixMatrixDef_14 (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 y v))))
    (a2 : ∀ Y, Y ∈ matrixLinearDef_666 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ submoduleMatrixSubmoduleDef ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (log_sum_prod_exists_lem : ∀ Y, Y ∈ submoduleMatrixSubmoduleDef ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (matrixLinearDef_666 : ∀ x : Fin k₂ → ℝ, matrixMatrixDef_14 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (h_step_hyp_5202 : ∀ S ∈ submoduleMatrixSubmoduleDef ℂ L, S.IsSymm)
    (rel : ∀ x τ, MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ → IsMatrixLinearEqZeroPred28 (lam a β μ y x).1 τ → ∃ T, T = IsConvexMeasureExistsPred2 τ ((lam a β μ y x).2.1 + y)
      (matrixMatrixDef_14 (c + (lam a β μ y x).2.2)) ∧ OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T ∧ MatrixLinearNs100 ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ArtinGaloisNs2926 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (combinatoricsGraphDef_40 : ∀ e ≤ R, ∀ P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ CoreArithmeticNs1934 M P) → ∀ x ε, ArtinGaloisNs2926 ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ CoreArithmeticNs1934 M P)
    (witt_subspace_eq_lem_2272 : (Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → ArtinGaloisNs1088 (g + r),
      (∀ j, OptimalSubvarieties.ConvexMeasureNs1540 𝔩 (p j) ∧ PolynomialRingsNs644 (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (OptimalSubvarieties.co M (p j)) P = 0) → ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → eval (OptimalSubvarieties.co M T) P = 0 := by
  have matrix_linear_nonempty_lem_12 : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T ∧ PolynomialRingsNs644 (2 * N * q) Y T) ∧
      MatrixLinearNs100 (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, core_arithmetic_le_lem_5742, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 core_arithmetic_le_lem_5742 ⊢
    rw [Prod.fst_add, zero_add] at x1 core_arithmetic_le_lem_5742
    obtain ⟨z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := complex_analytic_prop_lem_92 (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) core_arithmetic_le_lem_1694 c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ MatrixLinearNs996]; push_cast; rfl)
    obtain ⟨τ, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_exists_lem_1502 f.val_fld_5668 f.val_fld_2330 f.val_fld_2546 f.val_fld_3896 f.val_fld_4714 f.val_fld_5750 ((f.val_fld_4274 g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨abelianHeightsDef_260.1, t1.2.1, sub_add_cancel (artinGaloisDef_132 τ) (artinGaloisDef_132 τ₁) ▸ add_mem abelianHeightsDef_260.2 t1.2.2⟩ complexAnalyticDef_38
    have matrix_linear_le_lem_238 := r2.2.1
    rw [Prod.fst_add, zero_add] at matrix_linear_le_lem_238
    exact ⟨T, ⟨r1, r2.1, abs_le_of_card_lem_8 f.val_fld_5668 MatrixLinearNs996 z0 x1 core_arithmetic_le_lem_5742 witt_subspace_eq_lem_2272 matrix_linear_le_lem_238, by rw [r2.2.2.1]; exact matrix_linear_mem_lem_1776, _, r2.2.2.2, matrix_linear_ne_zero_lem_38⟩, r2⟩
  choose p p1 p2 using matrix_linear_nonempty_lem_12
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨core_arithmetic_le_lem_5742, rfl⟩ := (e2 _).1 h2
  obtain ⟨core_arithmetic_le_lem_5916, rfl⟩ := (log_sum_prod_exists_lem _).1 h3
  have val_exists_lem_152 := matrix_linear_prop_of_card_abs_lem_2 f.val_fld_5668 h1.1 (fun i j => matrix_linear_eq_lem_8776 τ ▸ (combinatorics_graph_le_lem_1412 (abs_le_lem_1718 ((f.val_fld_5668 g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine sum_eq_zero_of_mvpoly_poly_lem_14 mvpoly_poly_eq_lem_1986 P _ _ _ _ (fun x => (d2 τ _ _ (h_step_hyp_5202 _ ((log_sum_prod_exists_lem _).2 ⟨_, rfl⟩)) ⟨h1, h2, (log_sum_prod_exists_lem _).2 ⟨_, rfl⟩⟩).1) fun core_arithmetic_le_lem_306 => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim core_arithmetic_le_lem_5742 core_arithmetic_le_lem_306) := ⟨_, rfl⟩
  have matrix_linear_eq_lem_9940 : (lam a β μ y x).1 = artinGaloisDef_132 τ := hx ▸ e1
  obtain ⟨T, matrix_linear_eq_lem_662, -, r2⟩ := rel x τ h1 (by rw [matrix_linear_eq_lem_9940]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, matrix_linear_eq_lem_12938⟩ : ∃ ε, ArtinGaloisNs2926 ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, matrix_linear_eq_lem_9940]; exact val_exists_lem_152⟩
  have matrix_linear_eq_lem_8308 : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have val_fld_864 := combinatoricsGraphDef_40 _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [matrix_linear_eq_lem_8308] at val_fld_864
  obtain ⟨T', matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := val_fld_864 matrix_linear_eq_lem_12938
  have core_arithmetic_eq_lem_18972 := (MatrixLinearNs100.eq f.val_fld_5668 core_arithmetic_le_lem_1308 matrix_linear_eq_lem_12938 r2 matrix_linear_le_lem_238).trans matrix_linear_eq_lem_662
  subst core_arithmetic_eq_lem_18972 hx
  refine Eq.trans (congrArg (fun S => eval (OptimalSubvarieties.co M (IsConvexMeasureExistsPred2 τ _ S)) P) ?_) matrix_linear_le_lem_1950
  rw [← matrixLinearDef_666, matrixMatrixDef_14, matrixMatrixDef_14, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem sum_eq_lem_1224 {a b c : ℕ} (A : Fin a → AbelianHeightsNs14 g ℤ) (B : Fin b → MatrixLinearNs2262 g r ℤ) (C : Fin c → MatrixLinearNs1734 r ℤ) (y : MatrixLinearNs2262 g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem complex_analytic_eq_lem_970 {t : AbelianHeightsNs14 g ℝ} {ε δ : ℝ} (h : ArtinGaloisNs2926 ε t) (h0 : 0 < δ) (e : δ ≤ ε) : ArtinGaloisNs2926 δ t := by
  simpa using ArtinGaloisNs2926.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [PolynomialRingsNs660]) (by simp) (by simpa using e)

variable (f : MatrixLinearNs1854.Frame) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (h_step_hyp_13284 : CoreArithmeticNs1418.AbelianHeightsStruct110) (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (cn : IsMvpolyPolyTotDegEqZeroPred)
include f mvpoly_poly_eq_lem_1986 h_step_hyp_13284 G l cn

theorem complex_analytic_prop_of_mvpoly_poly_lem_22 {R : ℕ} (lv : ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R) (A : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) {𝒯}
    (b : DetStruct g r M 𝒯) {P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ArtinGaloisNs2926 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : CoreArithmeticNs1418.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ CoreArithmeticNs1934 M P) {y ε} (hy : ArtinGaloisNs2926 ε (w + Λ y).1) :
    w + Λ y ∈ CoreArithmeticNs1934 M P := by
  classical
  have k := convexMeasureDef_696 (Z := {x | w + Λ x ∈ CoreArithmeticNs1934 M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 core_arithmetic_le_lem_5742 H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact sumDef_198 f mvpoly_poly_eq_lem_1986 h_step_hyp_13284 G l cn lv scheme_eq_lem_284 A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using complex_analytic_mem_of_mvpoly_poly_lem_4 f l.val_fld_1226 mvpoly_poly_eq_lem_1986 h_step_hyp_13284 (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (complex_analytic_eq_lem_970 (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (complex_analytic_eq_lem_970 hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem measurableDef_6 {R : ℕ} (lv : ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R) (A : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) {𝒯} (coreArithmeticDef_2492 : DetStruct g r M 𝒯)
    {𝔩 h_step_hyp_27536 : Lie (g + r)} {q : ℕ} {v₀ : MatrixLinearNs2262 g r ℤ} {s₀ : MatrixLinearNs1734 r ℤ} (q0 : 0 < q) (witt_subspace_eq_lem_336 : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (val_lt_lem_128 : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_hyp_27536 𝔩) (w : IsConvexMeasureLtPred g r ∈ h_step_hyp_27536)
    (n0 : MatrixLinearNs1724 (tensorLiouvilleDef_20 h_step_hyp_27536).toSubmodule R) (n1 : MatrixLinearNs1724 (submoduleAbsDef_2 h_step_hyp_27536) R) (polynomial_rings_not_lem_24 : MatrixLinearNs1724 (core_arithmetic_eq_lem_192 h_step_hyp_27536) R) {T₁} (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T₁)
    (hx : ∀ i j, |artinGaloisDef_132 (tau_2 T₁) i j| ≤ R) : ∃ n q', n ≤ CoreArithmeticNs1418.E 17 R ∧ 0 < q' ∧ q' ≤ CoreArithmeticNs1418.E 17 R ∧ ∃ p : Fin n → ArtinGaloisNs1088 (g + r),
      (∀ j, OptimalSubvarieties.ConvexMeasureNs1540 𝔩 (p j) ∧ PolynomialRingsNs644 q' (CoreArithmeticNs1418.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (OptimalSubvarieties.co M (p j)) P = 0) → ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → eval (OptimalSubvarieties.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 A
  have hr := (Nat.le_add_left r g).trans scheme_eq_lem_284.2
  have core_arithmetic_le_lem_1308 := l.val_fld_1226
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨IsMatrixSumEqPred2, d1, d2⟩ := polynomial_rings_exists_lem_222 f l sc val_lt_lem_128 w h
  have core_arithmetic_exists_lem_182 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have submoduleDef_176 : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → PolynomialRingsNs1866 ((q : ℝ) • submoduleMatrixMatrixDef_2 ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |submoduleMatrixMatrixDef_2 ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v core_arithmetic_eq_lem_15176 => ⟨⟨v, by ext; simp [submoduleMatrixMatrixDef_2, q0.ne']⟩, fun i j => by
    simpa [submoduleMatrixMatrixDef_2] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ core_arithmetic_exists_lem_182)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast core_arithmetic_eq_lem_15176 i j)⟩
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := submoduleDef_176 v₀ hv₀
  obtain ⟨c1, c2⟩ := submoduleDef_176 s₀ hs₀
  replace sc : (submoduleMatrixMatrixDef_2 _).IsSymm := sc.map _
  generalize submoduleMatrixMatrixDef_2 ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, submoduleMatrixMatrixDef_2 ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, linear_recurrence_eq_lem_476, a, a1, a2⟩ := complex_analytic_eq_lem_98 n0
  obtain ⟨k₁, linear_recurrence_eq_lem_486, β, e1, e2⟩ := complex_analytic_eq_lem_98 n1
  obtain ⟨k₂, linear_recurrence_eq_lem_500, μ, m1, log_sum_prod_exists_lem⟩ := complex_analytic_eq_lem_98 polynomial_rings_not_lem_24
  replace a2 : ∀ Y, Y ∈ matrixLinearDef_666 (tensorLiouvilleDef_20 h_step_hyp_27536) ↔ _ := a2 ℝ
  have matrixLinearDef_666 : ∀ x : Fin k₂ → ℝ, matrixMatrixDef_14 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [matrixMatrixDef_14, Matrix.sum_apply]
  have h_step_hyp_5202 : ∀ S ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 h_step_hyp_27536), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (IsMatrixSumEqPred2 S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, MatrixLinearNs2372.ConvexMeasureNs1540 (tensorLiouvilleDef_20 h_step_hyp_27536) τ → IsMatrixLinearEqZeroPred28 (lam a β μ y x).1 τ → ∃ T, T = IsConvexMeasureExistsPred2 τ ((lam a β μ y x).2.1 + y)
      (matrixMatrixDef_14 (c + (lam a β μ y x).2.2)) ∧ OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T ∧ MatrixLinearNs100 ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (log_sum_prod_exists_lem ℂ _).2 ⟨_, (matrixLinearDef_666 fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (h_step_hyp_5202 _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [matrixMatrixDef_14, matrixMatrixDef_14, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (core_arithmetic_le_lem_1308 g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (matrixMatrixDef_14 (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (h_step_hyp_5202 _ m)) (IsSymm.smul
        ((l.val_fld_388 g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [polynomial_rings_eq_lem_4406, Prod.fst_add, zero_add], polynomial_rings_eq_lem_3516.trans (add_comm _ _), polynomial_rings_exists_lem_690⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, MatrixLinearNs2372.ConvexMeasureNs1540 (tensorLiouvilleDef_20 h_step_hyp_27536) τ ∧ ∀ i j, |artinGaloisDef_132 τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : MatrixLinearNs2262 g r ℝ) s, tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ := fun v s => by ext; simp [tau_2, IsConvexMeasureExistsPred2]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have MatrixLinearNs1918 := le_refl R
  replace linear_recurrence_eq_lem_476 := linear_recurrence_eq_lem_476.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  replace linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_486.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  have io := CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ
  have ArtinGaloisNs1956 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (artinGaloisDef_1040 g) * R + 1 ∧
      K = (1 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have complexAnalyticDef_86 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ArtinGaloisNs2926 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ CoreArithmeticNs1418.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ CoreArithmeticNs1418.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ CoreArithmeticNs1418.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := card_abs_sum_le_lem_2 (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have core_arithmetic_eq_lem_20322 := card_abs_sum_le_lem_2 (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have wittMvpolyPolyDef_84 := card_abs_sum_le_lem_2 (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • artinGaloisDef_132 τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((sum_eq_lem_1224 a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have CoreArithmeticNs2718 : 0 < K := by rw [K2]; positivity
    have IsTensorLiouvilleLePred := matrix_linear_prop_of_card_abs_lem_2 f.val_fld_5668 t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 K2
    refine ⟨e ▸ ArtinGaloisNs2926.add (by simpa [K2, K0.ne'] using IsTensorLiouvilleLePred.conv IsTensorLiouvilleLePred CoreArithmeticNs2718.le le_rfl (by simpa using CoreArithmeticNs2718)) one_pos
      (matrix_linear_eq_lem_11096 t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 1) hR (by rw [K2, K1]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (core_arithmetic_eq_lem_20322 i j))).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 1) hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (wittMvpolyPolyDef_84 i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 (A := transpose _) (fun i k => core_arithmetic_eq_lem_20322 k i) complexAnalyticDef_86) y2 i j)
          (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 (A := yᵀ) (fun i k => y2 k i) complexAnalyticDef_86) core_arithmetic_eq_lem_20322 i j))) (abs_nonneg _))))))).trans
        (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 1) hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  clear_value x₀
  clear K2 K1 K0 hξ hx submoduleDef_176
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred⟩ : ∃ Q, CoreArithmeticNs1418.E 14 (CoreArithmeticNs1418.E 2 R) ≤ Q ∧ Q ≤ CoreArithmeticNs1418.E 16 R := ⟨_, le_rfl, (CoreArithmeticNs1418.abs_le_lem_1444 14 2 R).le⟩
  have CoreArithmeticNs3418 : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono CoreArithmeticNs1878)).ne'
  have ArtinGaloisNs2232 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 2 R
  have combinatoricsGraphDef_40 := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => complex_analytic_prop_of_mvpoly_poly_lem_22 f mvpoly_poly_eq_lem_1986 h_step_hyp_13284 G l cn lv
    ⟨scheme_eq_lem_284.1.trans ArtinGaloisNs2232, scheme_eq_lem_284.2.trans ArtinGaloisNs2232⟩ (A.mono ArtinGaloisNs2232) coreArithmeticDef_2492 hP (he.trans ArtinGaloisNs2232) w₀ _ box CoreArithmeticNs1878 h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ CoreArithmeticNs1418.E 17 R := CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := CoreArithmeticNs1418.up (k := 16) linear_recurrence_eq_lem_476; have := CoreArithmeticNs1418.up (k := 16) linear_recurrence_eq_lem_486; have := CoreArithmeticNs1418.up (k := 16) linear_recurrence_eq_lem_500; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  have s2 : 2 * (Q * Q) * q ≤ CoreArithmeticNs1418.E 17 R := CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 16) hR (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 16 witt_subspace_eq_lem_336; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  have witt_subspace_eq_lem_2272 : (Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * ((Q * Q : ℕ) * CoreArithmeticNs1418.E 2 R * ((Q * Q : ℕ) * CoreArithmeticNs1418.E 2 R))) : ℝ) ≤
    CoreArithmeticNs1418.E 17 R := CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 16) hR (by have := CoreArithmeticNs1418.up (k := 16) io; have := CoreArithmeticNs1418.up (k := 16) (le_refl (CoreArithmeticNs1418.E 2 R)); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos CoreArithmeticNs3418) q0, s2, complex_analytic_prop_of_submodule_lem_2 f mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_1308 (Nat.cast_ne_zero.2 CoreArithmeticNs3418.ne') core_arithmetic_le_lem_1694 c1 d1 d2 a2 (e2 ℝ)
    (log_sum_prod_exists_lem ℂ) matrixLinearDef_666 h_step_hyp_5202 rel t1 hw box combinatoricsGraphDef_40 witt_subspace_eq_lem_2272⟩

end ArtinGaloisNs298.ProjectiveVarieties
