import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixLinearNs1520
import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs1568
open PureShimura Set CoreArithmeticNs1418

@[reducible] def matrix_eq_lem_2602 (n : ℕ) : MulAction (matrixLinearDef_768 n) (IsPolynomialRingsEqPred490 n ℝ) where
  smul := arithmeticAction
  one_smul := AbelianHeightsNs16.core_arithmetic_eq_lem_248
  mul_smul := AbelianHeightsNs16.core_arithmetic_eq_lem_24950
attribute [local instance] matrix_eq_lem_2602
variable {D : PolynomialRingsNs280} {Γ N : Subgroup (matrixLinearDef_768 D.n)} {i R : ℕ}
theorem artin_galois_eq_lem_3910 (h : WittSubspaceNs16 D.L D.y₀ Γ i) : SchemesCurvesGaloisNs D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.CanonicalHeights) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : CombinatoricsGraphNs734)
include lv polynomial_rings_iff_lem_218
theorem core_arithmetic_eq_lem_154 (h : WittSubspaceNs16 D.L D.y₀ Γ i) : Closed2 D.L D.y₀ Γ = MatrixLinearNs2372.F.Closed2 D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) :=
  funext fun W => propext (polynomial_rings_iff_lem_218 D Γ (fun γ g => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (h.1 γ g)) W)
theorem core_arithmetic_eq_lem_90 (h : WittSubspaceNs16 D.L D.y₀ Γ i) {V} (c : Closed2 D.L D.y₀ Γ V) : abelian_heights_le_lem_94 Γ V ⊆ V := by
  rw [core_arithmetic_eq_lem_154 lv polynomial_rings_iff_lem_218 h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include deriv_norm_integral_le_lem
theorem matrix_linear_le_lem_368 (h : WittSubspaceNs16 D.L D.y₀ Γ i) : CoreArithmeticNs3552 (Closed2 D.L D.y₀ Γ) (CutOutInWeight D.L D.y₀ Γ) := by
  have IsNormNormLePred : ∀ {δ V}, CutOutInWeight D.L D.y₀ Γ δ V → Closed2 D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨IsNormNormLePred, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (deriv_norm_integral_le_lem D Γ (artin_galois_eq_lem_3910 h)).1.wf (range fun δ : ℕ => {J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm D.L D.y₀ Γ k f},
    ∀ B, IsFrame D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← core_arithmetic_eq_lem_154 lv polynomial_rings_iff_lem_218 h]
      exact IsNormNormLePred (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem core_arithmetic_eq_lem_856 (norm_sum_eq_lem_28 : IsMatrixLinearLePred98) (h : WittSubspaceNs16 D.L D.y₀ N i) (h' : WittSubspaceNs16 D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (matrixLinearDef_768 D.n), T.card ≤ i ∧ MatrixLinearNs972 Γ T (i ^ 2) (Closed2 D.L D.y₀ N) (Closed2 D.L D.y₀ Γ) (WittSubspaceNs904 D.L D.y₀ N) (WittSubspaceNs904 D.L D.y₀ Γ)
      (CutOutInWeight D.L D.y₀ N) (CutOutInWeight D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun γ g => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := deriv_norm_integral_le_lem D N (artin_galois_eq_lem_3910 h)
  rw [← core_arithmetic_eq_lem_154 lv polynomial_rings_iff_lem_218 h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, matrix_linear_le_lem_368 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem h, matrix_linear_le_lem_368 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => norm_sum_eq_lem_28 D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, core_arithmetic_eq_lem_90 lv polynomial_rings_iff_lem_218 h', AbelianHeightsNs16.complex_analytic_prop_lem_118 l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => matrix_iff_lem (core_arithmetic_eq_lem_90 lv polynomial_rings_iff_lem_218 h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, core_arithmetic_eq_lem_20322, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := AbelianHeightsNs16.matrix_linear_exists_lem_714 lv (le g) u1
    exact ⟨U', v1, v2 ▸ core_arithmetic_eq_lem_20322.image _, (AbelianHeightsNs16.matrix_linear_eq_lem_14052 n (le g) _).trans (congrArg _ v2)⟩
end PureShimuraBounds.B.MatrixLinearNs1568
namespace PureShimuraBounds.B
open PureShimura CoreArithmeticNs1418 MatrixLinearNs1568

theorem matrix_linear_eq_lem_660 (lv : F.CanonicalHeights) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) : IsComplexAnalyticEqPred146 := fun deriv_norm_integral_le_lem norm_sum_eq_lem_28 D Λ Γ R C matrix_linear_mem_of_mvpoly_poly_lem_134 a b mvpolyPolyDef_182 h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', h_eq_hyp_3670, h_eq_hyp_7284⟩ := a.2
  obtain ⟨N, U, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := matrix_linear_prop_of_matrix_lem (H := D.core_arithmetic_eq_of_matrix_lem_476 1) (fun γ g => t2 γ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g)) fun γ g => h_eq_hyp_7284 γ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv g)
  have i : WittSubspaceNs16 D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, polynomial_rings_le_lem_1608.trans (Nat.factorial_le (Nat.mul_le_mul t1 h_eq_hyp_3670)), fun γ g => polynomial_rings_le_lem_1756 γ (AbelianHeightsNs16.matrix_linear_iff_lem_886 lv g)⟩
  obtain ⟨P, -, p⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 i b n1 convexMeasureDef_106
  obtain ⟨Q, witt_subspace_eq_lem_336, q⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 i a polynomial_rings_not_lem_24 convexMeasureDef_106
  let := matrix_eq_lem_2602 D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.ideal_prime_eq_zero_lem h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.coreArithmeticDef_56 (Nat.le_add_left _ _)).mul (Le.coreArithmeticDef_56 (Nat.le_add_left _ _))).core_arithmetic_eq_lem_178
  exact matrix_linear_prop_of_surj_lem_4 (matrix_linear_mem_of_mvpoly_poly_lem_134.mono (Nat.le_add_left _ _)) ((f.pow Le.abelian_heights_le_lem_14).mul ((Le.pow Le.abelian_heights_le_lem_14 (Le.core_arithmetic_le_lem_78 witt_subspace_eq_lem_336 f)).mul ((Le.core_arithmetic_le_lem_78 witt_subspace_eq_lem_336 f).mul (Le.coreArithmeticDef_56 ((mvpolyPolyDef_182
    (matrix_linear_prop_of_surj_lem_4 (matrix_linear_mem_of_mvpoly_poly_lem_134.mono (Nat.le_add_left _ _)) ((f.pow Le.abelian_heights_le_lem_14).mul (Le.coreArithmeticDef_56 (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end PureShimuraBounds.B
