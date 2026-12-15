import Proofs.CoreArithmetic.ArtinGaloisNs1886SubmoduleAbs2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.ArtinGaloisNs1886
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : ConvexMeasureNs860 p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem core_arithmetic_exists_lem_746 (T : S.IsMatrixLinearEqPred1230 ζ A) {N : Subgroup S.G} (n : N ∈ S.𝒪) (s : Finset S.Λ) : (∀ w ∈ s, w ∈ A) →
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ w ∈ s, S.SchemesCurvesNs450 N' w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨N, n, le_rfl, nofun⟩
  | insert w s _ ih =>
    intro h
    obtain ⟨N₁, n₁, l, q⟩ := ih fun w u => h w (mem_insert_of_mem u)
    obtain ⟨N₂, n₂, q'⟩ := (T.matrix_linear_le_lem_2338.2 w (h w (mem_insert_self _ _))).2
    obtain ⟨N₃, n₃, l'⟩ := (T.matrix_linear_prop_lem_2132 N₁ n₁).2.2.1 N₂ n₂
    exact ⟨N₃, n₃, fun g u => l (l' u).1, forall_mem_insert _ _ _ |>.2 ⟨fun g u => q' g (l' u).2, fun w v g u => q w v g (l' u).1⟩⟩

theorem core_arithmetic_eq_lem_2090 : IsMatrixLinearEqPred598 := fun matrixLinearDef_900 p _ S ζ A _ T N n => by
  classical
  have deriv_norm_integral_le_lem_2 := den matrixLinearDef_900 T.odd
  obtain ⟨m, a, b, α, h1, h2, -⟩ := T.bas N n
  obtain ⟨N₀, n₀, z⟩ := T.polynomial_rings_prop_of_mvpoly_poly_lem_412 2⁻¹ (by norm_num)
  obtain ⟨N₁, n₁, l₁⟩ := (T.matrix_linear_prop_lem_2132 N n).2.2.1 N₀ n₀
  have ha := fun i => h1 (a i) (.inr ⟨i, .inl rfl⟩)
  have hb := fun i => h1 (b i) (.inr ⟨i, .inr rfl⟩)
  obtain ⟨N', n', l, q⟩ := core_arithmetic_exists_lem_746 T n₁ (univ.image a ∪ univ.image b) fun w u => by
    rcases mem_union.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := mem_image.1 u
    exacts [(ha i).1, (hb i).1]
  obtain ⟨_, t1, t2, matrix_linear_le_lem_2088⟩ := norm_sum_le_lem_138 T n
  refine ⟨N', n', fun g u => (l₁ (l u)).1, fun γ u z0 x f => ?_⟩
  have matrix_linear_mem_lem_1776 : ‖S.z γ‖ < 1 := (z γ (l₁ (l u)).2).trans_lt (by norm_num)
  have matrix_linear_prop_lem_860 : ∀ i, S.a γ (a i) = a i := fun i => q _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) γ u
  have artin_galois_exists_lem_488 : ∀ i, S.a γ (b i) = b i := fun i => q _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) γ u
  have e : x = ∑ i, a i * mvpoly_poly_eq_lem_4 N (b i * x) := by
    simp only [t1, mul_sum, map_mul, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, fun c : S.χ.ker ⧸ N.subgroupOf S.χ.ker => h2 _ c.out.2]
    have k : ∀ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, c.out.1 ∈ N ↔ ((1 : S.χ.ker) : _ ⧸ N.subgroupOf S.χ.ker) = c := fun c => by
      conv_rhs => rw [← c.out_eq', ← QuotientGroup.mk, QuotientGroup.eq, inv_one, one_mul]
      rfl
    simp only [k, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [core_arithmetic_eq_lem_8 f]
    exact (polynomial_rings_le_lem_12 x).symm
  have f' := fun i => matrix_linear_le_lem_2088 _ (cont_eq_lem_40 (hb i).2.1 f)
  refine ⟨?_, fun h => ?_, fun h g v w => polynomial_rings_exists_lem T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 (.inl n) (l₁ (l u)).1 f h v w⟩
  · choose c y c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 using fun i => primeCardDef T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 (f' i).1
    have k : ∀ c : Fin m → S.Λ, (∀ i, ‖c i‖ ≤ p ^ 3 * ‖mvpoly_poly_eq_lem_4 N (b i * x)‖) → ‖∑ i, a i * c i‖ ≤ p ^ 5 * ‖x‖ := fun c h =>
      IsInfPlaceFinPlaceEqPred (by positivity) fun i => (norm_mul_le _ _).trans ((mul_le_mul (ha i).2.2 ((h i).trans (mul_le_mul_of_nonneg_left
        ((t2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb i).2.2 (norm_nonneg _)))) (by positivity)))
        (norm_nonneg _) tensorLiouvilleDef_20.le).trans_eq (by ring))
    refine ⟨_, _, fun g v => (map_sum _ _ _).trans (sum_congr rfl fun i _ => cont_eq_lem_40 (ha i).2.1 (fun g v => c1 i g v.2) g v),
      (map_sum _ _ _).trans (sum_congr rfl fun i _ => by rw [map_mul, matrix_linear_prop_lem_860, c2]), e.trans ?_, k c combinatoricsGraphDef_634, k y combinatoricsGraphDef_290⟩
    rw [map_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [matrix_linear_eq_lem_12938 i, map_mul, matrix_linear_prop_lem_860]; ring
  · have g1 : S.SchemesCurvesNs450 (N ⊓ S.χ.ker) (S.a γ x - x) := fun g v => by
      rw [map_sub, f g v, ← polynomial_rings_eq_lem_24, show g * γ = γ * (γ⁻¹ * g * γ) by group, polynomial_rings_eq_lem_24,
        f _ ⟨(T.matrix_linear_prop_lem_2132 N n).1.conj_mem' _ v.1 _, (MonoidHom.normal_ker _).conj_mem' _ v.2 _⟩]
    have k : ∀ i, S.a γ (mvpoly_poly_eq_lem_4 N (b i * x)) - mvpoly_poly_eq_lem_4 N (b i * x) = mvpoly_poly_eq_lem_4 N (b i * (S.a γ x - x)) := fun i => by
      rw [(f' i).2 γ (l₁ (l u)).1, map_mul, artin_galois_exists_lem_488, t1, t1, t1, ← sum_sub_distrib]
      simp only [mul_sub, map_sub]
    rw [e, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul, matrix_linear_prop_lem_860, zmod_exists_lem_60 T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 (f' i).1 (by rw [k, (matrix_linear_le_lem_2088 _ (cont_eq_lem_40 (hb i).2.1 g1)).2 γ (l₁ (l u)).1, map_mul, artin_galois_exists_lem_488, h])]

end PureShimura.MatrixLinearNs1454.ArtinGaloisNs1886
