import Proofs.ArtinGalois.OptimalSubvarietiesMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem matrix_linear_le_lem_1776 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : ArtinGaloisNs1088 (g + r)}
    (h : ArtinGaloisNs1668 𝔨 p) (hp' : p' ∈ absDef_574 g r) (h1 : submoduleAbsDef 𝔨 p ⊆ D.coreArithmeticDef_62 p') (h2 : finrankDef_12 (tensorLiouvilleDef_70 𝔲 p') p' = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p) :
    submodule_abs_mem_lem_20 𝔨 p ≤ submodule_abs_mem_lem_20 (tensorLiouvilleDef_70 𝔲 p) p := by
  have : Countable (AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : artin_galois_eq_lem_4852 g r M => ((matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l γ.2) (tensor_liouville_prop_lem_220 G l (tensor_liouville_eq_lem_816 l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, polynomial_rings_le_lem_1128⟩, polynomial_rings_le_lem_1056, -, -, -, -⟩⟩ := l.val_fld_3120 g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, mvpoly_poly_eq_lem_1986⟩ := l.val_fld_6568 g r _ U Φ (Set.range fun γ : artin_galois_eq_lem_4852 g r M => submoduleAbsDef (tensorLiouvilleDef_70 𝔲 (arithmeticAction γ.1.1 p')) (arithmeticAction γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) polynomial_rings_le_lem_1056 (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).matrix_linear_prop_lem_2132 l, rfl⟩)
    (polynomial_rings_le_lem_1128.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (polynomial_rings_le_lem_1128.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [polynomial_rings_le_lem_1128] at mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_4406 := (t γ).1 (m _ hp')
  have polynomial_rings_eq_lem_3516 := polynomial_rings_eq_lem_4406.artin_galois_iff_lem_678.1 (mvpoly_poly_eq_lem_1986 (matrix_linear_mem_lem_1500 _ h.1))
  have polynomial_rings_exists_lem_690 := ((l.val_fld_546 g r _ _ (polynomial_rings_eq_lem_3516.matrix_linear_prop_lem_2132 l)).2.2.2.1 _ ((m _ h.1).matrix_linear_prop_lem_2132 l)).2.2.2.1.2 (((polynomial_rings_eq_lem_4406.submodule_mem_lem_382 l polynomial_rings_eq_lem_3516).trans
    ((t γ).2.2.trans h2)).trans_le (finrank_submodule_le_lem_6 (le_inf (sup_le (polynomial_rings_eq_lem_3516.matrix_linear_le_lem_1848 l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (mvpoly_poly_submodule_exists_lem_26 inf_le_left p) (tensor_liouville_le_lem_246 l h ((m _ h.1).matrix_linear_prop_lem_2132 l)
    (mvpoly_poly_eq_lem_1986.trans ((polynomial_rings_eq_lem_4406.closed_eq_lem_28 polynomial_rings_eq_lem_3516).ge.trans polynomial_rings_exists_lem_690)))).ge.trans (mvpoly_poly_submodule_exists_lem_26 inf_le_right p)

theorem matrix_linear_mem_lem_2138 {n : ℕ} {T : ℂ → ArtinGaloisNs1088 n} (h : ComplexAnalyticNs154 (artinGaloisDef_934 T)) {s : ArtinGaloisNs1088 n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : IsMultiplicativeSpectrumPoint n, arithmeticAction γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (AbelianHeightsNs14 n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : IsMultiplicativeSpectrumPoint n => arithmeticAction γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem matrix_linear_eq_of_sum_lem_66 {n : ℕ} (L : AbelianHeightsNs14 n ℤ) (Δ : ArtinGaloisNs1088 n) :
    ∑ j : EuclideanPlaneR2 n, (L (.inr j.2) (.inl j.1) : ℂ) * matrix_linear_eq_lem_166 Δ j = (toC (combinatoricsGraphDef_32 L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, combinatoricsGraphDef_32, matrix_linear_eq_lem_166]
theorem artin_galois_le_lem_1308 {n : ℕ} {L : AbelianHeightsNs14 n ℤ} {Y : AbelianHeightsNs14 n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (combinatoricsGraphDef_32 L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, combinatoricsGraphDef_32] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end OptimalSubvarieties
