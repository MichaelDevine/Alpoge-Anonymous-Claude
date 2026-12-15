import Proofs.ArtinGalois.MatrixLinearNs44ArtinGaloisMem
import Proofs.CoreArithmetic.PureShimuraMvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open CoreArithmeticNs192.PolynomialRingsNs1144 (core_arithmetic_subset_lem_24)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} (v : ConvexMeasureNs1330) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ)
include v ar

theorem core_arithmetic_eq_lem_4336 (norm_sum_eq_lem_28 : MatrixLinearNs2598) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (ms : IsCoreArithmeticLePred84) {S : WittSubspaceNs1120} (artinGaloisDef_132 : IsArtinGaloisEqPred1432 S) : IsMvpolyPolyExistsPred130 D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := polynomial_rings_prop_lem_952 v ar
  obtain ⟨u, p, q⟩ := artin_galois_iff_lem_538 v supp_coeff_eq_lem_16 a.g1 c
  obtain ⟨t, r⟩ := artin_galois_exists_lem_180 v supp_coeff_eq_lem_16 a.g1 c i
  obtain ⟨E, e, h⟩ := matrix_eq_lem_36 D D
  obtain ⟨Δ, g, b⟩ := matrix_linear_exists_lem_410 h v ar ar
  obtain ⟨m, ga⟩ := galois_mem_lem_4 v norm_sum_eq_lem_28 b (combinatorics_graph_prop_lem_1328 v h g p) ms artinGaloisDef_132 (s ∪ t)
  replace b := polynomial_rings_prop_lem_952 v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.PolynomialRingsLemmasNs s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → CoreArithmeticNs3204 (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (matrix_linear_exists_lem_382 (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : WittSubspaceNs904 E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (matrix_linear_eq_lem_10638 h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((abs_eq_lem_724 E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => abelian_heights_le_lem_94 Δ (IsAbsExistsPred6 E.L E.y₀ U)).inter_of_left
    {T | WittSubspaceNs904 E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (core_arithmetic_iff_lem_788 h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (polynomial_rings_eq_lem_5854 u u)).symm ▸ matrix_eq_lem_942 (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.matrix_linear_eq_lem_13516 (polynomial_rings_mem_lem_578 v.lv (b.g1 o) z)
  have l := b.submodule_lt_lem v z
  have l' := b.submodule_lt_lem v z'.1
  have f := (l'.2 ⟨l.1.1, b.core_arithmetic_eq_lem_90 ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (matrix_linear_eq_lem_4446 γ _)).mp (b.core_arithmetic_eq_lem_90 ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := sum_eq_lem_20 h v g a b l.1.1 core_arithmetic_le_lem_1694.1.1 core_arithmetic_le_lem_1694.1.2 y2
  have linear_recurrence_eq_lem_486 : E.sd (tendstoDef_18 e x y) = _ := (b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 z))).2.symm.trans
    ((congrArg _ g2).trans ((b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 g1)).2.trans (matrix_linear_eq_lem_12734 h g1)))
  have linear_recurrence_eq_lem_500 := matrix_linear_le_lem_394 h i w.1 j
  have linear_recurrence_eq_lem_320 : D.sd x ≤ _ := finrank_submodule_le_lem_26 (matrix_linear_le_lem_1848 (matrix_linear_eq_lem_7956 h g1))
  have linear_recurrence_eq_lem_844 := (matrix_linear_le_lem_2452 v.n1 a.n coreArithmeticDef_2204).trans (a.mvpoly_poly_le_of_submodule_lem _ _ (matrix_linear_eq_lem_9980 h g1).1).2.le
  obtain ⟨β, mvpoly_poly_eq_lem_1986, _, rfl, polynomial_rings_eq_lem_4406⟩ := (tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 a.n (a.IsConvexMeasureExistsPred2 w.1).1 core_arithmetic_le_lem_1694.1.1 (a.matrix_linear_eq_zero_lem_1048 core_arithmetic_le_lem_1694.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) core_arithmetic_le_lem_1694.1.1.2.1)
  exact ⟨β, mvpoly_poly_eq_lem_1986, Y, mem_biUnion ⟨⟨_, k, (congrArg (abelian_heights_le_lem_94 Δ) (matrix_linear_exists_lem_634 z').2).trans f⟩, l.1.1⟩ core_arithmetic_le_lem_1694, polynomial_rings_eq_lem_4406⟩
theorem core_arithmetic_eq_lem_22174 (h : Uniform2 D.L D.y₀ Γ) : IsNcardAbsExistsPred10 D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := polynomial_rings_prop_lem_952 v ar
  replace c := (c V u).1
  unfold Optimal defect at c
  unfold dim chains_2 Subvariety at c ⊢
  rw [a.e] at c ⊢
  change {W | MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) T + 2 ≤ MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := matrix_linear_le_lem_542 (X := D.X) (𝓕 := matrixMatrixDef_114 D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.IsConvexMeasureExistsPred2 (core_arithmetic_subset_lem_24 w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ abelian_heights_le_lem_94 Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.matrix_linear_eq_zero_lem_1048 w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := matrix_linear_le_lem_542 (X := D.X) (𝓕 := matrixMatrixDef_114 D Γ) t (a.matrix_linear_eq_zero_lem_1048 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 a.n i w k' (by omega), abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 a.n s]
    omega

end PureShimura.MatrixLinearNs44
