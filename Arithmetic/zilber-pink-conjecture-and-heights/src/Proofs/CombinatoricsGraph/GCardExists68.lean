import Proofs.CoreArithmetic.PureShimuraBoundsNcardExistsPred2
import Proofs.MatrixLinear.MatrixLinearNs2538ConvexMeasureNs1330
import Proofs.ArtinGalois.ArtinGaloisNs1764ComputableEq108

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.G
open PureShimura PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs2538 Set
open CoreArithmeticNs192.PolynomialRingsNs1144 (core_arithmetic_subset_lem_24)

theorem card_exists_lem_68 (v : ConvexMeasureNs1330) {D : PolynomialRingsNs280} {Γ} (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) {C : ℕ → ℕ} (h : OptimalBound D.L D.y₀ Γ C) : IsCardAbsExistsPred26 D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := polynomial_rings_prop_lem_952 v ar
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | Optimal D.L D.y₀ Γ V W}, IsNcardExistsPred2 D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => matrix_linear_eq_lem_12938 W (l w)⟩
  unfold Optimal defect at k
  unfold dim chains_2 Subvariety at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := matrix_linear_le_lem_542 (X := D.X) (𝓕 := matrixMatrixDef_114 D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 a.n t]
    omega
  have f := k {W | MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, WittSubspaceNs904 D.L D.y₀ Γ T → MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) V + MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) T < MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := U.ArtinGaloisNs1764.matrix_linear_exists_lem_1428 v.n1 a.n (WittSubspaceNs904 D.L D.y₀ Γ) (a.IsConvexMeasureExistsPred2 (core_arithmetic_subset_lem_24 w.1 j.1)).1
      (a.matrix_linear_eq_zero_lem_1048 w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742.2.1, fun z => ?_⟩, x1 (polynomial_rings_mem_lem_546 _ _ rfl)⟩
    have := matrix_linear_le_lem_542 (X := D.X) (𝓕 := matrixMatrixDef_114 D Γ) t (a.matrix_linear_eq_zero_lem_1048 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [core_arithmetic_le_lem_5742.2.1.antisymm z, abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 a.n s] at core_arithmetic_le_lem_5916
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) T + 2 ≤ MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 a.n (a.IsConvexMeasureExistsPred2 (core_arithmetic_subset_lem_24 w.1 j.1)).1 y.1.1
    (a.matrix_linear_eq_zero_lem_1048 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem core_arithmetic_eq_lem_22174 (v : ConvexMeasureNs1330) (h : EffectiveBound) : CoreArithmeticNs2632 := fun n L J Γ s m a i =>
  card_exists_lem_68 (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end PureShimuraBounds.G
