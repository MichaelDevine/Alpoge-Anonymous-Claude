import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CoreArithmetic.PolynomialRingsNs632SumExists4
import Proofs.MatrixLinear.TopMatrixEq772
import Proofs.MatrixLinear.MatrixLinearNs1136MatrixEq346
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.PolynomialRingsNs632
open Set MvPolynomial CoreArithmeticNs192.Top
open CoreArithmeticNs192.CoreArithmeticNs2082 (closed_iff_lem)
open CoreArithmeticNs1418 (PolynomialRingsNs232 IsMvpolyPolyAbsExistsPred30)
open CoreArithmeticNs1418.U (Sub OptimalWithin ConvexMeasureSitesNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open MatrixLinearNs2372
variable {g M b b' : ℕ} {Y : Set (ArtinGaloisNs1088 g)}
theorem polynomial_rings_le_of_mvpoly_poly_lem_18 {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : PolynomialRingsNs232 univ b P) : PolynomialRingsNs232 univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem tensor_liouville_le_lem_94 (l : b ≤ b') (h : IsMvpolyPolyAbsExistsPred30 univ M b Y) : IsMvpolyPolyAbsExistsPred30 univ M b' Y := h.imp fun _ k => ⟨fun P m => polynomial_rings_le_of_mvpoly_poly_lem_18 l (k.1 P m), k.2⟩
theorem abs_eq_zero_lem_362 (h : IsMvpolyPolyAbsExistsPred30 univ M b Y) {Θ} (t : PolynomialRingsNs232 univ b Θ) : IsMvpolyPolyAbsExistsPred30 univ M b {σ ∈ Y | eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem artin_galois_exists_lem_690 (h : IsMvpolyPolyAbsExistsPred30 univ M b Y) : Closed2 (artinGaloisDef_872 M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem matrix_linear_exists_lem_152 (no : F.ArtinGaloisStruct628 (absDef_314 g) (artinGaloisDef_872 M)) (h : Closed2 (artinGaloisDef_872 M) Y) : ∃ b, IsMvpolyPolyAbsExistsPred30 univ M b Y := by
  obtain ⟨s, k⟩ := closed_iff_lem.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, IsMvpolyPolyAbsExistsPred30 univ M b Z) ∧ Y ⊆ Z} ⟨absDef_314 g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => artin_galois_exists_lem_690
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((closed_iff_lem.1 (artin_galois_exists_lem_690 c)).1 u) n
  exact v (m ⟨⟨_, abs_eq_zero_lem_362 (tensor_liouville_le_lem_94 (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem matrix_linear_le_lem_1054 (sqrtNormIntegralDef : ArtinGaloisNs94) (E : Set (ArtinGaloisNs1088 g)) : E ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) E := fun x u => ⟨1, one_mem _, x, u, (polynomial_rings_mem_lem_82 sqrtNormIntegralDef x).symm⟩

theorem artin_galois_eq_lem_7748 (f : CoreArithmeticNs1418.SchemesCurvesNs450) (alg : IsMatrixLinearEqZeroPred42) : ArtinGaloisNs3128 := fun g M a C S V L _ le abs_sum_le_of_matrix_det_lem s c l o => by
  obtain ⟨-, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := f.val_fld_2810 _ _ _ (f.val_fld_4112 _ _ _ _ _ (f.val_fld_3482 g M _ L.1)).1
  have d : dim (artinGaloisDef_872 M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (closed_iff_lem.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.val_fld_6634 g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.val_fld_6634 g τ).2.1 𝔰 a
    refine ((polynomial_rings_le_lem_1608 _ _ (u.trans ((b.symm.trans w).le.trans (matrix_linear_le_lem_1054 f.val_fld_4024 _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := sum_exists_lem_4 (O := fun Z => {W | OptimalWithin M Z W}) (T := fun Y => {W | OptimalWithin M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (CoreArithmeticNs3552 := IsMvpolyPolyAbsExistsPred30 univ M) (r := dim (artinGaloisDef_872 M)) (a := a) le tensor_liouville_le_lem_94 abs_sum_le_of_matrix_det_lem (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := abs_eq_zero_lem_362 y (polynomial_rings_le_of_mvpoly_poly_lem_18 u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (polynomial_rings_le_lem_1756 W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := polynomial_rings_not_lem_24 _ (artin_galois_exists_lem_690 k)
        obtain ⟨Z, i, j⟩ := (convexMeasureDef_106 _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show OptimalWithin M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | OptimalWithin M V W} ⊆ {W | OptimalWithin M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => tensor_liouville_le_lem_94 (Nat.le_self_pow (by simp) _) (matrix_linear_le_lem_2088 W (e w))⟩

theorem polynomial_rings_eq_lem_4332 (f : CoreArithmeticNs1418.SchemesCurvesNs450) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (matrix_linear_le_lem_842 : IsCompactExistsPred) (L : ConvexMeasureSitesNs g M) {𝔥 : Lie g} {τ} (h : ConvexMeasureNs1540 𝔥 τ) (t1 : WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) Y)
    (t2 : Y ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥)) : ∃ 𝔨 ≤ 𝔥, (IsAbsExistsPred6 𝔨).Nonempty ∧ Y = abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔨) := by
  have sqrtNormIntegralDef := f.val_fld_4024
  obtain ⟨norm_sum_eq_lem_28, coreArithmeticDef_430, -, ad, -⟩ := (f.val_fld_6634 g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, linear_recurrence_eq_lem_486, rfl⟩ := ((f.val_fld_5342 g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((matrix_linear_le_lem_842 g 𝔥 τ norm_sum_eq_lem_28).2 (artin_galois_exists_of_submodule_lem g M)).2 𝔨 x ((f.val_fld_6634 g x).2.1 𝔨 linear_recurrence_eq_lem_486).1 (coreArithmeticDef_430 ▸ (matrix_linear_le_lem_1054 sqrtNormIntegralDef _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.val_fld_6048 g _ ((sqrtNormIntegralDef g).2.1 s⁻¹).1
  obtain ⟨h_step_hyp_25170, c⟩ := c1 𝔨
  obtain ⟨-, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (c2 𝔨 h_step_hyp_25170 c).2.2 x linear_recurrence_eq_lem_486.1
  obtain ⟨-, polynomial_rings_eq_lem_3516, -, polynomial_rings_exists_lem_690, -⟩ := (f.val_fld_6634 g _).2.1 h_step_hyp_25170 (mvpoly_poly_eq_lem_1986 linear_recurrence_eq_lem_486)
  rw [← polynomial_rings_eq_lem_3516, ← _root_.funext ((sqrtNormIntegralDef g).1 (s⁻¹).1)] at polynomial_rings_eq_lem_4406
  rw [← coreArithmeticDef_430] at s2
  have val_fld_2500 : IsAbsExistsPred6 (h_step_hyp_25170 ⊓ 𝔥) = IsAbsExistsPred6 h_step_hyp_25170 := (artin_galois_eq_lem_3634 inf_le_left).antisymm fun y u => by
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.2 y u.1
    refine artin_galois_eq_lem_3634 (le_inf (log_sum_prod_exists_lem _ ((polynomial_rings_exists_lem_690 y).1 u).2.2) (log_sum_prod_exists_lem _ ((ad y).1 ?_).2.2)) ((((f.val_fld_6634 g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, matrix_linear_mem_lem_1776, rfl⟩ := polynomial_rings_eq_lem_4406.superset u
    obtain ⟨z', matrix_linear_ne_zero_lem_38, rfl⟩ := s2 matrix_linear_mem_lem_1776
    rwa [matrix_linear_eq_lem_4446 sqrtNormIntegralDef s matrix_linear_ne_zero_lem_38.1]
  refine ⟨h_step_hyp_25170 ⊓ 𝔥, inf_le_right, val_fld_2500.symm ▸ ⟨_, (polynomial_rings_exists_lem_690 _).2 (mvpoly_poly_eq_lem_1986 linear_recurrence_eq_lem_486)⟩, val_fld_2500.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, core_arithmetic_le_lem_1694, e⟩ => ⟨t * s, mul_mem t1 s1, _, polynomial_rings_eq_lem_4406.subset ⟨y, core_arithmetic_le_lem_1694, rfl⟩, by
      rw [← polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ core_arithmetic_le_lem_1694.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, core_arithmetic_le_lem_1694, e⟩ => ?_⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, rfl⟩ := polynomial_rings_eq_lem_4406.superset core_arithmetic_le_lem_1694
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, matrix_linear_mem_lem_1776, e.trans (polynomial_rings_eq_lem_878 sqrtNormIntegralDef _ _ matrix_linear_mem_lem_1776.1).symm⟩
end

open PureShimura
open MatrixLinearNs2372 (artin_galois_exists_of_submodule_lem artinGaloisDef_872)
theorem polynomial_rings_eq_lem_2818 {D : PolynomialRingsNs280} {Λ : Subgroup (matrixLinearDef_768 D.n)} (artinGaloisDef_260 : ∀ γ ∈ Λ, IsMatrixLinearEqPred634 D.L D.y₀ γ) {k f} (h : IsForm D.L D.y₀ Λ k f) :
    abelian_heights_le_lem_94 Λ (card_iff_lem_18 D f) = card_iff_lem_18 D f := by
  have o : ∀ y : IsPolynomialRingsEqPred490 D.n ℝ, arithmeticAction 1 y = y := fun y => by simp [arithmeticAction]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(artinGaloisDef_260 γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := MatrixLinearNs642.MatrixLinearNs1136.matrix_linear_prop_lem_1724 (artinGaloisDef_260 _ (inv_mem l)) b
  rwa [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, o] at this

theorem artin_galois_eq_lem_6736 (f : CoreArithmeticNs1418.SchemesCurvesNs450) (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (matrix_linear_le_lem_842 : MatrixLinearNs2372.IsCompactExistsPred) (lv : PureShimura.F.CanonicalHeights) (matrix_linear_nonempty_lem_12 : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (artin_galois_prop_lem_526 : MatrixLinearNs642.IsPolynomialRingsEventuallyPred2) : PolynomialRingsStruct412 := by
  intro D g m c τ M Λ a w F mvpoly_poly_le_of_submodule_lem L lam matrix_eq_lem_2602 wl abs_lt_lem_58 off abs_sum_le_of_matrix_det_lem
  have sqrtNormIntegralDef := f.val_fld_4024
  have finrankDef_12 := f.val_fld_3482 g M _ L.1
  have no := (f.val_fld_4112 _ _ _ _ _ finrankDef_12).1
  have s0 := (f.val_fld_6206 _ _ _ _ _ _ _ _ _ finrankDef_12 (f.val_fld_952 g M _ L.1 L.2)).1
  have inv := (f.val_fld_3636 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, core_arithmetic_le_lem_5742, -⟩ := artin_galois_prop_lem_526 _ _ _ _ _ c D.mem
  have sumDef_200 := mvpoly_poly_le_of_submodule_lem _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := matrix_linear_nonempty_lem_12 _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (mvpoly_poly_le_of_submodule_lem x u).1.1 h.1 ((mvpoly_poly_le_of_submodule_lem x u).2.trans o.2.symm)⟩
  have artinGaloisDef_260 : ∀ γ ∈ Λ, IsMatrixLinearEqPred634 D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have matrixDef_332 : ∀ γ ∈ Λ, ∀ x ∈ D.X, arithmeticAction γ x ∈ D.X := fun γ h x u => (artinGaloisDef_260 γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, polynomialRingsDef_2 D.X τ (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (τ '' E)) = abelian_heights_le_lem_94 Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, MatrixLinearNs642.B.inj_eq_lem_454 c ((mvpoly_poly_le_of_submodule_lem x u).2.symm.trans ((congrArg MatrixLinearNs2372.artinGaloisDef_132 (e.trans (t.2 y (h v)).symm)).trans
        (mvpoly_poly_le_of_submodule_lem _ (matrixDef_332 γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨matrixDef_332 γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.complexAnalyticDef_2, ∀ U, (∀ σ x, c.ArtinGaloisNs2824 σ x → (σ ∈ MatrixLinearNs2372.IsAbsExistsPred6 𝔨 ↔ x ∈ IsAbsExistsPred6 D.L D.y₀ U)) → τ '' IsAbsExistsPred6 D.L D.y₀ U = MatrixLinearNs2372.IsAbsExistsPred6 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (mvpoly_poly_le_of_submodule_lem x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (artin_galois_eq_lem_3634 l u)
      exact ⟨x, (k _ x (mvpoly_poly_le_of_submodule_lem x v)).1 u, rfl⟩
  have hS : MatrixLinearNs2372.WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2)) := ⟨_, ⟨_, sumDef_200.1⟩, rfl⟩
  have IsCoreArithmeticLtPred36 : ∀ x ∈ D.X, τ x ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2) := fun x u => matrix_linear_le_lem_1054 sqrtNormIntegralDef _ (mvpoly_poly_le_of_submodule_lem x u).1
  have sp : ∀ Y, WittSubspaceNs904 D.L D.y₀ Λ Y ↔ ∃ T, MatrixLinearNs2372.WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) T ∧ T ⊆ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2) ∧ Y = polynomialRingsDef_2 D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, artin_galois_eq_lem_3634 l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => polynomialRingsDef_2 D.X τ (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := polynomial_rings_eq_lem_4332 f core_arithmetic_le_lem_2090 matrix_linear_le_lem_842 L (MatrixLinearNs642.B.val_eq_lem_8 core_arithmetic_le_lem_2090 sumDef_200) t1 t2
      obtain ⟨U, s, k⟩ := core_arithmetic_le_lem_5742 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', MatrixLinearNs2372.Closed2 (artinGaloisDef_872 M) Z → MatrixLinearNs2372.Closed2 (artinGaloisDef_872 M) Z' → Z ⊆ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2) →
      polynomialRingsDef_2 D.X τ Z ⊆ polynomialRingsDef_2 D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, core_arithmetic_le_lem_1694, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y core_arithmetic_le_lem_1694
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (matrix_linear_eq_lem_4446 sqrtNormIntegralDef s core_arithmetic_le_lem_1694.1).symm⟩⟩).2, rfl⟩
  have cS := closed_iff_lem.1 (s0.1 _ hS).1
  generalize MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2) = S at *
  have mk : ∀ T : Set (MatrixLinearNs718 D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm D.L D.y₀ Λ k f) →
      MatrixLinearNs2372.Closed2 (artinGaloisDef_872 M) {σ ∈ S | ∀ f ∈ T, σ ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (τ '' card_iff_lem_18 D f)} ∧
      polynomialRingsDef_2 D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (τ '' card_iff_lem_18 D f)} =
        {J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀ | ∀ f ∈ T, ∀ B, IsFrame D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, polynomialRingsDef_2 D.X τ (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (τ '' card_iff_lem_18 D f)) = card_iff_lem_18 D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (polynomial_rings_eq_lem_2818 artinGaloisDef_260 k)
    refine ⟨closed_iff_lem.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨IsCoreArithmeticLtPred36 x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((closed_iff_lem.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(matrix_linear_exists_lem_152 no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (CutOutInWeight D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (abs_lt_lem_58 b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := abs_sum_le_of_matrix_det_lem δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (τ '' card_iff_lem_18 D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨polynomial_rings_le_of_mvpoly_poly_lem_18 (matrix_eq_lem_2602 l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := prime_spectrum_ideal_norm_ideal_le_lem_2 (X := D.X) (τ := τ) (ConvexMeasureGenNs := Closed2 D.L D.y₀ Λ) (h_step_hyp_24814 := MatrixLinearNs2372.Closed2 (artinGaloisDef_872 M)) (S := S) (fun Z z => (matrix_linear_exists_lem_152 no z).elim fun b k => (abs_lt_lem_58 b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.val_fld_2810 _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, abs_lt_lem_58 _ W (linear_recurrence_eq_lem_228 W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end PureShimuraBounds.B.PolynomialRingsNs632
