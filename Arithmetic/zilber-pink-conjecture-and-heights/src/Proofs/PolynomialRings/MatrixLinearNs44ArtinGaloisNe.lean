import Proofs.MatrixLinear.MatrixLinearNs44AbsExistsPred342
import Proofs.MatrixLinear.MatrixLinearNs44MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs44SchemesCurvesNs522

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 MvPolynomial
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
variable {D : PolynomialRingsNs280} {Γ Λ : Subgroup (matrixLinearDef_768 D.n)} {k w : ℕ} {u f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {V : Set (IsPolynomialRingsEqPred490 D.n ℝ)}

theorem artin_galois_ne_zero_lem_638 (a : CoreArithmeticNs1810 D Γ k u) (b : CoreArithmeticNs1810 D Γ w f) : CoreArithmeticNs1810 D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def IsPolynomialRingsIffPred12 : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.IsNormAbsExistsPred8, CoreArithmeticNs1810 D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : ConvexMeasureNs1330)
include v
theorem detDef (le : Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (nm : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) (m : u ∈ D.IsNormAbsExistsPred8)
    (l : CoreArithmeticNs1810 D Λ w u) : ∃ f ∈ D.IsNormAbsExistsPred8, CoreArithmeticNs1810 D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (arithmeticAction γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (arithmeticAction γ y)) * (D.detDef_26 (IsAbsPropPred2 D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.mvpoly_poly_matrix_exists_lem_12 ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (matrix_linear_mem_lem_348 v.ho (polynomial_rings_eq_lem_90 v.lv g) m) (pow_mem (matrix_linear_mem_lem_2300 (k := 1) v.nu (prod_mem_lem_170 ((v.ho D).1 _) fun y b => K.mvpoly_poly_matrix_exists_lem_12 ⟨γ, g⟩ b)
      (val_abs_le_lem_4.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.threeSiteGhzOrWittVar ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.mvpoly_poly_matrix_exists_lem_12 ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (polynomial_rings_mem_lem_578 v.lv g b)
    have e1 : D.detDef_26 (IsAbsPropPred2 D (γ * s)) y = D.detDef_26 (IsAbsPropPred2 D γ) (arithmeticAction s y) * D.detDef_26 (IsAbsPropPred2 D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.detDef_26 (IsAbsPropPred2 D (γ * s * γ⁻¹ * γ)) y = D.detDef_26 (IsAbsPropPred2 D (γ * s * γ⁻¹)) (arithmeticAction γ y) * D.detDef_26 (IsAbsPropPred2 D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.detDef_26 (IsAbsPropPred2 D γ) y ≠ 0 := K.mvpoly_poly_matrix_exists_lem_12 ⟨γ, g⟩ b
    have polynomial_rings_not_lem_24 : D.detDef_26 (IsAbsPropPred2 D γ) (arithmeticAction s y) ≠ 0 := K.mvpoly_poly_matrix_exists_lem_12 ⟨γ, g⟩ (polynomial_rings_mem_lem_578 v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446, core_arithmetic_eq_lem_24950, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem polynomial_rings_exists_lem_260 (norm_sum_eq_lem_28 : MatrixLinearNs2598) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : IsNcardAbsEqZeroPred D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, IsPolynomialRingsIffPred12 D Λ w V → CutOutInWeight D.X θ N (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) V) := by
  classical
  obtain ⟨N, h⟩ := norm_sum_eq_lem_28 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := abelian_heights_eq_lem_8 f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ polynomial_rings_mem_lem_578 v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 using fun s : T => b _ (polynomial_rings_mem_lem_578 v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (matrix_linear_eq_lem_4446 _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, core_arithmetic_eq_lem_20322 i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := sum_exists_of_submodule_lem_4 v (u := fun y i => u i y) f core_arithmetic_eq_lem_20322 m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ polynomial_rings_mem_lem_578 v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, matrix_linear_eq_lem_4446, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, core_arithmetic_eq_lem_24950,
    core_arithmetic_eq_lem_20322 _ s j _ (polynomial_rings_mem_lem_578 v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).mvpoly_poly_matrix_exists_lem_12 ⟨s, matrix_linear_iff_lem_886 v.lv (polynomial_rings_eq_lem_90 v.lv (f.1 j))⟩
    (polynomial_rings_mem_lem_578 v.lv (t β i) m.1))) (wittMvpolyPolyDef_84 ⟨β, i⟩) this

theorem ncard_eq_lem (zp : ZilberPink) (fb : MvpolyPolyIdealStruct148) (sc : IsSchemesCurvesExistsPred36) (IsNormLePred22 : IsPolynomialRingsExistsPred364) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (dg : IsArtinGaloisExistsPred578) (c2 : CoreArithmeticStruct154) (complexAnalyticDef_134 : IsCoreArithmeticExistsPred274)
    (S : WittSubspaceNs1120) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) : Uniform2 D.L D.y₀ Γ := by
  have h := polynomial_rings_prop_lem_952 v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm D.L D.y₀ Γ k f},
      ∀ B, IsFrame D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, core_arithmetic_le_lem_1308, le, core_arithmetic_eq_lem_11026, nm, c, c', -, n, -⟩ := matrix_linear_eq_lem_7804 v.n1 v.tensorKronecker v.p2 v.lv v.matrixDef_896 v.primeDef_258 v.ho v.mvpolyPolyIdealDef_138 v.polynomial_rings_iff_lem_218 v.sp B ar
  have a := polynomial_rings_prop_lem_952 v (artin_galois_eq_lem_3910 v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.primeDef_258 D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, WittSubspaceNs904 D.L D.y₀ Λ S → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, WittSubspaceNs904 D.L D.y₀ Λ (arithmeticAction γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := matrix_linear_exists_lem_714 v.lv g a
    exact ⟨U', a', e ▸ b.image _, (matrix_linear_eq_lem_14052 nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
  obtain ⟨N, hN⟩ := polynomial_rings_exists_lem_260 v norm_sum_eq_lem_28 B ⟨core_arithmetic_eq_lem_11026, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (abs_sum_le_of_matrix_det_lem v zp fb B) N
  obtain ⟨C', up⟩ := (IsNormLePred22 _ _ _ _ _ _ _ _ D.PolynomialRingsNs272 c n (fun S h γ => mv S h _ (core_arithmetic_le_lem_1308 γ.2))
    (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 core_arithmetic_eq_lem_11026 S) (a.snd v)).2 C
  have IsCoreArithmeticLePred110 : ∀ V ∈ {V | IsPolynomialRingsIffPred12 D Λ (k₀ * δ) V}, MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Λ) V ∧ (∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, IsPolynomialRingsIffPred12 D Λ (k₀ * δ) (arithmeticAction γ.1 '' V)) ∧
      ∀ V' ∈ {V | IsPolynomialRingsIffPred12 D Λ (k₀ * δ) V}, IsPolynomialRingsIffPred12 D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨linear_recurrence_iff_lem_94.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, artin_galois_eq_lem_3646.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := b.2 _ (polynomial_rings_mem_lem_578 v.lv (core_arithmetic_eq_lem_11026 g) (b.1 i)) j
      wittMvpolyPolyDef_84 ((core_arithmetic_eq_lem_20322 γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => polynomial_rings_mem_lem_578 v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := b.2 _ (polynomial_rings_mem_lem_578 v.lv γ⁻¹.2 i) fun z => j ⟨_, z, matrix_linear_eq_lem_4446 γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := detDef v a.g1 nm (core_arithmetic_le_lem_1308 γ⁻¹.2) u1 core_arithmetic_eq_lem_20322
      exact ⟨f, f1, f2, mt (linear_recurrence_eq_lem_228 y i).1 wittMvpolyPolyDef_84, forall_mem_image.2 fun x z => (linear_recurrence_eq_lem_228 _ (polynomial_rings_mem_lem_578 v.lv γ.2 (b.1 z))).2
        ((congrArg u (matrix_linear_eq_lem_4446 γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(IsCoreArithmeticLePred110 V b).1, (IsCoreArithmeticLePred110 V b).2.1, (IsCoreArithmeticLePred110 V b).2.2, (matrix_linear_le_lem_1054 _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (abs_sum_le_of_matrix_det_lem v zp fb B) N
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322, -⟩ := c2 _ _ _ _ _ _ _ _ D.PolynomialRingsNs272 c n (fun S h γ => mv S h _ (core_arithmetic_le_lem_1308 γ.2))
    (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 core_arithmetic_eq_lem_11026 S) (a.snd v)
  obtain ⟨wittMvpolyPolyDef_84, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (WittSubspaceNs904 D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 le S) (a.snd v)
  have := c'.fin
  choose b complexAnalyticDef_134 using complexAnalyticDef_134 D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := supp_coeff_eq_lem_16 D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have convexMeasureDef_372 : IsPolynomialRingsIffPred12 D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, linear_recurrence_eq_lem_228⟩ : ∃ f ∈ T, ∃ G, IsFrame D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := (matrixLinearDef_580 m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (matrix_linear_mem_lem_2300 v.nu mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516) k₀) (show _ ∈ finrankDef_12 D from x1), mul_add k₀ k m ▸ artin_galois_ne_zero_lem_638
        (matrix_linear_eq_lem_7852 (fun γ g => polynomial_rings_eq_lem_4406 γ (le g)) k₀) fun γ g => core_arithmetic_le_lem_5742 γ (core_arithmetic_eq_lem_11026 g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ linear_recurrence_eq_lem_228))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff linear_recurrence_eq_lem_476.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold Optimal defect dim chains_2 Subvariety
  rw [h.e]
  refine ⟨(((IsNormLePred22 _ _ _ _ _ _ _ _ (WittSubspaceNs904 D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 le S) (a.snd v)).1 V cl).trans (up V convexMeasureDef_372)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := wittMvpolyPolyDef_84 V W cl w
  obtain ⟨V', i, j⟩ := u1 _ IsCoreArithmeticLePred110 V convexMeasureDef_372 Y y
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := dg _ ((matrix_linear_le_lem_1054 _ V').symm ▸ hN V' i) _ j
  have z : MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := matrix_linear_mem_lem_1776; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (core_arithmetic_eq_lem_20322 Z Y z y.1 matrix_linear_ne_zero_lem_38)
  obtain ⟨R, r1, r2⟩ := complexAnalyticDef_134 s Z matrix_linear_mem_lem_1776
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (matrix_linear_le_lem_1054 _ _).trans r2⟩, o⟩

end PureShimura.MatrixLinearNs44
