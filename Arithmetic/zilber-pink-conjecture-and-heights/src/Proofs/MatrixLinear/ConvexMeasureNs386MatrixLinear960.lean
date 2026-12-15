import Proofs.CoreArithmetic.MixedShimuraPolynomialRingsMem
import Proofs.MatrixLinear.ConvexMeasureNs386MvpolyPolyMem

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex PureShimura Filter Topology CoreArithmeticNs3622 MixedShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open OptimalSubvarieties (co matrixMatrixDef_14 matrixLinearDef_1370 absDef_574)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)
variable {n g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.WittSubspaceNs918.matrix_linear_prop_lem_960 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (surjDef_24 : MvpolyPolyStruct30) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) (core_arithmetic_eq_lem_23704 : WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8) (matrixLinearDef_510 : MatrixLinearNs1186) (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
    (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) : WittSubspaceNs918.IsWittSubspaceEqPred1246 inf_place_fld_8 := fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (mvpolyPolyDef_182 g))
      (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (al g) (WittSubspaceNs918.polynomial_rings_mem_lem_68 lb a d core_arithmetic_eq_lem_23704 al g)))) fun M M0 ⟨⟨⟨c, h_step_hyp_5426, tac_step_4⟩, mvpolyPolyDef_182⟩, core_arithmetic_eq_lem_23704, al, a0⟩ r 𝔲 𝒟 LinearRecurrenceNs110 B κ _ θ h_step_hyp_7054 b
        n D μ₀ e Γ h₀ gp W cl => by
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4
  obtain ⟨-, mvpolyPolyDef_182⟩ := mvpolyPolyDef_182 r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b
  obtain ⟨⟨𝒯, finrankDef_12⟩, core_arithmetic_eq_lem_23704, -⟩ := core_arithmetic_eq_lem_23704 r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b
  have top : IsAbsExistsPred6 D μ₀ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := Set.ext fun μ => and_iff_left (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial)
  obtain ⟨ad, un, primeSpectrumIdealPrimeSpectrumDef_10⟩ := (matrixLinearDef_510 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have norm_sum_eq_lem_28 : ArtinGaloisNs1668 (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀) := ⟨ad.1.matrix_linear_prop_lem_2132 a.l, PureShimura.L.abelian_heights_eq_lem_404 ad.2⟩
  obtain ⟨G, Φ, π, artinGaloisDef_1108⟩ := polynomial_rings_eq_lem_2166 a y d t lc surjDef_24.core_arithmetic_eq_lem_9840 M0 LinearRecurrenceNs110 norm_sum_eq_lem_28
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b _ _ norm_sum_eq_lem_28 (un le_top)).1
  have schemesCurvesDef_666 := (a0 r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b _ _ norm_sum_eq_lem_28).1
  rw [primeSpectrumIdealPrimeSpectrumDef_10, top] at artinGaloisDef_1108 z₁ schemesCurvesDef_666
  have X := fun μ m => artinGaloisDef_1108.im.2 ⟨μ, m, rfl⟩
  have st := (((mvpolyPolyIdealDef_138 n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ abelian_heights_le_lem_94 M {x} → ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ x) (artin_galois_exists_lem_240 𝒟.θ θ z) := fun x m z m' i => (mvpolyPolyDef_182 x m z m').2
    (matrix_linear_subset_lem_24 (W' := submoduleAbsDef _ x) (Set.singleton_subset_iff.2 ⟨OptimalSubvarieties.matrix_linear_mem_lem_1500 _ m.1, matrix_linear_mem_lem_328 m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ)) (artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((mvpolyPolyDef_182 _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ)) (artin_galois_exists_lem_240 𝒟.θ θ z)}
  have core_arithmetic_ne_zero_lem_70 : ∀ z ∈ V, ∃ μ ∈ W, z ∈ abelian_heights_le_lem_94 M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 (s₁ k) j).2 ((z₁.le (artin_galois_mem_lem_1248 ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (matrix_linear_eq_lem_8920 j (matrix_linear_eq_lem_2334 (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((core_arithmetic_eq_lem_23704 ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨cont_mem_lem_16 k, μ, i, matrix_linear_eq_lem_8920 j ((mvpolyPolyDef_182 x m z (cont_mem_lem_16 k)).2 (artin_galois_mem_lem_1248 k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := schemesCurvesDef_666.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := core_arithmetic_ne_zero_lem_70 z j
    (z₀.le (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ abelian_heights_le_lem_94 M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F h_step_hyp_48996 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s h_step_hyp_48996
  obtain ⟨c₀, 𝒰, c0, core_arithmetic_eq_lem_16174, un⟩ := deriv_norm_eventually_lem a y surjDef_24 M0 tac_step_4 b finrankDef_12 (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π artinGaloisDef_1108 schemesCurvesDef_666
  obtain ⟨φ, g1, -, g2, coreArithmeticDef_2204⟩ := val_exists_lem a artinGaloisDef_260 deriv_norm_integral_le_lem_2 fx im h₀ e gp le_rfl y.lv coreArithmeticDef_2492 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := artinGaloisDef_1108.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := artinGaloisDef_1108.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := artinGaloisDef_1108.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.matrix_eq_zero_lem_294 fun φ => (Submodule.mem_bot ℚ).1 (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.1 s0 φ)
    rw [← e1, ← e2, PureShimura.L.sum_eq_zero_lem_176, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' core_arithmetic_eq_lem_16174
  obtain ⟨P, zc⟩ := o.complex_analytic_exists_of_deriv_inj_lem ⟨v, m₁⟩
  obtain ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := coreArithmeticDef_2204 _ G Φ π 𝒰 U subset_rfl artinGaloisDef_1108 c0 o
  obtain ⟨U', -, u1, core_arithmetic_eq_lem_20322, P', -, wittMvpolyPolyDef_84⟩ := ComplexAnalyticNs6.P.core_arithmetic_eq_lem_7616 a.G.f.val_fld_3952 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    coreArithmeticDef_2204 (fun γ u v m => g2 v m _ (U.schemes_curves_eq_lem_248 γ u v m).1 (U.schemes_curves_eq_lem_248 γ u v m).2.symm) artin_galois_eq_lem_10278
  rw [u1, core_arithmetic_eq_lem_20322] at wittMvpolyPolyDef_84
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 wittMvpolyPolyDef_84 fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (OptimalSubvarieties.MatrixLinearNs1428.mvpoly_poly_card_mem_lem_12 _ _ (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨core_arithmetic_eq_lem_16174, by rw [← e1, ← show U.x v = cardProdDef _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((OptimalSubvarieties.convex_measure_eq_zero_lem_1000 l (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := core_arithmetic_ne_zero_lem_70 z j
    refine (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 l (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 wittMvpolyPolyDef_84 _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F h_step_hyp_48996))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end MixedShimura.ConvexMeasureNs386
end
