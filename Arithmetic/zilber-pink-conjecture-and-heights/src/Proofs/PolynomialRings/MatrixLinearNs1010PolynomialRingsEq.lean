import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.MatrixLinearNs1010PolynomialRingsEqPart2

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.MatrixLinearNs1010
open PureShimura CoreArithmeticNs3622 Filter Topology MvPolynomial Matrix Metric
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffExistsPred32 ArtinGaloisNs80 core_arithmetic_eq_lem_236 linear_recurrence_le_lem)
open OptimalSubvarieties (co absDef_574 DetStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {h_step_hyp_48706 : Finset (Finset (MatrixLinearNs2372.MatrixLinearNs1568 g M))} {l : B.L r} {x z : B.P r}
theorem _root_.WittSubspaceNs918.polynomial_rings_eq_lem_7078 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (q : WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8) (artinGaloisDef_132 : WittSubspaceNs918.IsAbsMemPred24 inf_place_fld_8) (matrix_linear_mem_lem_2754 : WittSubspaceNs918.IsWittSubspaceEqPred1074 inf_place_fld_8) : WittSubspaceNs918.IsWittSubspaceExistsPred286 inf_place_fld_8 := fun g =>
  ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (q g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (artinGaloisDef_132 g) (matrix_linear_mem_lem_2754 g))))
  fun M _ ⟨⟨c, h_step_hyp_48706, hg⟩, q, artinGaloisDef_132, matrix_linear_mem_lem_2754⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ _ θ 𝒯 s l x n => by
  have b := a.b.val_fld_5832 g r M c h_step_hyp_48706 hg
  obtain ⟨⟨h_step_hyp_7054, mvpolyPolyDef_182⟩, q, -⟩ := q r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := MixedShimura.L.matrix_linear_exists_lem_1524 a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (CoreArithmeticNs1920 B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (matrixLinearDef_768 B.E.n) := Units.val_injective.countable
  refine finrank_le_lem_280 a.G a.k mvpolyPolyDef_182 hW (fun η : B.E.core_arithmetic_eq_of_matrix_lem_476 3 => {z | z.1 ∈ OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ B.IsMatrixLinearLePred z ∈ arithmeticAction η.1 '' B.E.submoduleAbsDef (MixedShimura.L.mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := PureShimura.WittSubspaceNs26.mvpoly_poly_eq_lem_4 y.lv y.complex_analytic_eq_lem_634 (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ B.IsMatrixLinearLePred p ∈ arithmeticAction η.1 '' B.E.submoduleAbsDef (MixedShimura.L.mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, core_arithmetic_eq_lem_20322, -⟩ := (a.l.val_fld_546 g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.val_fld_3436 _ _ _ t1).1 _ p2
    have polynomial_rings_exists_of_coeff_lem_6 : ArtinGaloisNs1668 (B := B) (l.1, (MixedShimura.L.mvpoly_poly_le_of_submodule_lem l).map (submoduleDef_162 η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, matrix_linear_eq_lem_6810, -⟩, -⟩ := sqrtNormIntegralDef g r B _ p polynomial_rings_exists_of_coeff_lem_6
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨core_arithmetic_eq_lem_20322.ge h.1, (PureShimura.WittSubspaceNs26.closed_eq_lem_28 p2.2).ge (t2.le h.2)⟩, fun w hw => complex_analytic_eq_lem_778 a y s (matrix_linear_eq_lem_6810 w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 polynomial_rings_exists_of_coeff_lem_6).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (MixedShimura.L.submodule_mem_lem_382 a polynomial_rings_exists_of_coeff_lem_6.1.2.1).le.trans ((add_le_add (MixedShimura.L.matrix_linear_eq_lem_7320 a n.1 p1).le
      ((MixedShimura.L.finrank_submodule_le_lem_6 inf_le_left).trans (v2.trans matrix_linear_le_lem_2088).le)).trans (MixedShimura.L.submodule_mem_lem_382 a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := matrix_linear_mem_lem_2754 r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (artin_galois_exists_lem_240 (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (OptimalSubvarieties.core_arithmetic_eq_lem_248 _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have core_arithmetic_eq_zero_lem_70 : ConvexMeasureNs1122 (artin_galois_exists_lem_240 (co M) θ ((T', z.2) : B.P r)) (artin_galois_exists_lem_240 (co M) θ z) :=
    complex_analytic_eq_lem_64 (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, core_arithmetic_eq_lem_15176, e⟩ := complex_analytic_subset_lem_6 (((q ⊤).1 _).1 (artinGaloisDef_132 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s _ ((y.polynomial_rings_eq_lem_776 B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, PureShimura.WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ (w' w hw)⟩)
    (complex_analytic_mem_lem_16 hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (matrix_linear_eq_lem_3008 core_arithmetic_eq_zero_lem_70))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, core_arithmetic_eq_lem_15176, e.symm⟩, core_arithmetic_eq_zero_lem_70⟩
theorem _root_.WittSubspaceNs918.artin_galois_mem_lem_454 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (IsMatrixLinearLePred76 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) : WittSubspaceNs918.matrix_linear_eq_lem_1086 inf_place_fld_8 := fun t l1 sqrtNormIntegralDef q lc derivDef_58 g =>
  ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (IsMatrixLinearLePred76 g) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (q g) (derivDef_58 g))))
  fun M m0 ⟨⟨c, h_step_hyp_48706, hg⟩, IsMatrixLinearLePred76, q, derivDef_58⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ _ θ 𝒯 s l x n u => by
  have b := a.b.val_fld_5832 g r M c h_step_hyp_48706 hg
  obtain ⟨⟨h_step_hyp_5426, prop_fld_1252⟩, -⟩ := IsMatrixLinearLePred76 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s
  obtain ⟨⟨h_step_hyp_7054, mvpolyPolyDef_182⟩, q, -⟩ := q r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := derivDef_58 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, IsNormLePred22, z, -, im, matrix_linear_eq_lem_6810, inj, -⟩, -⟩ := sqrtNormIntegralDef g r B l x n
  obtain ⟨-, hW, abelianHeightsDef_260, -⟩ := ((l1 g r B).2 l x).2 n
  have artin_galois_le_lem_2234 : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have h_card_subset_hyp_2 : CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := complex_analytic_le_lem_22 a y t abelian_heights_eq_lem_2914 u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := artinGaloisDef_14 a.G a.k mvpolyPolyDef_182 hW op IsNormLePred22 z im
    (fun w hw => complex_analytic_eq_lem_778 a y s (matrix_linear_eq_lem_6810 w hw) ((op.eventually_mem hw).mono fun w u => artin_galois_le_lem_2234 ⟨w, u, rfl⟩))
    (fun w hw => core_arithmetic_eq_lem_19028 a y b s op artin_galois_le_lem_2234 matrix_linear_eq_lem_6810 hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := matrix_linear_prop_lem_1924 y b s m0 abelian_heights_eq_lem_2914 hp h0
      obtain ⟨q, hq, q0, e⟩ := IsSubmoduleIffPred (matrix_linear_exists_lem_198 a y t lc m0 abelian_heights_eq_lem_2914 n s1 s2) (fun _ h => mvpolyPolyDef_182.ne _ (s1 h.2))
        (fun c => (cont_eq_lem_176 a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := artin_galois_exists_lem_600 a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 hz) o, k⟩, (sum_exists_lem_6 b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := artin_galois_exists_lem_600 a hW hq.1
      exact ⟨w, hw, matrix_linear_eq_lem_12252 ((sum_exists_lem_6 b s (hW hw) (s1 hq.2)).2 o) (mvpoly_poly_iff_lem_150 q0 h0 e)⟩
  obtain ⟨schemesCurvesDef_666, fl, -⟩ := F K₀ c₀ r₀
  have e : IsAbsPropPred2 (B.X r) (artin_galois_exists_lem_240 (co M) θ) (submoduleAbsDef l x) = CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 hw) ((sum_exists_lem_6 b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := artin_galois_exists_lem_600 a hW hp
      exact complex_analytic_mem_lem_16 ⟨hW hw, fun _ _ h => h w hw⟩ (h_card_subset_hyp_2 hp) ((sum_exists_lem_6 b s (hW hw) (h_card_subset_hyp_2 hp)).2 o)
  rw [e] at schemesCurvesDef_666
  have un : ∀ (l' : B.L r) p, OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l'.1 → submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) p ⊆ submoduleAbsDef l' p := fun _ _ h _ v =>
    ⟨OptimalSubvarieties.submodule_exists_lem_20 h _ v.1, MixedShimura.L.submodule_exists_lem_20 bot_le v.2⟩
  have h_step_hyp_41050 : MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) (CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x)) := ⟨((q ⊤).1 _).2 ⟨schemesCurvesDef_666.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := complex_analytic_le_lem_22 a y t abelian_heights_eq_lem_2914 u' v (abelianHeightsDef_260 w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (abelianHeightsDef_260 w hw).2.1.le hw', rfl⟩⟩, schemesCurvesDef_666.2.1,
    fun Y Z h h' => schemesCurvesDef_666.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨h_step_hyp_41050, ?_⟩
  obtain ⟨S, cS, d⟩ := complex_analytic_mem_lem_112 a.G a.k prop_fld_1252 h_step_hyp_41050
  obtain ⟨-, -, p, hp, sub, IsMvpolyPolyCoeffEventuallyPred⟩ := F _ (card_le_of_mvpoly_poly_lem_20 (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (mvpolyPolyDef_182.ne z (hW hz)) (mvpolyPolyDef_182.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (artin_galois_mem_lem_1248 hp)
    (Set.Subset.trans (e.ge.trans (complex_analytic_subset_lem_6 (OptimalSubvarieties.polynomial_rings_prop_lem_1004 (Set.subset_univ _) (OptimalSubvarieties.core_arithmetic_mem_lem_608 _ _ _ _)) sub))
      (OptimalSubvarieties.abs_eq_lem_836 (((q _).1 _).1 (OptimalSubvarieties.core_arithmetic_mem_lem_608 _ _ _ _)).1 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (abelianHeightsDef_260 p hp).2.1.le).trans sub)).symm.trans IsMvpolyPolyCoeffEventuallyPred)
theorem _root_.WittSubspaceNs918.polynomial_rings_eq_lem_5488 {inf_place_fld_8 : ℕ} (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (IsMatrixLinearLePred76 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8) : WittSubspaceNs918.IsMvpolyPolyMatrixExistsPred34 inf_place_fld_8 := fun g =>
  ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (IsMatrixLinearLePred76 g) (al g)) fun M _ ⟨IsMatrixLinearLePred76, al⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ _ θ 𝒯 s => by
  obtain ⟨⟨h_step_hyp_5426, mvpolyPolyDef_182⟩, -⟩ := IsMatrixLinearLePred76 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s
  have schemesCurvesDef_666 : ∀ S, CoreArithmeticNs3754 M 𝔲 S → MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ θ 𝒯 s l x n u).1
  refine ⟨⟨schemesCurvesDef_666, fun W w => ?_⟩, fun W 𝒞 w => PureShimura.WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 mvpolyPolyDef_182 w⟩
  have core_arithmetic_eq_lem_9530 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, core_arithmetic_mem_lem_1062⟩, polynomial_rings_eq_lem⟩ := (a.G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1.wf {S | CoreArithmeticNs3754 M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (core_arithmetic_eq_lem_9530 h₁).1).1.matrix_linear_prop_lem_2132 a.l, MixedShimura.L.matrix_linear_mem_lem_328 (core_arithmetic_eq_lem_9530 h₁), fun _ _ _ _ => trivial, fun _ _ => PureShimura.L.matrix_linear_mem_lem_2534⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (core_arithmetic_eq_lem_9530 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => artin_galois_mem_lem_1248 ⟨(p2 _ (core_arithmetic_eq_lem_9530 h₁).1).2.1.ge (core_arithmetic_eq_lem_9530 h).1, MixedShimura.L.matrix_linear_mem_lem_328 (core_arithmetic_eq_lem_9530 h), PureShimura.L.matrix_linear_mem_lem_2534⟩⟩ fun S h => (schemesCurvesDef_666 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, core_arithmetic_mem_lem_1062⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_step_hyp_51380⟩
  have : Countable (CoreArithmeticNs1920 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (matrixLinearDef_768 B.D.n) := Units.val_injective.countable
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → ℤ))
  have : Countable (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) := Subtype.countable
  have PolynomialRingsNs1846 := (((l1 g r B).2 l x).2 n).2.1
  have PolynomialRingsNs1210 := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : OptimalSubvarieties.artin_galois_eq_lem_4852 g r M × B.D.core_arithmetic_eq_of_matrix_lem_476 M, (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z).Nonempty →
      CoreArithmeticNs3754 M 𝔲 (CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, sumDef_606⟩ := complex_analytic_le_lem_22 a y t abelian_heights_eq_lem_2914 p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := MixedShimura.L.matrix_linear_eq_lem_10312 a a1 mvpoly_poly_eq_lem_1986
    exact ⟨_, v, c1, le_inf u (sumDef_606 _ u'), by rw [c2, a2, polynomial_rings_eq_lem_4406, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := PureShimura.WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 mvpolyPolyDef_182 w ((Set.to_countable
    {p : OptimalSubvarieties.artin_galois_eq_lem_4852 g r M × B.D.core_arithmetic_eq_of_matrix_lem_476 M | (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z).Nonempty}).image
      fun p => CoreArithmeticNs3622.abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (schemesCurvesDef_666 _ (key p hp)).1) fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨p, hp, o, o'⟩ := artin_galois_exists_lem_600 a PolynomialRingsNs1846 (core_arithmetic_mem_lem_1062 core_arithmetic_eq_lem_15176)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := matrix_linear_eq_lem_8302 a PolynomialRingsNs1210 (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (h_step_hyp_51380 core_arithmetic_eq_lem_15176)) o)
    have m : p ∈ submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (polynomial_rings_eq_lem ⟨key p hp, c⟩ (matrix_linear_subset_lem_24 Set.inter_subset_left)) ((matrix_linear_subset_lem_24 ?_).trans (matrix_linear_eq_lem_8302 a PolynomialRingsNs1210))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end MixedShimura.MatrixLinearNs1010
end
