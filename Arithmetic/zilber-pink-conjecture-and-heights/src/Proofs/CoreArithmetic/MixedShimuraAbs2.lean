import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura CoreArithmeticNs3622 MatrixLinearNs2372.F TensorLiouvilleNs24
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G) := have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (matrixLinearDef_768 n) := have : Countable (CoreArithmeticNs1920 n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem absDef_2 (a₀ : CoreArithmeticStruct268) (lv : F.CanonicalHeights) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, ArtinGaloisNs1668 l x → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 → Closed2 (B.X r) 𝓕 (abelian_heights_le_lem_94 M (submoduleAbsDef l x))) (em : Closed2 (B.X r) 𝓕 ∅)
    (polynomial_rings_iff_lem_290 : ∀ W (𝒞 : Set (Set (B.P r))), Subvariety (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, Closed2 (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : ArtinGaloisNs1668 l x) (polynomial_rings_not_lem_24 : OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : Subvariety (B.X r) 𝓕 W)
    (matrix_linear_eq_lem_7568 : p ∈ W) (abelianHeightsDef_260 : W ⊆ abelian_heights_le_lem_94 M (submoduleAbsDef l x)) (complexAnalyticDef_38 : W ⊆ coreArithmeticDef_62 M 𝔲 p) : ∃ b ∈ submoduleAbsDef l x, b ∈ abelian_heights_le_lem_94 M {p} ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 b) b = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p ∧
      ArtinGaloisNs1668 (l ⊓ tensorLiouvilleDef_70 𝔲 b) b ∧ W ⊆ abelian_heights_le_lem_94 M (submoduleAbsDef (l ⊓ tensorLiouvilleDef_70 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => artin_galois_mem_lem_78 (γ := γ) (δ := δ) poly_exists_lem_24 l1 IsMatrixSumEqPred2 (OptimalSubvarieties.tensor_liouville_eq_lem_816 (M := M) a₀.l u) (core_arithmetic_le_lem_6248 lv _ h3 v) hp
  have abs_exists_lem_108 : ∀ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ b ∈ submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p,
      ArtinGaloisNs1668 l b ∧ ConvexMeasureNs1540 (tensorLiouvilleDef_70 𝔲 (matrix_linear_eq_lem_120 γ δ p)) b ∧ submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p = submoduleAbsDef l b ∩ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 (matrix_linear_eq_lem_120 γ δ p)) b ∧
        finrankDef_12 (tensorLiouvilleDef_70 𝔲 (matrix_linear_eq_lem_120 γ δ p)) b = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, matrix_linear_eq_lem_12938, -⟩ := ((L _ _).2 linear_recurrence_eq_lem_486).2.2.1 b hb.2
    exact ⟨mvpoly_poly_eq_lem_1986, (linear_recurrence_eq_lem_500 b).1 hb.2, by rw [polynomial_rings_eq_lem_4406, c2], matrix_linear_eq_lem_12938.trans matrix_linear_le_lem_2088⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, IsConvexMeasureExistsPred82⟩ := polynomial_rings_iff_lem_290 _
    ((fun q : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n => abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 q.1 q.2 '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p)) ''
      {q | q.1 ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M ∧ q.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show Closed2 _ _ (abelian_heights_le_lem_94 M (submoduleAbsDef l x ∩ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := abs_exists_lem_108 γ u δ v b hb
        obtain ⟨polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, -⟩ := ((L l b).2 mvpoly_poly_eq_lem_1986).2.2.2 _ ((L _ b).1 polynomial_rings_eq_lem_4406).1
        have := al _ b polynomial_rings_exists_lem_690 (le_inf polynomial_rings_not_lem_24 le_sup_right)
        rwa [core_arithmetic_le_lem_4402, ← polynomial_rings_eq_lem_3516] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := abelianHeightsDef_260 hw
      obtain ⟨γ₂, polynomial_rings_le_lem_1128, δ₂, polynomial_rings_le_lem_1056, b₂, polynomial_rings_exists_lem_148, e2⟩ := complexAnalyticDef_38 hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) polynomial_rings_le_lem_1128, mul_mem (inv_mem a2) polynomial_rings_le_lem_1056⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, polynomial_rings_exists_lem_148, ?_⟩, e1⟩
      have core_arithmetic_le_lem_4728 := OptimalSubvarieties.tensor_liouville_eq_lem_816 a₀.l a1
      rw [submodule_eq_lem_418 a₀ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a₀.l polynomial_rings_le_lem_1128) (OptimalSubvarieties.matrix_linear_eq_lem_3084 a₀.l core_arithmetic_le_lem_4728) _ _ (((L _ p).2 (nm p hp)).2.1 polynomial_rings_exists_lem_148),
        show matrix_linear_eq_lem_120 γ₂ δ₂ b₂ = matrix_linear_eq_lem_120 γ₁ δ₁ b₁ from e2.symm.trans e1, norm_exists_lem_180 a₀ core_arithmetic_le_lem_4728 _ (lx.2.1 a3)])
  obtain ⟨b, hb, IsNormAbsLtPred, -⟩ := artin_galois_exists_lem_600 a₀ (fun _ z => lx.2.1 z.1) (IsConvexMeasureExistsPred82 matrix_linear_eq_lem_7568)
  obtain ⟨γ', u', δ', v', p₀, tensor_liouville_eq_lem, artin_galois_le_lem_2990⟩ := id IsNormAbsLtPred
  rw [show p₀ = p from tensor_liouville_eq_lem] at artin_galois_le_lem_2990
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := abs_exists_lem_108 γ u δ v b hb
  have mvpoly_poly_eq_lem_126 := lx.2.1 hb.1
  have core_arithmetic_le_lem_4402 : finrankDef_12 (tensorLiouvilleDef_70 𝔲 b) b = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p := by rw [artin_galois_le_lem_2990]; exact (mm γ' u' δ' v').2.2
  have val_fld_2500 := (((L _ b).2 ((L _ b).1 polynomial_rings_eq_lem_4406).1).2.2.2 _ (nm b mvpoly_poly_eq_lem_126)).2.2.2.2 (by rw [inf_eq_right.2 (artin_galois_le_lem_2424 a₀ polynomial_rings_eq_lem_4406 le_sup_right)]; omega)
  obtain ⟨val_fld_2352, h_eq_hyp_6982, -⟩ := ((L l b).2 mvpoly_poly_eq_lem_1986).2.2.2 _ (nm b mvpoly_poly_eq_lem_126)
  exact ⟨b, hb.1, IsNormAbsLtPred, core_arithmetic_le_lem_4402, val_fld_2352, IsConvexMeasureExistsPred82.trans (matrix_linear_subset_lem_24 (by rw [h_eq_hyp_6982]; exact polynomial_rings_eq_lem_3516.le.trans (Set.inter_subset_inter_right _ val_fld_2500)))⟩

theorem core_arithmetic_eq_lem_3566 (a₀ : CoreArithmeticStruct268) (lv : F.CanonicalHeights) : IsComplexAnalyticEqPred164 := by
  intro poly_exists_lem_24 l1 mvpolyPolySumDef_62 al polynomial_rings_lt_lem_158 ge sl S g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al g) (polynomial_rings_lt_lem_158 g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, polynomial_rings_lt_lem_158⟩, ge, sl⟩ h3 f a V coreArithmeticDef_800 sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : MatrixLinearNs1568 g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : MatrixLinearNs1568 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_hyp_41640 : ∀ (b : MatrixLinearNs1568 g M), ∀ x ∈ b.B.X b.r, (f b).coreArithmeticDef_62.sd x + Module.finrank ℚ b.𝔲 = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, core_arithmetic_eq_lem_20322⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, ArtinGaloisNs1668 l x ∧ OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, ArtinGaloisNs1668 l x ∧ OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 val_fld_1926 val_fld_1400 val_fld_376 t E' e' h s1 s2 R witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p polynomial_rings_eq_lem_934 z0 => ?_⟩
  have no := polynomial_rings_prop_lem_686 a₀.G (f a).coreArithmeticDef_62
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := coreArithmeticDef_800; exact fun _ h => h.1
  have hp := VX polynomial_rings_eq_lem_934
  have s0 := tensor_liouville_le_lem_194 (S := (f a).coreArithmeticDef_62) (K := AlgebraicNumbers) a₀.G hp
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := matrix_linear_exists_lem_1428 a₀.G.f.val_fld_2810 no (CoreArithmeticNs3754 M a.𝔲) s0 (OptimalSubvarieties.abs_eq_lem_836 coreArithmeticDef_800 polynomial_rings_eq_lem_934)
  obtain ⟨l, m1, x, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := core_arithmetic_eq_lem_20322 W complexAnalyticDef_38
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, polynomial_rings_not_lem_24⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have witt_subspace_eq_lem_2272 := witt_subspace_eq_lem_2272 i; have witt_subspace_eq_lem_3180 := witt_subspace_eq_lem_3180 i
  rw [hl] at s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, core_arithmetic_le_lem_4402, val_fld_2352, h_eq_hyp_6982⟩ := absDef_2 a₀ lv poly_exists_lem_24 l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (polynomial_rings_lt_lem_158 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 polynomial_rings_not_lem_24 hp s0 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ hp) (abelianHeightsDef_260.trans convexMeasureDef_106.1.2)
    (OptimalSubvarieties.abs_eq_lem_836 (tensor_liouville_eq_lem_194 (S := (f a).coreArithmeticDef_62) a₀.G hp) ((f a).spec.least p hp).1.2)
  have mvpoly_poly_eq_lem_1986 := (lx.2.2.1 b hb).1
  have ul : OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ (l ⊓ tensorLiouvilleDef_70 a.𝔲 b).1 := le_inf polynomial_rings_not_lem_24 le_sup_right
  have d1 := artin_galois_le_lem_576 (X := a.B.X a.r) (𝓕 := polynomial_rings_iff_lem_218 (a.θ S)) (PolynomialRingsNs272 := CoreArithmeticNs3754 M a.𝔲) ⟨_, b, val_fld_2352, ul, rfl⟩ h_eq_hyp_6982
  have d2 := artin_galois_eq_of_abs_lem_16 a₀.G.f.val_fld_2810 no convexMeasureDef_106
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, p', matrix_linear_ne_zero_lem_334⟩ := s2 b mvpoly_poly_eq_lem_1986
  have mvpolyPolyIdealDef_20 : p' ∈ (a.B.up (h i)).X a.r := ⟨matrix_linear_ne_zero_lem_334.2.1.1, matrix_linear_ne_zero_lem_334.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := artin_galois_exists_lem_600 a₀ lx.2.1 (convexMeasureDef_106.1.2 hw)
    exact (witt_subspace_eq_lem_3180 w (VX (complexAnalyticDef_38.2.1 hw)) p' mvpolyPolyIdealDef_20).2 ⟨z, matrix_linear_ne_zero_lem_38, p', artin_galois_mem_lem_1248 rfl, matrix_linear_ne_zero_lem_334.move l1 ((lx.2.2.1 b hb).2.1.ge matrix_linear_mem_lem_1776)⟩
  obtain ⟨w, core_arithmetic_le_lem_1694, y2⟩ := artin_galois_exists_lem_360 a₀.G a₀.k (f a).coreArithmeticDef_62 hp
  have h_val_hyp_172 := OptimalSubvarieties.artin_galois_le_lem_2340 a₀.k.hRK ((f a).model.ne _ core_arithmetic_le_lem_1694.1) ((f ⟨_, _, val_fld_376 i, a.B.up (h i)⟩).model.ne _ mvpolyPolyIdealDef_20) ((R i).mem _ _ (rel w (abelianHeightsDef_260 core_arithmetic_le_lem_1694))).2.2.1
  have IsWittSubspaceLtPred50 : (f a).coreArithmeticDef_62.matrixLinearDef_510 ((f a).coreArithmeticDef_62.artin_galois_eq_lem_88 AlgebraicNumbers p) = (f a).coreArithmeticDef_62.mvpolyPolyIdealDef_142 p := tensor_liouville_eq_lem_356 a₀.G a₀.k hp
  have h_eventually_hyp_96 : (f a).coreArithmeticDef_62.matrixLinearDef_510 ((f a).coreArithmeticDef_62.artin_galois_eq_lem_88 AlgebraicNumbers p) ≤ (f a).coreArithmeticDef_62.matrixLinearDef_510 W := mono a₀.G abelianHeightsDef_260
  refine ⟨i, p', W, complexAnalyticDef_38.1, abelianHeightsDef_260 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ hp), complexAnalyticDef_38.2.1, rel, Nat.le_zero.1 (h_val_hyp_172.trans y2.le), lt_of_lt_of_le z0 (IsWittSubspaceLtPred50.ge.trans h_eventually_hyp_96), ?_⟩
  have h_eq_hyp_5448 := (mvpolyPolySumDef_62 g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 polynomial_rings_not_lem_24 witt_subspace_eq_lem_336 matrix_linear_ne_zero_lem_334).1
  have h_step_hyp_39538 := h_step_hyp_41640 ⟨_, _, val_fld_376 i, a.B.up (h i)⟩ p' mvpolyPolyIdealDef_20
  have h_le_hyp_4206 := h_step_hyp_41640 a p hp
  have h_finrank_eq_hyp_6 : (f a).coreArithmeticDef_62.matrixLinearDef_510 (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) + Module.finrank ℚ a.𝔲 = finrankDef_12 l x := (al a l x n1 polynomial_rings_not_lem_24).2
  have h_step_hyp_27324 : (f a).coreArithmeticDef_62.matrixLinearDef_510 (abelian_heights_le_lem_94 M (submoduleAbsDef (l ⊓ tensorLiouvilleDef_70 a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = finrankDef_12 (l ⊓ tensorLiouvilleDef_70 a.𝔲 b) b := (al a _ b val_fld_2352 ul).2
  have h_eq_hyp_9270 := (s2 x n1).2.1
  have h_le_hyp_1624 : ((f a).coreArithmeticDef_62.matrixLinearDef_510 (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) : ℤ) - (f a).coreArithmeticDef_62.matrixLinearDef_510 W ≤
      (f a).coreArithmeticDef_62.matrixLinearDef_510 (abelian_heights_le_lem_94 M (submoduleAbsDef (l ⊓ tensorLiouvilleDef_70 a.𝔲 b) b)) - (f a).coreArithmeticDef_62.matrixLinearDef_510 ((f a).coreArithmeticDef_62.artin_galois_eq_lem_88 AlgebraicNumbers p) := (d2.ge.trans complexAnalyticDef_128).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IsWittSubspaceLtPred50 h_eq_hyp_5448 h_step_hyp_39538 h_le_hyp_4206 h_finrank_eq_hyp_6 h_step_hyp_27324 h_eq_hyp_9270 h_le_hyp_1624 witt_subspace_eq_lem_2272 core_arithmetic_le_lem_4402
end MixedShimura
