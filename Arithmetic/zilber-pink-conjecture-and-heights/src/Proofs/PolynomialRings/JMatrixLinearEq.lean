import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.JConvexMeasureEq

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Matrix Metric MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142)
open OptimalSubvarieties (subsetEqualIndicator MatrixLinearNs1276 artin_galois_eq_zero_of_mvpoly_poly_lem_26)
open OptimalSubvarieties.N (artin_galois_subset_lem_16 witt_subspace_mem_lem_272 matrix_linear_eq_lem_3008 mvpoly_poly_eq_lem_74)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {κ κ' S : Type} (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (h3 : 3 ∣ M)
include a x₀ poly_exists_lem_24 l1 h3
omit poly_exists_lem_24 l1 h3
theorem _root_.WittSubspaceNs918.matrix_linear_eq_lem_4774 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (y₀ : CoreArithmeticStruct132) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (matrix_linear_eq_lem_1456 : IsCoreArithmeticExistsPred430) (matrix_linear_eq_lem_976 : IsCoreArithmeticExistsPred226) : WittSubspaceNs918.IsPolynomialRingsEqPred1028 inf_place_fld_8 := fun am poly_exists_lem_24 _ l1 core_arithmetic_le_lem_1308 mvpolyPolyDef_182 core_arithmetic_eq_lem_23704 al two ju cn => by
  have key : ∀ g, ArtinGaloisNs298.PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r 𝔲 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲), 3 ∣ M → ∀ (B : CoreArithmeticNs3622 g) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (al g)) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (core_arithmetic_eq_lem_23704 g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨mvpolyPolyDef_182, core_arithmetic_eq_lem_23704⟩, ju⟩ r 𝔲 D h3 B κ _ θ h_step_hyp_59978 hb => show (∀ V (ε : ℝ), Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ θ)) (coreArithmeticDef_62 M 𝔲 p) = k ∧
          OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 ∧ CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s)) → (∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (artin_galois_exists_lem_240 D.θ θ p) (artin_galois_exists_lem_240 D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 D.θ θ) (coreArithmeticDef_62 M 𝔲) V p) ∧ AbelianHeightsNs6 (B.X r) (artin_galois_exists_lem_240 D.θ θ) (coreArithmeticDef_62 M 𝔲) (CoreArithmeticNs2664 M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ConvexMeasureNs1340 PP (min c₀ c₁) (matrix_linear_eq_lem_120 γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.val_fld_1226 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => OptimalSubvarieties.N.polynomial_rings_prop_lem_1074 c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.val_fld_214 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_lem_23704 r 𝔲 D h3 B κ θ h_step_hyp_59978 hb
    have submoduleDef_184 := fun S Q => top (S := S) (Q := Q) a x₀ poly_exists_lem_24 l1 h3 hg D hb.model.ne M0 (mvpolyPolyDef_182 r 𝔲 D h3 B κ θ h_step_hyp_59978 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ h_step_hyp_59978 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((witt_subspace_eq_lem_336 ⊤).1 W).1 h).1) core_arithmetic_exists_lem_182 (ju r 𝔲 D h3 B κ θ h_step_hyp_59978 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := core_arithmetic_le_lem_4974 a l1 D.symm x₀ y₀ poly_exists_lem_24 two q
      refine (submoduleDef_184 _ _ (polynomial_rings_eq_of_abs_lem_16 a x₀ l1 D.symm q y₀ two (a.b.val_fld_5832 g r M _ _ hg) hb fun β _ δ ε hε => abs_exists_lem_314 a x₀ l1 sqrtNormIntegralDef c0 hε matrix_linear_eq_lem_1456 matrix_linear_eq_lem_976 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := hF p m
      exact (nb _ s hs p (artin_galois_subset_lem_16 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, Nat.cast_le.2 (Nat.le_floor v6), h_step_hyp_39770⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, combinatorics_graph_le_lem_2542 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (submoduleDef_184 _ _ (polynomial_rings_exists_of_abs_lem_2 a l1 D.symm fun β _ δ ε hε => matrix_linear_prop_lem_2426 c0 hε matrix_linear_eq_lem_1456 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, matrix_linear_le_lem_1238⟩ := hF p m
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := core_arithmetic_prop_lem_1610 a l1 D.symm (artin_galois_subset_lem_16 hV v) u
    rw [coreArithmeticDef_62, ← matrix_linear_ne_zero_lem_38] at matrix_linear_le_lem_1238
    obtain ⟨γ₀, g1, δ₀, g2, w, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := matrix_linear_le_lem_1238.le (artin_galois_mem_lem_1248 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z matrix_linear_mem_lem_1776).1).1).1)
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w coreArithmeticDef_2204
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((poly_exists_lem_24 g r B).1 γ₀ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l g1) δ₀ (core_arithmetic_le_lem_6248 x₀.lv _ h3 g2)) ((poly_exists_lem_24 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := t' l'
    obtain ⟨matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, -⟩ := t2 w abelianHeightsDef_260
    rw [← show z = matrix_linear_eq_lem_120 γ₀ δ₀ w from artin_galois_eq_lem_10278] at matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684
    obtain ⟨-, t8, t9, -⟩ := matrix_linear_lt_lem_352 z matrix_linear_eq_lem_12402
    refine ⟨l'', t8 (matrix_linear_prop_lem_1706 ((((L _ _).1 v2).2 w).1 coreArithmeticDef_2204)), combinatorics_graph_le_lem_2542 (matrix_linear_le_lem_2088 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (convex_measure_eq_lem_120 a x₀ poly_exists_lem_24 l1 h3 sqrtNormIntegralDef core_arithmetic_le_lem_1308 D.symm matrix_linear_eq_lem_12402 (matrix_linear_eq_lem_1684.ge.trans ?_))).trans (artin_galois_mem_lem_78 poly_exists_lem_24 l1 D.symm i d matrix_linear_mem_lem_1776).2.1.le)⟩
    rintro _ ⟨o, matrix_linear_le_lem_2040, rfl⟩
    exact matrix_linear_le_lem_1238.ge ⟨γ₀, g1, δ₀, g2, o, complexAnalyticDef_38.le matrix_linear_le_lem_2040, rfl⟩
  exact ⟨fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end MixedShimura.J
end
