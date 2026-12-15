import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearNs192ProdEq50
import Proofs.PolynomialRings.MatrixLinearNs192ProdEq394
import Proofs.PolynomialRings.MatrixLinearNs192LogCardSum

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] OptimalSubvarieties.co CoreArithmeticNs1418.E
theorem polynomial_rings_exists_lem_382 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (tac_step_4 : CoreArithmeticNs2920) (p1 : CurveReduction.PolynomialRingsNs244) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (bl' : MatrixLinearStruct158) (up : TensorLiouvilleNs96) (al : IsPolynomialRingsLePred130)
    (low : IsMatrixLinearLePred112) : PolynomialRingsNs954 := by
  intro g r j M M' e R ω V L cont_eq_lem_72 L' h_step_hyp_24636 val_iff_lem_160 h_le_hyp_9428 hj a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 eq a7 sV IsMvpolyPolyDerivEqPred2 abelianHeightsDef_16
  classical
  have hM := L'.good.polynomial_rings_prop_lem_952.1
  obtain ⟨⟨𝒯, mvpolyPolyDef_182⟩, -⟩ := b.val_fld_2890 g r M _ _ L.good
  obtain ⟨⟨h_step_hyp_55604, h_step_hyp_27220⟩, -⟩ := b.val_fld_2890 (g * j) (r * j) M' _ _ (h_step_hyp_24636 j le_rfl).good
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM val_iff_lem_160
  obtain ⟨normDef_18, c₀, I, ind, hf⟩ := matrix_linear_eq_of_mvpoly_poly_lem G mvpolyPolyDef_182 sV IsMvpolyPolyDerivEqPred2
  choose f f1 f2 linear_recurrence_eq_lem_228 using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := mvpoly_poly_tot_deg_mem_lem (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).core_arithmetic_prop_lem_12 fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 sV.1
  have ex : ∃ n, ∃ 𝔩 τ, ArtinGaloisNs1668 𝔩 τ ∧ V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 τ) ∧ finrankDef_12 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.val_fld_3830 g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.matrix_linear_prop_lem_2132 l, fun y hy => artin_galois_mem_lem_1248 _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.val_fld_1230 _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -, -, core_arithmetic_le_of_matrix_zmod_lem⟩ := tensor_liouville_exists_lem_94 s
  obtain ⟨A1, A2, MatrixLinearNs2338, MatrixLinearNs224, PolynomialRingsNs1828⟩ := norm_le_lem h_le_hyp_9428 (μ := core_arithmetic_le_lem_90 (Fintype.card (tensorLiouvilleDef_74 g r M)) e) (by omega) a1 (normDef_18.trans polynomial_rings_le_lem_1128) polynomial_rings_le_lem_1056 a2 a3
  obtain ⟨matrixLinearDef_836, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := abelianHeightsDef_16 (core_arithmetic_le_lem_90 (Fintype.card (tensorLiouvilleDef_74 g r M)) e + j * matrixLinearDef_510 M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have h_eq_hyp_3246 := h_le_hyp_9428.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (core_arithmetic_le_lem_4468 i ω)
  have WittSubspaceNs1172 := matrix_linear_le_lem_1332 (h_eq_hyp_3246.E 1) (u 1 polynomial_rings_le_lem_1128)
  have SchemesCurvesNs650 := matrix_linear_le_lem_1332 (h_eq_hyp_3246.E 1) (u 1 polynomial_rings_exists_lem_148)
  obtain ⟨C1, ArtinGaloisNs674, MatrixLinearNs1582⟩ := matrix_linear_le_lem_2276 ((h_eq_hyp_3246.E 1).E 1) ((u 1 a1).trans (core_arithmetic_le_lem_4468 1 _)) ((u 1 (normDef_18.trans polynomial_rings_le_lem_1128)).trans (core_arithmetic_le_lem_4468 1 _))
    ((u 1 polynomial_rings_le_lem_1056).trans (core_arithmetic_le_lem_4468 1 _))
  have sumDef_606 : E 1 R ≤ E 1 (E 1 (E 1 ω)) := CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 ((u 1 le_rfl).trans (core_arithmetic_le_lem_4468 1 _))
  have coreArithmeticDef_800 := ArtinGaloisNs298.A.tensor_liouville_le_lem_94 (ArtinGaloisNs298.A.card_prop_lem_8 fx mvpolyPolyDef_182 sV (ω := ω + 2) (by omega) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono IsMvpolyPolyDerivEqPred2 (by omega)))
    (matrix_linear_le_lem_1332 h_eq_hyp_3246 (polynomial_rings_le_lem_1128.trans a7)).1
  choose! Φ h_mvpoly_poly_hyp_26 h_mem_hyp_3796 using fun W (h : W ∈ matrix_linear_mem_lem_1776.toFinset.filter fun W => polynomial_rings_prop_lem_664 M' W + matrixLinearDef_510 M' W < (j * finrankDef_12 𝔩 τ₀ : ℕ)) =>
    have o := matrix_linear_mem_lem_1776.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim tac_step_4 G.f.val_fld_3554 p1 (((h_eq_hyp_3246.E 1).E 1).E 1) hM coreArithmeticDef_2492 (eq.mono ((core_arithmetic_le_lem_4468 1 R).trans sumDef_606)) (A1.trans sumDef_606) hπ hι (c₀ := c₀) (I := I) coreArithmeticDef_800
      (ArtinGaloisNs298.A.tensor_liouville_le_lem_94 (ArtinGaloisNs298.A.card_prop_lem_8 fx h_step_hyp_27220 o.1 (ω := ω + 2) (by omega) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (matrix_linear_mem_lem_616 W o) (by omega)))
        (matrix_linear_le_lem_1332 h_eq_hyp_3246 (polynomial_rings_exists_lem_148.trans a7)).1) WittSubspaceNs1172.2.1 WittSubspaceNs1172.2.2 SchemesCurvesNs650.2.2 C1 ArtinGaloisNs674 MatrixLinearNs1582 K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L cont_eq_lem_72 L' h_step_hyp_24636 val_iff_lem_160 sV linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_500 (polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem) hs)
        (fun h_step_hyp_27536 τ x y => convexMeasureDef_106.le.trans (Nat.find_min' ex ⟨h_step_hyp_27536, τ, x, y, rfl⟩)) hp hi
      have core_arithmetic_le_lem_5742 := matrix_linear_le_lem_1994 G l (h_step_hyp_24636 j le_rfl) (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 o.1.1) hW
      have core_arithmetic_le_lem_5916 := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14⟩ := mvpoly_poly_tot_deg_mem_lem _ h_mvpoly_poly_hyp_26
  have D1 := polynomialRingsDef_480 ((((h_eq_hyp_3246.E 1).E 1).E 1).E 2) (core_arithmetic_le_lem_4468 2 _) (c := (matrix_linear_mem_lem_1776.toFinset.filter
      fun W => polynomial_rings_prop_lem_664 M' W + matrixLinearDef_510 M' W < (j * finrankDef_12 𝔩 τ₀ : ℕ)).card) (by
      rw [abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ matrix_linear_mem_lem_1776).ge).trans matrix_linear_ne_zero_lem_38).trans (core_arithmetic_le_lem_4468 _ _))
    (n := Fintype.card (tensorLiouvilleDef_74 g r M)) (by rw [abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444]; exact u _ polynomial_rings_le_lem_1128) (e := e) (by rw [abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444, abs_le_lem_1444]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at polynomial_rings_eq_lem_7434 D1
  by_contra hn
  obtain ⟨p, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := log_card_sum_le_lem G l k b bl' al L L' h_step_hyp_24636 hι n1 polynomial_rings_not_lem_24 K (y := fun T i => F.linear_recurrence_le_lem (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.linear_recurrence_le_lem (co M) c₀ T (I i)) ≠ 0)
    (fun φ core_arithmetic_le_lem_1694 y2 => by
      obtain ⟨h_val_hyp_172, IsWittSubspaceLtPred50⟩ := mvpoly_poly_tot_deg_mem_lem (d := Fintype.card (tensorLiouvilleDef_74 g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨core_arithmetic_le_lem_1694.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at h_val_hyp_172 IsWittSubspaceLtPred50
      obtain ⟨Θ, t1, t2⟩ := (h_val_hyp_172.core_arithmetic_prop_lem_12 fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, h_eventually_hyp_96, h_eq_hyp_5448, h_step_hyp_39538⟩ := ind _ _ h_val_hyp_172 IsWittSubspaceLtPred50
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, h_eventually_hyp_96, fun z => h_step_hyp_39538 ((t2 _).1 z h_eq_hyp_5448)⟩, fun W abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 T' complexAnalyticDef_66 =>
        by_contra fun z => hc ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, Θ, _, t1, ⟨T', complexAnalyticDef_66, z⟩, fun T z => ?_⟩⟩
      obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨witt_subspace_eq_lem_336, left_ne_zero_of_mul core_arithmetic_exists_lem_182⟩, right_ne_zero_of_mul core_arithmetic_exists_lem_182⟩) j le_rfl _ polynomial_rings_eq_lem_7434 norm_abs_exists_lem_14
  have witt_subspace_eq_lem_2366 := matrix_linear_eq_of_matrix_lem_4 tac_step_4 G.f.val_fld_3554 p1 (h_le_hyp_9428.E 1) hM coreArithmeticDef_2492 (eq.mono (core_arithmetic_le_lem_4468 1 R)) A1 hπ hι (al.1 g r M M' L L' val_iff_lem_160) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ normDef_18))) _) A2 MatrixLinearNs2338 MatrixLinearNs224 PolynomialRingsNs1828
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨linear_recurrence_eq_lem_228 c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [abs_le_lem_1444] at witt_subspace_eq_lem_2366
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := InjSurjStruct G k b (h_step_hyp_24636 j le_rfl) K matrixLinearDef_836 witt_subspace_eq_lem_2366
  have complexAnalyticDef_66 := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have h_le_hyp_11112 : W ∈ matrix_linear_mem_lem_1776.toFinset.filter fun W => polynomial_rings_prop_lem_664 M' W + matrixLinearDef_510 M' W < (j * finrankDef_12 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨matrix_linear_mem_lem_1776.mem_toFinset.2 abelianHeightsDef_260, by
      rw [Nat.mul_succ] at core_arithmetic_le_lem_5916
      generalize j * matrixLinearDef_510 M V = a at *
      generalize j * finrankDef_12 𝔩 τ₀ = c at *
      omega⟩
  exact core_arithmetic_le_lem_5742 (Finset.prod_eq_zero h_le_hyp_11112 (h_mem_hyp_3796 W h_le_hyp_11112 p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) complexAnalyticDef_38))
end OptimalSubvarieties.MatrixLinearNs192
