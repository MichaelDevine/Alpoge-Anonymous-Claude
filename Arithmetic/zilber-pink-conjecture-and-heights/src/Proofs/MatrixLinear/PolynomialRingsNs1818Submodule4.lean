import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.MixedShimuraMatrixLinearMem
import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4
import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs1818
open PureShimura PureShimura.L Matrix Module MixedShimura OptimalSubvarieties MatrixLinearNs2372 OptimalSubvarieties.ArtinGaloisNs1838
open CoreArithmeticNs1418 (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem submodule_prop_lem_4 {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : MatrixLinearNs1724 𝔫.toSubmodule X) (h' : MatrixLinearNs1724 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    MatrixLinearNs1724 (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', polynomial_rings_eq_lem_4406, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n polynomial_rings_eq_lem_4406) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n mvpoly_poly_eq_lem_1986) a' a2)) (𝔨.lie_mem mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, MatrixLinearNs1146.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, MatrixLinearNs1146.mono k.2 (Nat.le_add_left _ _)⟩
theorem matrix_linear_eq_lem_1770 (a : CoreArithmeticStruct268) (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs2372.MatrixLinearNs992) (matrix_linear_mem_lem_1776 : MatrixLinearNs2372.ArtinGaloisNs46) (matrix_linear_mem_lem_616 : MatrixLinearNs2372.MatrixLinearNs2454) {F : ℕ → ℕ} (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 F) : IsCoreArithmeticExistsPred88 F := by
  rintro g r N hB hg 𝔮 𝔫 val_fld_1926 𝔲 val_fld_1400 T T' IsMatrixSumEqPred2 h_step_hyp_55838 s u artin_galois_le_lem_2152 n w h_step_hyp_59112 tac_step_4 sz ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩
  replace hB : CoreArithmeticNs1418.ContainsSpecialLinear N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := MatrixLinearNs1698.core_arithmetic_eq_lem_6244 g N hB (by omega)
  obtain ⟨d1, -, -, -, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ : MatrixLinearNs1998 g r (E 10 N) := submodule_matrix_card_lt_lem hB (by omega) (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) _)
  obtain ⟨f, pf, hN⟩ := submodule_le_of_card_lem sqrtNormIntegralDef a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_5166 a.l.val_fld_1450 a.l.val_fld_4914 g r _ d1 (matrix_linear_exists_lem_1030 l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 a.l.val_fld_5166
    a.l.val_fld_3830 a.l.val_fld_1450 a.l.val_fld_4914 g r c0 _ (hB.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 (by omega)) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 (by omega)) c1 (E 10 N) (CoreArithmeticNs1418.abs_le_lem_1444 9 1 N).le)
  obtain ⟨fn, suppCoeffSumDef_2, hn⟩ := submodule_matrix_exists_of_card_lem (artinGaloisDef_1040 (g + r)) _ combinatorics_graph_eq_lem_3330 matrix_eq_zero_lem_198
  have K := card_eq_lem_484 _ _ matrix_eq_zero_lem_198
  have b := (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB ((CoreArithmeticNs226.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (suppCoeffSumDef_2.comp pf))))).val (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 10 N))).mono).trans
    ((core_arithmetic_le_lem_6708 (by omega) (by omega)).trans ((core_arithmetic_le_lem_4240 (m := 1) (by omega) N).trans (matrixLinearDef_1292.le N)))
  have MatrixLinearNs2856 := a.l.val_fld_546 g r
  have MatrixLinearNs992 := (a.l.val_fld_3830 g r).2.2
  obtain ⟨n', abelianHeightsDef_260, complexAnalyticDef_38⟩ := (MatrixLinearNs2856 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.val_fld_1226 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := matrix_linear_eq_lem_3084 a.l i
  have back : ∀ 𝔩, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T' → MatrixLinearNs466 𝔩 N → ∃ h_step_hyp_4844 : Lie (g + r), MatrixLinearNs1724 h_step_hyp_4844.toSubmodule (f N) ∧ ∃ h_step_hyp_36778, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ⁻¹.1) h_step_hyp_4844 h_step_hyp_36778 ∧ OptimalSubvarieties.ArtinGaloisNs1668 h_step_hyp_4844 (MatrixLinearNs2372.arithmeticAction γ.1 T') ∧
      OptimalSubvarieties.submoduleAbsDef h_step_hyp_4844 (MatrixLinearNs2372.arithmeticAction γ.1 T') = MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔩 T' ∧ ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔩 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_4844 := fun 𝔩 h z => by
    obtain ⟨h_step_hyp_27536, c1⟩ := matrix_linear_exists_lem_996 a.G γ 𝔩
    obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_dvd_lem_14 a.G a.l i c1
    obtain ⟨h_step_hyp_4844, m, -, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := (hN _ _ _ hr (t1 _ z) ((matrix_linear_le_lem_2088 T' w.1).1 h)).2
    exact ⟨h_step_hyp_4844, m, _, (matrix_linear_exists_lem_996 a.G γ⁻¹ h_step_hyp_4844).choose_spec, x1, core_arithmetic_le_lem_5742.trans (matrix_linear_le_lem_2088 T' w.1).2.2.1.symm, fun 𝔲 e => core_arithmetic_le_lem_5916 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_step_hyp_8878, m1, -, -, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := back 𝔫 n' sz
  obtain ⟨h_step_hyp_8440, log_sum_prod_exists_lem, -, -, core_arithmetic_le_lem_1694, y2, -⟩ := back 𝔨 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844
  have u1 : subsetEqualIndicator g val_fld_1400 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (MatrixLinearNs992 T n.1).2.2.2.2.2 𝔲 IsMatrixSumEqPred2 |>.1
  have am' := am.artin_galois_iff_lem_678.1 (tac_step_4 w)
  have matrix_linear_mem_lem_2754 := ((MatrixLinearNs2856 _ T (am.matrix_linear_prop_lem_2132 a.l)).2.1 T' (tac_step_4 w)).2.1
  have km : OptimalSubvarieties.submoduleAbsDef 𝔨 T' ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T' := linear_recurrence_eq_lem_500.trans (by
    rw [tensorLiouvilleDef_70, sup_comm]
    exact matrix_linear_subset_lem_40 a ((MatrixLinearNs992 T' w.1).2.2.2.2.2 val_fld_1400 h_step_hyp_55838).2.1 ((MatrixLinearNs992 T' w.1).1.matrix_linear_prop_lem_2132 a.l) (artin_galois_le_lem_684 a.l val_fld_1400 (MatrixLinearNs992 T' w.1).1.2.1) (am'.matrix_linear_prop_lem_2132 a.l)
      ((submodule_exists_lem_20 u1 _).trans (by rw [abelianHeightsDef_260, matrix_linear_mem_lem_2754]; exact tac_step_4)) (submodule_exists_lem_20 (am'.matrix_linear_le_lem_1848 a.l) _))
  have matrix_eq_lem_630 : OptimalSubvarieties.ArtinGaloisNs1668 (h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer) (MatrixLinearNs2372.arithmeticAction γ.1 T') ∧ OptimalSubvarieties.submoduleAbsDef h_step_hyp_8440 (MatrixLinearNs2372.arithmeticAction γ.1 T') ⊆ OptimalSubvarieties.submoduleAbsDef (h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer) (MatrixLinearNs2372.arithmeticAction γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
    have ap := (p2 _ x1.1).1.tensor_liouville_le_lem_206 a.l x1
    obtain ⟨e1, e2, -⟩ := (MatrixLinearNs2856 h_step_hyp_8440 _ core_arithmetic_le_lem_1694).2.2.2.1 _ (ap.matrix_linear_prop_lem_2132 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_step_hyp_8440 ≤ 𝔭 from fun A h => (p1 A).2 (core_arithmetic_le_lem_1694.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono linear_recurrence_eq_lem_500).trans (((matrix_linear_dvd_lem_14 a.G a.l i (tensor_liouville_prop_lem_220 a.G a.l i val_fld_1400 w.1)).2.2 T' w.1).2.2.1.le.trans (submodule_exists_lem_20 (sup_le (ap.matrix_linear_le_lem_1848 a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (core_arithmetic_le_lem_5916 _ u1 h))) ((core_arithmetic_le_lem_5916 _ u1).trans h_step_hyp_8878.le_normalizer)
  have deriv_norm_integral_le_lem := (((MatrixLinearNs2856 h_step_hyp_8878 _ x1).2.2.2.1 _ matrix_eq_lem_630.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := matrix_linear_exists_lem_996 a.G γ⁻¹ (h_step_hyp_8878 ⊔ h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer)
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_dvd_lem_14 a.G a.l i' c1
  obtain ⟨matrix_linear_lt_lem_352, -, matrix_linear_eq_lem_12402, -⟩ := matrix_linear_le_lem_2088 _ x1.1
  rw [matrix_linear_eq_lem_4446 a.G a.l i w.1] at matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402
  have up : ∀ 𝔩, MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef 𝔩 T' ⊆ OptimalSubvarieties.submoduleAbsDef (h_step_hyp_8878 ⊔ h_step_hyp_8440 ⊓ h_step_hyp_8878.normalizer) (MatrixLinearNs2372.arithmeticAction γ.1 T') → OptimalSubvarieties.submoduleAbsDef 𝔩 T' ⊆ OptimalSubvarieties.submoduleAbsDef 𝔪 T' :=
    fun 𝔩 h Z z => matrix_linear_eq_lem_12402.le ⟨_, h ⟨Z, z, rfl⟩, matrix_linear_eq_lem_4446 a.G a.l i z.1⟩
  have s1 := up 𝔫 (core_arithmetic_le_lem_5742.ge.trans (submodule_exists_lem_20 le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (matrix_eq_lem_630.2.trans (submodule_exists_lem_20 le_sup_right _)))
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := (MatrixLinearNs2856 𝔪 T' (matrix_linear_lt_lem_352 deriv_norm_integral_le_lem)).2.1 T (s1 (abelianHeightsDef_260.ge (matrix_linear_mem_lem_1500 _ n.1)))
  refine ⟨𝔪, witt_subspace_eq_lem_336, t2 _ ((core_arithmetic_le_lem_5916 _ u).trans le_sup_left), ?_, not_le.1 fun le => linear_recurrence_eq_lem_320 ?_, convex_measure_eventually_lem_94 (t1 _ (submodule_matrix_eq_lem_22
    (submodule_prop_lem_4 m1 (matrix_linear_eq_lem_2854 ((matrix_linear_eq_lem_7846 log_sum_prod_exists_lem).convex_measure_prop_lem_8 (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨h_submodule_hyp_14, c2⟩ := matrix_linear_exists_lem_996 a.G γ (tensorLiouvilleDef_70 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (matrix_linear_dvd_lem_14 a.G a.l i c2).2.2 T' w.1
    have := matrix_linear_subset_lem_40 a x1 matrix_eq_lem_630.1 inf_le_right (r1 (am'.matrix_linear_prop_lem_2132 a.l)) (by rw [core_arithmetic_le_lem_5742, ← r2, abelianHeightsDef_260, matrix_linear_mem_lem_2754]; exact Set.image_mono tac_step_4)
      ((submodule_exists_lem_20 inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [core_arithmetic_exists_lem_182, ← matrix_linear_mem_lem_2754, ← matrix_linear_eq_lem_12402]
    rintro _ ⟨Z, matrix_linear_mem_lem_1776, rfl⟩
    obtain ⟨Z', matrix_linear_ne_zero_lem_38, rfl⟩ := r2.ge (this matrix_linear_mem_lem_1776)
    rwa [matrix_linear_eq_lem_4446 a.G a.l i matrix_linear_ne_zero_lem_38.1]
  · have e1 := tensor_liouville_le_lem_246 a.l n' (matrix_linear_lt_lem_352 deriv_norm_integral_le_lem) s1
    have e2 := ((MatrixLinearNs2856 𝔪 T' (matrix_linear_lt_lem_352 deriv_norm_integral_le_lem)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.val_fld_3704 g r _ _ _ 𝔲 val_fld_1400 T T' s u artin_galois_le_lem_2152 w h_step_hyp_59112).2.2]
    exact Set.subset_inter ((s2.trans e2).trans abelianHeightsDef_260.le) (linear_recurrence_eq_lem_500.trans (submodule_exists_lem_20 (sup_le (h_step_hyp_59112.matrix_linear_le_lem_1848 a.l) (s.le.2.2.2.trans inf_le_left)) _))

end MixedShimuraBounds.PolynomialRingsNs1818
