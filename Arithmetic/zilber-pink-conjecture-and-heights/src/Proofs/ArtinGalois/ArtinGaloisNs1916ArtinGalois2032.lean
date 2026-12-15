import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.AbelianHeights.LAbelianHeightsExists
import Proofs.ArtinGalois.ArtinGaloisNs1916FinrankExists6
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht artin_galois_iff_lem_850 matrix_linear_eq_lem_8806 combinatorics_graph_mem_lem_360)
open PureShimuraBounds (PolynomialRingsNs410 A ContainsSpecialLinear IsCombinatoricsGraphLePred60)
open OptimalSubvarieties (CoreArithmeticNs3538)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : CoreArithmeticNs3622 g}

theorem artin_galois_prop_lem_2032 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : ArtinGaloisNs298.ArtinGaloisNs1916 (IsMvpolyPolyCoeffNeZeroPred fun i : κ × κ' => x i.1 * x' i.2) d t) : ArtinGaloisNs298.ArtinGaloisNs1916 (IsMvpolyPolyCoeffNeZeroPred x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem artin_galois_prop_lem_3110 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (S : WittSubspaceNs1120) (hu : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (CombinatoricsGraphNs618 : T ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) p.1)
    (sz : OptimalSubvarieties.MatrixLinearNs466 (OptimalSubvarieties.subsetEqualIndicator g 𝔲 ⊔ combinatorics_graph_mem_lem_360 ⊥ T) N) (polynomial_rings_not_lem_24 : B.E.IsMatrixLinearExistsPred94 (B.E.matrixLinearDef_428 (B.IsMatrixLinearLePred p)) N₁) : CoreArithmeticNs2664 M (coreArithmeticDef_62 M 𝔲 p) (N + N₁) := by
  have e1 : B.IsMatrixLinearLePred (T, p.2) = B.IsMatrixLinearLePred p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.val_fld_3830 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le CombinatoricsGraphNs618
    exact congrArg (fun τ => MatrixLinearNs806.card_abs_prod_le_lem B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred])
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (((WittSubspaceNs26.matrix_linear_eq_lem_5996 b.lv b.core_arithmetic_le_lem_6338 b.val_fld_3436 b.complex_analytic_eq_lem_634 b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.ConvexMeasureSitesNs.polynomial_rings_eq_lem_3516 (S.C B.E)) rfl).2 _ (finrank_exists_lem_6 pm)).2.2 _).1 polynomial_rings_not_lem_24
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_subset_lem_40 a.l hu pm.1 CombinatoricsGraphNs618 (OptimalSubvarieties.MatrixLinearNs1842.matrix_linear_le_lem_1318 a.l OptimalSubvarieties.MatrixLinearNs1842.submodule_mem_lem_300 CombinatoricsGraphNs618.1).1 le_rfl
  have complexAnalyticDef_128 := ((b.val_fld_3436 _ _ _ (ArtinGaloisNs2422.matrix_linear_exists_lem_634 (b.core_arithmetic_le_lem_6338 _ _ _ (ArtinGaloisNs2422.matrix_linear_exists_lem_634 u1)).2.2.2.2.1)).2.1 U (ArtinGaloisNs2422.matrix_linear_exists_lem_634 u1)
    fun y m => ⟨m.1, ArtinGaloisNs2422.submodule_iff_lem_134 (sInf_le u1.2) m.2⟩).2 core_arithmetic_eq_lem_20322.le
  refine ⟨(_, U), (T, p.2), ⟨abelianHeightsDef_260, e1 ▸ u1⟩, ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 sz (by omega), N₁, by omega, wittMvpolyPolyDef_84⟩, ?_⟩
  simp only [coreArithmeticDef_62, submoduleAbsDef, tensorLiouvilleDef_70, complexAnalyticDef_38, complexAnalyticDef_128, e1]
theorem finrank_exists_lem_14 (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) {R : ℕ} (b : ContainsSpecialLinear R) (k : AlgClosureLoc10) [NumberField k] : ∃ (K : AlgClosureLoc10) (_ : NumberField K), k ≤ K ∧
    (∀ z, PolynomialRingsNs410 R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, IsPolynomialRingsIffPred36, complexAnalyticDef_58, -, mvpoly_poly_tot_deg_le_lem_236⟩ := fl R {z | PolynomialRingsNs410 R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z}) :=
    complexAnalyticDef_58 ▸ IntermediateField.adjoin.finiteDimensional IsPolynomialRingsIffPred36.tower_top
  haveI := OptimalSubvarieties.MatrixLinearNs1698.sum_exists_of_lin_indep_lem (IntermediateField.adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z})
  exact ⟨k ⊔ _, OptimalSubvarieties.MatrixLinearNs1698.sum_exists_of_lin_indep_lem _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ mvpoly_poly_tot_deg_le_lem_236.1)⟩
theorem artin_galois_le_lem_1926 {b c e : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((CoreArithmeticNs3538.polynomial_rings_eq_lem_6.pow e).add ((CoreArithmeticNs3538.const b).mul ((CoreArithmeticNs3538.polynomial_rings_eq_lem_6.mul (CoreArithmeticNs3538.const c)).pow b))).core_arithmetic_eq_zero_lem_8 (by
    repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418)

theorem finrank_exists_lem_56 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (X : OptimalSubvarieties.MatrixLinearNs748.Ext) (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (lc : ArtinGaloisNs298.L.IsFinrankExistsPred138) : MixedShimuraBounds.CoreArithmeticNs3820 MixedShimuraBounds.IsCoreArithmeticExistsPred296 MixedShimuraBounds.IsAbelianHeightsLePred10 := by
  intro F S polynomialRingsDef_452 mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have matrixLinearDef_1292 := polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712
  have h_le_hyp_9428 : 65536 ≤ R := h.2.1.1
  have polynomial_rings_eq_lem_4016 : ContainsSpecialLinear (F R) := h_le_hyp_9428.trans (MixedShimuraBounds.core_arithmetic_le_lem_4074 matrixLinearDef_1292 R).le
  have core_arithmetic_le_lem_1308 : PureShimuraBounds.ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have polynomial_rings_not_lem_24 := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, CombinatoricsGraphNs618, sz⟩ := ArtinGaloisNs298.L.abelian_heights_le_lem_768 a.G a.l a.b X a.h0 artinGaloisDef_1108 lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (artin_galois_prop_lem_2032 polynomial_rings_not_lem_24 ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := finrank_exists_lem_14 fl polynomial_rings_eq_lem_4016 k
  obtain ⟨h1, h2⟩ := artin_galois_prop_lem_2106 n1 polynomial_rings_not_lem_24 (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := polynomialRingsDef_452.artinGaloisDef_132 _ _ 3 R h.2.2.2.1 (polynomialRingsDef_452.core_arithmetic_le_lem_4224 _) core_arithmetic_le_lem_1308 _ _ (finrank_exists_lem_6 pm) (matrix_linear_eq_zero_lem_1686 K fun j => artin_galois_mem_lem_684 a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, IsMvpolyPolyCoeffNeZeroPred v i ∈ k) → ConvexMeasureNs1122 (fun i => σ (v i)) v := fun n u =>
      artin_galois_iff_lem_850 (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (linear_recurrence_eq_lem_486 (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (linear_recurrence_eq_lem_500 z u)) p p ⟨pm, pm, matrix_linear_eq_lem_7910 σ (q n1 h1) (q polynomial_rings_not_lem_24 h2)⟩
    exact (congrFun (matrix_linear_eq_lem_8806 (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (linear_recurrence_eq_lem_500 _ (polynomialRingsDef_452.nm.nm _ 3 R h.2.2.2.1 core_arithmetic_le_lem_1308).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, artin_galois_prop_lem_3110 a b S i.𝒟.symm pm CombinatoricsGraphNs618 sz c2⟩
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := artin_galois_le_lem_1926 polynomial_rings_eq_lem_4016 ((MixedShimuraBounds.core_arithmetic_le_lem_6708 (k := 45) (by omega) (by omega)).trans
    ((MixedShimuraBounds.core_arithmetic_le_lem_4240 (m := 1) (n := 9) (by omega) R).trans (matrixLinearDef_1292.le R))) le_rfl
  have t0 : 0 ≤ t := (OptimalSubvarieties.MatrixLinearNs1842.log_height_le_lem_88 y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have matrix_linear_eq_lem_12938 : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear_recurrence_eq_lem_320.trans (Nat.mul_le_mul_right _ hd)) _))
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (matrix_linear_eq_lem_12938.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((log_sum_prod_exists_lem _ core_arithmetic_le_lem_5742).2.trans (pow_le_pow_right₀ (one_le_two.trans core_arithmetic_le_lem_5742) (m1.trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_4370 matrixLinearDef_1292 (by decide)))))
end MixedShimura.ArtinGaloisNs1916
