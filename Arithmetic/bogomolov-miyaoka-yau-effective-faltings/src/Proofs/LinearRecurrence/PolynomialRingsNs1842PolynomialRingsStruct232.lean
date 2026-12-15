import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe

namespace Arithmetic2.PolynomialRingsNs1842
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties

structure PolynomialRingsStruct232 : Prop where
  sizes : DivisorialModels.ConvexMeasureNs2232
  val_fld_3950 : DivisorialModels.PolynomialRingsNs1742
  fraction : DivisorialModels.PolynomialRingsNs76
  coreArithmeticDef_992 : DivisorialModels.WittSubspaceNs1140
  descend : DivisorialModels.PolynomialRingsNs920
  val_fld_1906 : DivisorialModels.PolynomialRingsNs1984
  discr_log_prime_le_lem : DivisorialModels.ArtinGaloisCoreNs2
  val_fld_3738 : DivisorialModels.PolynomialRingsNs1184
  val_fld_5574 : DivisorialModels.MatrixLinearNs2156
  prop_fld_1896 : PolynomialRingsNs858.PolynomialRingsStruct314 fun _ _ _ _ => True
  val_fld_6606 : CoreArithmeticNs2554.IsMvpolyPolyEqPred96
  base : CoreArithmeticNs2554.PolynomialRingsNs346
  closure : CoreArithmeticNs144.ArtinGaloisStruct676
  card_le_lem_860 : WittSubspaceNs188
  count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2
  trdeg : SchemesCurvesStruct278
  basis : SchemesCurvesStruct112
  evaluation : MatrixDetInjStruct2
  basic : PolynomialRingsNs10.PolynomialRingsNs930
  monic : PolynomialRingsNs10.IsMvpolyPolyExistsPred262
  charpoly : PolynomialRingsNs10.MvpolyPolyMatrixStruct34
  val_fld_6030 : PolynomialRingsNs10.LinearRecurrenceNs88
  val_fld_1946 : PolynomialRingsNs10.PolynomialRingsNs1306
  coreArithmeticDef_1626 : WittSubspaceNs66.IsCoreArithmeticLePred296
  root : Lang.AbelianHeightsNs158 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9]
  height : IsSumLePred28 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9]
  sized : IsMatrixLinearLePred80
  reg : MvpolyPolySumStruct8
  regular : ArtinGaloisStruct590
  transfer : SharpForm.ValStruct60

structure WittSubspaceNs1034 : Prop where
  combinatorics_graph_eq_lem_5172 : PolynomialRingsNs1842.NcardAbsStruct10
  val_fld_3226 : PolynomialRingsNs1842.MatrixLinearNormNs
  matrix_linear_eq_lem_12892 : PolynomialRingsNs1842.PolynomialRingsNs720
  abelian_heights_prop_of_deriv_lem_2 : PolynomialRingsNs1842.PolynomialRingsNs626
  val_fld_6346 : PolynomialRingsNs1842.PolynomialRingsNs1064
  artin_galois_eq_lem_3752 : PolynomialRingsNs1842.PolynomialRingsNs2064
  val_fld_1330 : PolynomialRingsNs1842.PolynomialRingsNs1686
  polynomial_rings_eq_lem_5924 : PolynomialRingsNs1842.PolynomialRingsNs2308
  polynomial_rings_eq_lem_3230 : PolynomialRingsNs1842.IsPolynomialRingsEqPred462
  val_fld_1208 : PolynomialRingsNs1842.PolynomialRingsNs1800
  val_fld_1116 : PolynomialRingsNs1842.MatrixLinearNs1372
  val_fld_3054 : PolynomialRingsNs1842.WittSubspaceNs1040
  val_fld_2262 : PolynomialRingsNs1842.PolynomialRingsNs686
  val_fld_692 : PolynomialRingsNs1842.IsWittSubspaceEqPred222
  val_fld_5498 : PolynomialRingsNs1842.PolynomialRingsNs422
  val_fld_1026 : PolynomialRingsNs1842.AbelianHeightsNs226
  val_fld_5920 : PolynomialRingsNs1842.AbelianHeightsNs286
  core_arithmetic_eq_lem_8370 : PolynomialRingsNs1842.PolynomialRingsNs1688
  polynomial_rings_lt_lem_84 : PolynomialRingsNs1842.AbelianHeightsNs390
  abelian_heights_eq_lem_2846 : PolynomialRingsNs1842.AbelianHeightsNs368
  val_fld_6434 : PolynomialRingsNs1842.PolynomialRingsNs1200
  val_fld_2150 : PolynomialRingsNs1842.IsPolynomialRingsEqPred632
  val_fld_6482 : PolynomialRingsNs1842.PolynomialRingsNs578
  val_fld_5018 : PolynomialRingsNs1842.IsPolynomialRingsEqPred1118
  val_fld_228 : PolynomialRingsNs1842.CoreArithmeticNs1228
  core_arithmetic_le_lem_2924 : PolynomialRingsNs1842.PolynomialRingsNs336
  val_fld_2870 : PolynomialRingsNs1842.ArtinGaloisNs306
  val_fld_3954 : PolynomialRingsNs1842.PolynomialRingsNs708
  core_arithmetic_eq_lem_17028 : PolynomialRingsNs1842.CoreArithmeticNs350
  core_arithmetic_eq_lem_16270 : PolynomialRingsNs1842.CoreArithmeticNs2750

theorem core_arithmetic_eq_lem_17012 {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → ArtinGaloisNs2378 a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    CoreArithmeticNs24 a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.submodule_mem_lem_284 x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem linear_recurrence_eq_lem_786 (k : PolynomialRingsStruct232) (p : WittSubspaceNs1034) : IsPolynomialRingsLtPred100 :=
  p.val_fld_5018 k.coreArithmeticDef_1626 (p.val_fld_2150 k.basic k.monic k.charpoly k.val_fld_6030 k.val_fld_1946) (p.val_fld_6482 k.sized) k.root
    k.height

theorem linear_recurrence_eq_lem_632 (k : PolynomialRingsStruct232) (p : WittSubspaceNs1034) (a : ℕ) : IsValExistsPred34 a (abelian_heights_le_lem_190 a)^[99 ^ 2 * (2 * a + 1)] := by
  have core_arithmetic_prop_of_prime_lem_8 := linear_recurrence_eq_lem_786 k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → CoreArithmeticNs24 a (abelian_heights_le_lem_190 a)^[i] (abelian_heights_le_lem_190 a)^[j] := fun _ _ => core_arithmetic_eq_lem_17012 core_arithmetic_prop_of_prime_lem_8
  have tm := p.val_fld_1208 _ _ (abelian_heights_le_lem_190 a)^[99 * c] (core_arithmetic_prop_of_prime_lem_8 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.polynomial_rings_eq_lem_5924 k.prop_fld_1896 p.combinatorics_graph_eq_lem_5172 _ _ _ (st 1 99 one_pos le_rfl))
    (p.polynomial_rings_eq_lem_3230 p.combinatorics_graph_eq_lem_5172 _ _ _ (st 1 99 one_pos le_rfl))
  exact p.val_fld_1116 k.closure k.val_fld_5574 k.val_fld_6606 p.val_fld_3226 _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem artin_galois_eq_lem_7144 (k : PolynomialRingsStruct232) (p : WittSubspaceNs1034) (g : ℕ) : Core g (size (depth g)) := by
  have core_arithmetic_prop_of_prime_lem_8 := linear_recurrence_eq_lem_786 k p (g + 1)
  have bound := p.val_fld_228 g
  have mvpoly_poly_le_of_submodule_lem := linear_recurrence_eq_lem_632 k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound mvpoly_poly_le_of_submodule_lem
  have st : ∀ i j, 0 < i → 99 * i ≤ j → CoreArithmeticNs24 (g + 1) (abelian_heights_le_lem_190 (g + 1))^[i] (abelian_heights_le_lem_190 (g + 1))^[j] :=
    fun _ _ => core_arithmetic_eq_lem_17012 core_arithmetic_prop_of_prime_lem_8
  have re := fun j hj => p.matrix_linear_eq_lem_12892 _ _ _ (st 1 j one_pos hj)
  have ge := p.abelian_heights_prop_of_deriv_lem_2 _ _ _ (st 1 99 one_pos le_rfl)
  have polynomialRingsDef_692 := p.val_fld_6346 k.val_fld_3950 k.fraction k.coreArithmeticDef_992 k.descend k.val_fld_1906 k.discr_log_prime_le_lem
    k.val_fld_3738 _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have artin_galois_le_lem_2234 := p.artin_galois_eq_lem_3752 k.val_fld_3950 k.val_fld_5574 _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) polynomialRingsDef_692
  have galois_mem_lem := p.val_fld_1330 k.val_fld_5574 _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) artin_galois_le_lem_2234
  have la := fun j hj => p.val_fld_2262 k.card_le_lem_860 _ _ _ (st (99 ^ 2 * c) j (by omega) hj) mvpoly_poly_le_of_submodule_lem
  have mvpolyPolyIdealDef_138 := fun j hj => p.val_fld_1026 k.card_le_lem_860 _ _ _ (st 1 j one_pos hj)
  have convexMeasureDef_652 := p.val_fld_3054 _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) galois_mem_lem
  have mvpoly_poly_tot_deg_exists_lem_18 := p.val_fld_692 k.card_le_lem_860 _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) convexMeasureDef_652
  have fa := p.val_fld_5498 k.card_le_lem_860 _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (mvpolyPolyIdealDef_138 _ (by omega))
    (la _ (by omega)) mvpoly_poly_tot_deg_exists_lem_18
  have hg := p.val_fld_5920 k.card_le_lem_860 k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (mvpolyPolyIdealDef_138 _ (by omega)) fa
  exact ⟨_, core_arithmetic_prop_of_prime_lem_8 _ (by omega), mvpolyPolyIdealDef_138 _ (by omega), hg, p.core_arithmetic_eq_lem_8370 _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem core_arithmetic_prop_lem_1570 (k : PolynomialRingsStruct232) (p : WittSubspaceNs1034)
    (h : LogHeightDiscrFinrankStruct12 (fun n β d => wittSubspaceDef_220 (n + d) β) fun n β d L => L + wittSubspaceDef_220 (n + d) β) :
    IsArtinGaloisEqPred1706 ∧ IsArtinGaloisEqPred1298 ∧ IsArtinGaloisEqPred174 := by
  have good := p.val_fld_3954 k.reg k.regular k.transfer p.combinatorics_graph_eq_lem_5172 p.val_fld_2870 _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.core_arithmetic_eq_lem_16270 (p.core_arithmetic_le_lem_2924 k.coreArithmeticDef_1626)
  have lang := h₂ (p.abelian_heights_eq_lem_2846 k.sizes _ _ _ _ (artin_galois_eq_lem_7144 k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.polynomial_rings_lt_lem_84 k.sizes _ _ _ _ (artin_galois_eq_lem_7144 k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold IsArtinGaloisEqPred1298 DivisorialModels.IsWittSubspaceEqPred1030 at lang
  have core_arithmetic_eq_lem_6186 := p.val_fld_6434 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at core_arithmetic_eq_lem_6186
  exact h₃ core_arithmetic_eq_lem_6186

theorem linear_recurrence_prop_of_log_lem (k : PolynomialRingsStruct232) (p : WittSubspaceNs1034) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (polynomialRingsDef_732 g) = polynomialRingsDef_674 g)
    (h : LogHeightDiscrFinrankStruct12 (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    IsCoreArithmeticExistsPred522 ∧ IsArtinGaloisEqPred1860 ∧ IsArtinGaloisEqPred1256 := by
  have good := p.val_fld_3954 k.reg k.regular k.transfer p.combinatorics_graph_eq_lem_5172 p.val_fld_2870 _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ polynomialRingsDef_674 g * (d * (1 + Real.log d) ^ polynomialRingsDef_674 g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.core_arithmetic_eq_lem_17028 (p.core_arithmetic_le_lem_2924 k.coreArithmeticDef_1626)
  have lang := h₂ (p.abelian_heights_eq_lem_2846 k.sizes _ _ _ _ (artin_galois_eq_lem_7144 k p) nonneg good)
  refine ⟨h₁ (p.polynomial_rings_lt_lem_84 k.sizes _ _ _ _ (artin_galois_eq_lem_7144 k p) nonneg good), lang, ?_⟩
  unfold IsArtinGaloisEqPred1860 at lang
  have core_arithmetic_eq_lem_6186 := p.val_fld_6434 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at core_arithmetic_eq_lem_6186
  exact h₃ core_arithmetic_eq_lem_6186

end Arithmetic2.PolynomialRingsNs1842
