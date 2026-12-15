import Proofs.ArtinGalois.CoreArithmeticNs328ArtinGalois1368

set_option autoImplicit false
open PureShimuraBounds.CoreArithmeticNs328 (CoreArithmeticNs3504 MatrixLinearNs996 sumDef_204 artin_galois_le_lem_2522 artin_galois_le_lem_472 mvpoly_poly_tot_deg_eq_lem_10 mvpoly_poly_tot_deg_eq_lem_16)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinear R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.Ab
open Matrix PureShimura.L PureShimura.MatrixLinearNs1270 PureShimura.ArtinGaloisNs880.M
open MatrixLinearNs2372 (AbelianHeightsNs14 combinatoricsGraphDef_32 artinGaloisDef_1040)
open E (AlgClosureLoc10)
variable {g : ℕ} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U V : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} {k k' : AlgClosureLoc10}
  {O : ValuationSubring ℂ}
theorem combinatorics_graph_prop_lem_508 (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992)
    (val_fld_3346 : F.PolynomialRingsNs1912) (t1 : IsMatrixLinearEqPred1402) {S : WittSubspaceNs1120} (pl : IsValIffPred16) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (ge : PolynomialRingsNs1888 S) {D : PolynomialRingsNs280} {U₀ : MatrixLinearNs1520 D.n} {c₀ matrixDef_284 IsSumEqPred54 convexMeasureDef_830 cF R₁ : ℕ}
    (mvpoly_poly_ideal_mem_lem_34 : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1126 D c₀) (re : PureShimuraBounds.CoreArithmeticNs328.primeDef_234 D matrixDef_284) (sum_eq_lem_1098 : PureShimuraBounds.CoreArithmeticNs328.coreArithmeticDef_1390 S D IsSumEqPred54) (tor : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_984 S D U₀ convexMeasureDef_830) (fl : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_606 S D U₀ cF)
    (IsIntegralExistsPred : ∀ g ≤ matrixDef_284, MatrixLinearNs996 R₁ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_526 S D g)) (sp : ∀ g ≤ R₁, MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1496 g)) (lc : ∀ g ≤ R₁, MatrixLinearNs996 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_368 D g c₀))
    (r₀ : R₁ ≤ R₀) (_ : IsSumEqPred54 ≤ R₀) (_ : convexMeasureDef_830 ≤ R₀) (_ : cF ≤ R₀) (_ : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ R₀) : CoreArithmeticNs3504 30 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_376 S D U₀) := by
  classical
  choose! coreArithmeticDef_2748 A₀ IsIntegralExistsPred using IsIntegralExistsPred
  choose! cS S₀ sp using sp
  choose! artinGaloisDef_1328 L₀ lc using lc
  obtain ⟨E, E₀, hE⟩ : ∃ E ≤ PureShimuraBounds.A 20 R₀, ∀ p ≤ matrixDef_284, ∀ q ≤ coreArithmeticDef_2748 p, ((artinGaloisDef_1328 q).factorial + (convexMeasureDef_830 + convexMeasureDef_830 + (1 + coreArithmeticDef_2748 p +
      (cF + 2) * coreArithmeticDef_2748 p + (q + q + 1) + 2) * cS q + (coreArithmeticDef_2748 p).factorial + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + IsSumEqPred54))) * artinGaloisDef_1328 q ≤ E :=
    ⟨_, le_rfl, fun p p₀ q q₀ => by
      have := (A₀ p p₀).trans r₀
      have := q₀.trans this
      have := S₀ q (q₀.trans (A₀ p p₀))
      have := L₀ q (q₀.trans (A₀ p p₀))
      exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))⟩
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y hy k η i h U V d => ?_⟩
  have ex := (core_arithmetic_le_lem_6338 D U y d.2.1.1).1
  have deriv_norm_integral_le_lem_2 := Nat.find_spec ex
  have mvpolyPolySumDef_62 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at deriv_norm_integral_le_lem_2 mvpolyPolySumDef_62
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, deriv_norm_integral_le_lem_2, AbelianHeightsNs314.fin PolynomialRingsNs1210 deriv_norm_integral_le_lem_2.1 ?_⟩
  obtain ⟨g₀, matrixLinearDef_936, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, IsIntegralExistsPred⟩ := IsIntegralExistsPred g₀ matrixLinearDef_936 y k U N ρ₀ τ₀ i₀ r i u₀ r1 deriv_norm_integral_le_lem_2
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := sum_eq_lem_1098 y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, matrix_linear_le_lem_2088⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_eq_hyp_5686, h_eq_hyp_7284, -, h_eq_hyp_6612⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace IsIntegralExistsPred : ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ u v, (S.C D).SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ WittSubspaceMainNs U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := witt_subspace_eq_lem_3200 (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (IsIntegralExistsPred σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have matrix_linear_eventually_lem_124 : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (IsIntegralExistsPred σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, witt_subspace_eq_lem_2272⟩ := mvpoly_poly_ideal_mem_lem_34 y i.1
  have lm : V ⊔ U ≤ D.submoduleDef_14 y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (IsPolynomialRingsEqPred380 k')) (k₁ : AlgClosureLoc10), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : CoreArithmeticNs226 l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeight H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        IsMultiplicativeSpectrumPoint U ρ τ k₂ b → CoreArithmeticNs466 D.L P.O (((artinGaloisDef_1328 g).factorial * (t * t' * b * (coreArithmeticDef_2748 g₀).factorial * ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * N') : ℕ)) ^ artinGaloisDef_1328 g)
          (core_arithmetic_le_lem U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ WittSubspaceNs24 D.L P.O t₁ (core_arithmetic_le_lem (submoduleDef_176 y)) (matrixLinearDef_1370 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_eq_hyp_6612 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (matrix_linear_le_lem_2088 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := core_arithmetic_eq_lem_236 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_19620 t1 P i le d u.re (Nat.factorial_ne_zero _) hm IsIntegralExistsPred
      (fun N => artin_galois_exists_lem_250 l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 c2 f1 (matrix_linear_eventually_lem_124 _ le_rfl f)) (lc g (g1.trans (A₀ _ matrixLinearDef_936)) P.O) ⟨⟨(witt_subspace_eq_lem_2272 V U d).1, (witt_subspace_eq_lem_2272 V U d).2.1, mvpoly_poly_eq_lem_1986,
        inf_le_left.trans (by rw [← d.2.2.1, witt_subspace_eq_lem_3280])⟩, ⟨fun a m b q => matrix_linear_eq_zero_lem_1242 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, witt_subspace_eq_lem_3280, witt_subspace_eq_lem_3280, ← sup_assoc]), matrix_linear_eq_zero_lem_1242 d.2.2.2.1⟩, s2, polynomial_rings_eq_lem_4406⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 => h4 k₂ b _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', matrix_linear_le_lem_368, finrank_exists_lem_2⟩ := finrank_exists_lem_72 f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace finrank_exists_lem_2 := finrank_exists_lem_2.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at finrank_exists_lem_2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sp g (g1.trans (A₀ _ matrixLinearDef_936)) k₂ τ _ (matrix_linear_eventually_lem_124 _ le' matrix_linear_le_lem_368.1) (artin_galois_eq_lem_8784 l1 u.re) (abs_le_lem_1508 core_arithmetic_le_lem_6338 u ((val_fld_3346 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986.trans (Nat.pow_le_pow_left (Nat.add_le_add_right finrank_exists_lem_2 2) _)
  have matrix_linear_eq_lem_4104 := polynomial_rings_eq_lem_4406.1.1
  have d0 := (Int.natAbs_pos (a := (matrix_linear_mem_lem_2370 D.L ℤ).det)).2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem (by rw [matrix_le_lem_204 ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have idealDef_14 := le_mul_of_one_le_right (zero_le_two.trans PolynomialRingsNs1210) o
  have WittSubspaceNs1126 := PolynomialRingsNs1210.trans idealDef_14
  have logFinPlaceDef : AbelianHeightsNs314 _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans PolynomialRingsNs1210)).trans_eq (pow_one _).symm)
  have bp : ∀ a, AbelianHeightsNs314 _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ logFinPlaceDef.pow a :).convexMeasureDef_16 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → AbelianHeightsNs314 _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans PolynomialRingsNs1210) idealDef_14 _)
  refine le_trans (AbelianHeightsNs314.convexMeasureDef_16 (((AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).convexMeasureDef_16 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_eq_hyp_7284)).convexMeasureDef_16 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).IsCoreArithmeticEqPred2 WittSubspaceNs1126).pow _)).convexMeasureDef_16 dg).mul (bp _)).IsCoreArithmeticEqPred2 WittSubspaceNs1126).pow _ |>.convexMeasureDef_16 mvpoly_poly_eq_lem_1986)).mul
        (AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _) |>.mul ((AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _).mul (up polynomial_rings_not_lem_24)))).pow _) (mvpolyPolySumDef_62 _ (tac_step_26 deriv_norm_integral_le_lem_2 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans WittSubspaceNs1126) (hE g₀ matrixLinearDef_936 g g1))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨matrix_linear_le_lem_368.1, fun σ s => Subgroup.mem_iInf.1 (matrix_linear_le_lem_368.2 σ s) _⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406⟩
end PureShimura.BinaryPolynomial.Ab
end
end
