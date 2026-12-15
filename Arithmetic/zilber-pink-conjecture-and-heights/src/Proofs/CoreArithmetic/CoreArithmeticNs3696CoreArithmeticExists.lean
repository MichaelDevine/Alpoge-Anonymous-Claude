import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.MatrixLinear.CoreArithmeticNs3696MatrixLinearExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.CoreArithmeticNs3696
open PureShimura PureShimura.MatrixLinearNs806 CoreArithmeticNs3622
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4)
open PureShimuraBounds (PolynomialRingsNs410 PolynomialRingsNs712)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {g M R n : ℕ}

theorem core_arithmetic_exists_lem_28 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) {c 𝒯 r} {𝔲 : OptimalSubvarieties.Sub r} (hg : OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) (abelian_heights_eq_lem_2914 : 3 ∣ M) (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (B : CoreArithmeticNs3622 g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (MatrixLinearNs2372.hasDerivDef_8 M) = MatrixLinearNs2372.hasDerivDef_8 M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (witt_subspace_eq_lem_2272 : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', ArtinGaloisNs4 (B.X r) (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', ArtinGaloisNs4 (B.X r) (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).SchemesCurvesNs244 σ (B.IsMatrixLinearLePred x) (B.IsMatrixLinearLePred x') u := by
  have M0 := hg.polynomial_rings_prop_lem_952.1
  obtain ⟨poly_prop_of_coeff_lem_4, -⟩ := (S.C B.D).base M M0 abelian_heights_eq_lem_2914
  obtain ⟨T, -, -, c1⟩ := a.b.val_fld_656 g r M M0 hg.galois_mem_lem_4 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 abelian_heights_eq_lem_2914 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := artin_galois_prop_lem_1574 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := matrix_linear_ne_zero_lem_464 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.matrix_linear_ne_zero_of_matrix_lem_2 h.2.1.1) (poly_prop_of_coeff_lem_4.model.ne _ h.2.1.2)
    (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, coreArithmeticDef_2204, e'⟩ := (poly_prop_of_coeff_lem_4.sep p c2.2.1 _ h.2.1.2).1 h2
  have matrixLinearDef_216 : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T) = fun k => OptimalSubvarieties.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have absDef_436 : OptimalSubvarieties.tau_2 w = OptimalSubvarieties.tau_2 T := by
    rw [(((a.l.val_fld_3830 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]
  obtain ⟨v, m1, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_lem_880 a.G hg abelian_heights_eq_lem_2914 s1 (τ := OptimalSubvarieties.tau_2 x.1) (τ' := OptimalSubvarieties.tau_2 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine matrix_linear_eq_lem_12252 (y := MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T)) ?_ ?_
    · rw [matrixLinearDef_216 _ hx.1, matrixLinearDef_216 _ c1.2.1]; exact artin_galois_eq_lem_4236 _ c1.2.2
    · rw [← absDef_436, matrixLinearDef_216 _ g2.1, matrixLinearDef_216 _ h.2.1.1, e]; exact artin_galois_eq_lem_4236 _ ((((a.b.val_fld_5832 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨SchemesCurvesNs872, t1, t2⟩ := y.artin_galois_eq_lem_6502 g _ _ _ B.sum_prod_eq_lem_184
  obtain ⟨u1, log_sum_prod_exists_lem, -⟩ := t2 σ _ _ v m1 matrix_linear_eq_lem_12938
  obtain ⟨z', core_arithmetic_eq_lem_20322, val_fld_1812, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl witt_subspace_eq_lem_2272).1 (B.IsMatrixLinearLePred x) (matrix_linear_mem_lem_328 hx)
  have val_fld_5106 := ((y.m0 _ (matrixLinearDef_1564 (S.C B.D)) σ _ _ u m).2.2.1 δ (core_arithmetic_le_lem_6248 abelian_heights_eq_lem_2914 coreArithmeticDef_2204)).1
  rw [← e'] at val_fld_5106
  exact sum_prod_mem_of_mvpoly_poly_lem y B.card_prod_le_lem_40 (P := matrixLinearDef_1564 (S.C B.E)) (y.mvpolyPolyIdealDef_138 g _ _ _ B.sum_prod_eq_lem_184 SchemesCurvesNs872 t1 _ _) (y.pc _ _ _ (S.C B.D)) log_sum_prod_exists_lem val_fld_5106 val_fld_1812
theorem norm_abs_le_lem_8 (h : ArtinGaloisNs298.ConvexMeasureSitesNs n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 n (g + 65536)))).trans h.2
theorem core_arithmetic_lt_lem_22 (h : 0 < M) : PolynomialRingsNs410 (2 * M ^ 2) (MatrixLinearNs2372.hasDerivDef_8 M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, MatrixLinearNs2372.hasDerivDef_8, MatrixLinearNs2372.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (matrixLinearDef_1292 : PolynomialRingsNs712 F) (nm : PureShimuraBounds.ExplicitInequalities F S)
include matrixLinearDef_1292 nm
theorem core_arithmetic_mem_lem_388 (lv : ArtinGaloisNs298.ConvexMeasureSitesNs n g M) {i : MatrixLinearNs1568 g M} (h : MixedShimuraBounds.CombinatoricsGraphNs938 i R) :
    ∀ z ∈ ({MatrixLinearNs2372.hasDerivDef_8 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), PolynomialRingsNs410 (F R) z := by
  have b := h.2.1.1
  have l := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact MixedShimuraBounds.artin_galois_le_lem_3056 (core_arithmetic_lt_lem_22 lv.1) ((PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)) (PureShimuraBounds.ArtinGaloisNs2270.tensorPower (j := 7) b (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred l)
      (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)))).trans (matrixLinearDef_1292.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, norm_abs_le_lem_8 lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem core_arithmetic_eq_lem_13630 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 8) : MixedShimuraBounds.IsCoreArithmeticExistsPred296 F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := tac_step_4 g M lv
  have k := fun z u => s z (core_arithmetic_mem_lem_388 matrixLinearDef_1292 nm lv h z u)
  exact (core_arithmetic_exists_lem_28 a y hg (norm_abs_le_lem_8 lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem core_arithmetic_eq_lem_6862 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 8) : MixedShimuraBounds.IsCoreArithmeticExistsPred296 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) S := fun g M lv i f R h σ s =>
  core_arithmetic_eq_lem_13630 matrixLinearDef_1292 nm a y tac_step_4 g M lv i f R h σ fun z u => s z (MixedShimuraBounds.artin_galois_le_lem_3056 u (MixedShimuraBounds.core_arithmetic_le_lem_5572 (m := 1) (n := 99) matrixLinearDef_1292 (by norm_num) R))
theorem core_arithmetic_prop_lem_3690 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (val_lt_lem_128 : IsFinrankExistsPred106) (l1 : IsFinrankIffPred4) (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 n) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 n)
    (lv : ArtinGaloisNs298.ConvexMeasureSitesNs n g M) {i : MatrixLinearNs1568 g M} (f : CoreArithmeticNs1898 S i) : ∃ f' : CoreArithmeticNs1898 S i, ∀ R, MixedShimuraBounds.CombinatoricsGraphNs938 i R → PolynomialRingsNs410 (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, MixedShimuraBounds.CombinatoricsGraphNs938 i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -, matrix_linear_mem_lem_616, -⟩ := fl _ _ (h.2.1.1.trans (MixedShimuraBounds.core_arithmetic_le_lem_4074 matrixLinearDef_1292 _).le) (core_arithmetic_mem_lem_388 matrixLinearDef_1292 nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (matrix_linear_ne_zero_lem_38.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => MixedShimuraBounds.artin_galois_le_lem_3056 matrix_linear_mem_lem_1776 (((MixedShimuraBounds.core_arithmetic_le_lem_4240 (by norm_num) _).trans (matrixLinearDef_1292.le _)).trans
      (matrixLinearDef_1292.mono (matrixLinearDef_1292.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({MatrixLinearNs2372.hasDerivDef_8 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := matrix_linear_mem_lem_616 z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := tac_step_4 g M lv
  have abelian_heights_eq_lem_2914 := norm_abs_le_lem_8 lv
  replace al := al g M lv r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ ((S.C B.D).base M lv.1 abelian_heights_eq_lem_2914).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, CoreArithmeticNs3622.ConvexMeasureNs1540 l p → CoreArithmeticNs3622.ArtinGaloisNs1668 l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.val_fld_656 g r M lv.1 hg.galois_mem_lem_4 σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 abelian_heights_eq_lem_2914 (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := artin_galois_prop_lem_1574 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (core_arithmetic_exists_lem_28 a y hg abelian_heights_eq_lem_2914 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have linear_recurrence_eq_lem_486 := (L1 p hp).2.2.2
  have linear_recurrence_eq_lem_500 := (L1 _ c0.2.1).2.2.2
  rw [(a.b.val_fld_5970 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (val_lt_lem_128 S B.E σ _ _ w n).1, ← linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_500
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel linear_recurrence_eq_lem_500).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end MixedShimura.CoreArithmeticNs3696
