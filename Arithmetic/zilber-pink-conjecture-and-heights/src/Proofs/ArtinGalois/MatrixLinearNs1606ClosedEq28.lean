import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero
import Proofs.MatrixLinear.ArtinGaloisNs1886SubmoduleIff208
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450 PureShimura.MatrixLinearNs806.MatrixLinearNs160 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 count_2)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {x x' y : IsPolynomialRingsEqPred490 D.n ℝ} {t : IsPolynomialRingsEqPred490 D.n ℤ} {γ : matrixLinearDef_768 D.n} {ArtinGaloisNs2926 : D.LinearRecurrenceNs6} {σ : ℂ ≃+* ℂ} {u v : ℕ → CoreArithmeticNs1920 D.n ℤ}

theorem closed_eq_lem_28 (h : x ∈ D.submoduleAbsDef V y) : D.submoduleAbsDef V x = D.submoduleAbsDef V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_762 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : (D.cen U).map (submoduleDef_162 γ).mulVecLin = D.cen (U.map (submoduleDef_162 γ).mulVecLin) := by
  have i : ∀ a, artinGaloisDef_1108 ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, artinGaloisDef_1108 ℚ γ *ᵥ z ∈ D.cen (U.map (submoduleDef_162 γ).mulVecLin) ↔ z ∈ D.cen U := fun z => by
    rw [matrix_linear_iff_lem_1120, matrix_linear_iff_lem_1120]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : artinGaloisDef_1108 ℚ γ *ᵥ artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem matrix_linear_le_lem_430 (h : V ≤ D.cen U) : U ≤ D.cen V := by
  exact fun a m => matrix_linear_iff_lem_1120.2 fun b k => by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 (h k) a m, neg_zero]
theorem statement_type_bridge (h : x ∈ D.submoduleAbsDef (D.cen U) y) : ∀ w ∈ matrixLinearDef_666 U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← matrix_linear_eq_lem_7996, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 h.2 w m, neg_zero]
theorem matrix_linear_eq_zero_lem_1696 (convexMeasureDef_126 : D.CoreArithmeticNs236 U y) (h : x ∈ D.submoduleAbsDef (D.cen U) y) : D.CoreArithmeticNs236 U x := by
  exact ⟨⟨h.1, convexMeasureDef_126.1.2.1, fun a m => statement_type_bridge h _ (submodule_iff_lem_144 m) ▸ convexMeasureDef_126.1.2.2 a m⟩, fun W s l => convexMeasureDef_126.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, statement_type_bridge h _ (matrix_linear_mem_of_submodule_lem_232 convexMeasureDef_126.1.2.2 w m.1), matrix_linear_eq_lem_10982 convexMeasureDef_126.1.1 m.2, neg_neg]⟩⟩
theorem artin_galois_exists_lem_1000 (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) : matrixLinearDef_2 D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = matrixLinearDef_2 D t t := by
  conv_rhs => rw [matrixLinearDef_2, ← det_ne_zero_lem_166 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem card_abs_le_lem_84 (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (bs : IsAbsExistsPred92)
    (P P' : matrixLinearDef_768 D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.PolynomialRingsNs6 P c y → D.CoreArithmeticNs236 U y → D.SchemesCurvesNs30 U B →
    ∃ S : Finset (IsPolynomialRingsEqPred490 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.submoduleAbsDef (D.cen U) y, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs806.MatrixLinearNs946 D (D.cen U) t x →
      |matrixLinearDef_2 D t t| ≤ B → D.PolynomialRingsNs6 P' c (arithmeticAction γ x) → arithmeticAction γ x ∈ S := by
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_2338 D
  obtain ⟨C1, h1⟩ := abs_exists_lem_68 artin_galois_le_lem_820 P hc
  obtain ⟨ArtinGaloisNs674, h2⟩ := abs_exists_lem_68 artin_galois_le_lem_820 P' hc
  obtain ⟨MatrixLinearNs1582, h3⟩ := bs D P P' c hc
  obtain ⟨PolynomialRingsNs1868, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := polynomialRingsDef_2 ((2 * (C ArtinGaloisNs674 * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈PolynomialRingsNs1868⌉₊ * (.X + 1) + C ⌈MatrixLinearNs1582⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r convexMeasureDef_126 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, core_arithmetic_eq_lem_3926, -⟩ := core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1
  obtain ⟨s, v, coreArithmeticDef_584, -⟩ := h1 U y B r convexMeasureDef_126.1 d
  obtain ⟨N, nb, mvpoly_poly_tot_deg_le_lem_236⟩ := (ha (D.cen U) _ ((ha U _ s).2 ⊥ (show (⊥ : MatrixLinearNs1520 D.n) ≤ _ from bot_le)).2).1 y core_arithmetic_eq_lem_3926
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 (ArtinGaloisNs674 * N ^ 2 + ⌈PolynomialRingsNs1868⌉₊ * (B + 1) + ⌈MatrixLinearNs1582⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : IsPolynomialRingsEqPred490 D.n ℝ) => ∃ V t, D.ArtinGaloisNs1668 V p ∧ D.MatrixLinearNs80 V N (of fun i j => d (0, i, j)) ∧
      MatrixLinearNs806.MatrixLinearNs946 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - matrixMatrixDef_80 (of fun i j => d (2, i, j)) *ᵥ y ∈ matrixLinearDef_666 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ ⟨V', t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
    obtain rfl := le_antisymm (computable_le_lem_16 a2 a1 fun _ => (polynomial_rings_eq_lem_4406.2 _).1) (computable_le_lem_16 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (matrix_inj_exists_lem D.mem
      (by rw [matrix_iff_lem_144, matrix_iff_lem_144, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690] : ad D.L ℚ (submoduleDef_248 t) = ad D.L ℚ (submoduleDef_248 t'))) i)
    refine matrix_linear_eq_lem_3362 val_fld_3436 mvpoly_poly_eq_lem_1986 ⟨a1.1, ((matrixLinearDef_666 V).smul_mem_iff (tensorLiouvilleDef_20 coreArithmeticDef_584).ne').1 ?_⟩ a3 polynomial_rings_eq_lem_3516
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem polynomial_rings_le_lem_1056 core_arithmetic_le_lem_4402)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g ((val_fld_3436 D _ y core_arithmetic_eq_lem_3926).1 x m).1).1
  obtain ⟨-, v', h_mem_hyp_598, mvpoly_poly_eq_lem_1986⟩ := h2 _ _ N r' o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g mvpoly_poly_tot_deg_le_lem_236)
  have p' := matrix_linear_eq_zero_lem_1554 g pi
  have polynomial_rings_eq_lem_4406 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (mvpolyPolySumDef_28 (mvpoly_poly_coeff_ne_zero_lem_2 p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← matrix_linear_eq_lem_12614, ← matrixLinearDef_2, artin_galois_exists_lem_1000 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have polynomial_rings_eq_lem_3516 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [matrix_eq_lem_2440, matrix_eq_lem_2440, transpose_mul, mul_assoc, matrix_linear_eq_zero_lem_1236 g, ← mul_assoc, matrix_linear_le_lem_512 coreArithmeticDef_584 (matrix_linear_eq_zero_lem_1696 convexMeasureDef_126 m).1, ← mul_assoc]
    refine congrArg (· * _) (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_eq_lem_5012 (core_arithmetic_le_lem_6338 D _ y core_arithmetic_eq_lem_3926).2.2.2.1 m.2
      (matrix_linear_iff_lem_238.2 (matrix_linear_le_lem_430 le_rfl) (submoduleAbsDef_2 coreArithmeticDef_584 b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact core_arithmetic_iff_lem_736 coreArithmeticDef_584 convexMeasureDef_126.1)
  refine CoreArithmeticNs2740 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_mem_hyp_598, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(mvpoly_poly_eq_lem_1986 i j).trans (Nat.cast_le.2 (by omega)), (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_4406 i j)).trans (Nat.cast_le.2 (by omega)),
      (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_3516 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := polynomial_rings_dvd_of_mvpoly_poly_lem convexMeasureDef_126.1 (submoduleAbsDef_2 coreArithmeticDef_584 (y - u)) fun z k => (core_arithmetic_eq_lem_192 coreArithmeticDef_584 _ k).trans (mul_eq_zero_of_right _ ((matrix_linear_eq_lem_2948 _ _).trans
      (((prod_mem_of_submodule_lem_12 D).2 y convexMeasureDef_126.1.1).2.2 U ((val_fld_3346 D U y).2 convexMeasureDef_126).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, core_arithmetic_ne_zero_lem_70 coreArithmeticDef_584 convexMeasureDef_126.1 hu] at e
    change (B : ℝ) • matrixMatrixDef_80 γ.1 *ᵥ x - matrixMatrixDef_80 (γ.1 * v) *ᵥ y ∈ _
    rw [matrix_eq_lem_2440, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact WittSubspaceNs26.matrix_linear_mem_lem_124 (Submodule.smul_mem _ _ (add_mem m.2 hz))

theorem artin_galois_exists_lem_850 (m0 : MatrixLinearNs14) (abs_exists_lem_148 : PolynomialRingsNs1684) (pc : TensorLiouvilleNs122) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) (mv : ArtinGaloisNs2926.SchemesCurvesNs244 σ x x' v) (IsNormLePred22 : CombinatoricsGraphNs26 v V V) (p : MatrixLinearNs806.MatrixLinearNs946 D V t x) :
    ∃ t', MatrixLinearNs806.MatrixLinearNs946 D V t' x' ∧ matrixLinearDef_2 D t' t' = matrixLinearDef_2 D t t := by
  have hx := (ArtinGaloisNs2926.wf _ _ _ _ mv).2.1
  obtain ⟨v', IsMvpolyPolyLtPred22, -⟩ := (m0 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ x x' v mv).1
  obtain ⟨l1, sqrtNormIntegralDef, -⟩ := abs_exists_lem_148 D v v' IsMvpolyPolyLtPred22
  have hd := fun a h => matrix_linear_eq_lem_1488 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ x x' v a (pc D D ArtinGaloisNs2926 ArtinGaloisNs2926) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V IsNormLePred22 p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : CombinatoricsGraphNs26 v (Submodule.span ℚ {submoduleDef_248 t}) (Submodule.span ℚ {submoduleDef_248 t'}) := sqrtNormIntegralDef _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (submodule_iff_lem_208 IsMvpolyPolyLtPred22) _ _ ((k D v' v (submodule_iff_lem_208 IsMvpolyPolyLtPred22) V V ((k D v v' IsMvpolyPolyLtPred22 V V IsNormLePred22).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' IsMvpolyPolyLtPred22 _ _ d1).2.2.2.1).1).1
    have d3 : CombinatoricsGraphNs26 v (V ⊓ D.cen (Submodule.span ℚ {submoduleDef_248 t})) (V ⊓ D.cen (Submodule.span ℚ {submoduleDef_248 t'}) ⊓ D.cen (D.submoduleDef_14 x')) :=
      sqrtNormIntegralDef _ _ fun b hb => by
        have e := submodule_iff_lem_152.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V IsNormLePred22 hb.1, submodule_iff_lem_152.2 ?_⟩, (matrix_linear_iff_lem_232 hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have core_arithmetic_le_lem_3474 := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' IsMvpolyPolyLtPred22 _ _ d3).1)
    exact (matrix_linear_iff_lem_232 hx).1 (core_arithmetic_le_lem_3474.ge ⟨ha, submodule_iff_lem_152.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [matrix_linear_eq_lem_4036, matrix_linear_eq_lem_4036] at this
    exact_mod_cast this.symm

variable (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (c1 : SchemesCurvesNs34) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (core_arithmetic_eq_lem_17194 : IsMatrixLinearEqPred1416)
include core_arithmetic_le_lem_6338 val_fld_3346 c2 m0 c1 matrix_linear_le_lem_368 core_arithmetic_eq_lem_17194
theorem artin_galois_exists_lem_742 (m : ArtinGaloisNs2926.SchemesCurvesNs244 σ y y u) (convexMeasureDef_126 : D.CoreArithmeticNs236 U y) (h : x ∈ D.submoduleAbsDef (D.cen U) y) : ∃ x' ∈ D.submoduleAbsDef (D.cen U) y, ∃ v v',
    ArtinGaloisNs2926.SchemesCurvesNs244 σ x x' v ∧ CoreArithmeticNs2910 D v v' ∧ CombinatoricsGraphNs26 v' U U ∧ ∀ w ∈ matrixLinearDef_1608 U, artinGaloisDef_8 v *ᵥ w = artinGaloisDef_8 u *ᵥ w := by
  obtain ⟨W, le, absDef_436, e⟩ := (val_fld_3346 D _ y).1 (core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := matrix_linear_le_lem_368 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ y y u W (c1 D ArtinGaloisNs2926) m absDef_436
  obtain ⟨u', abs_lt_lem_228, -⟩ := (m0 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' abs_lt_lem_228 _ _ ((k D u u' abs_lt_lem_228 W W' a1).2.1 W W (core_arithmetic_eq_lem_17194 D ArtinGaloisNs2926 σ y u W m absDef_436)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, polynomial_rings_le_lem_1128⟩ := a3 x (e.ge h)
  obtain ⟨v', IsMvpolyPolyLtPred22, -⟩ := (m0 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ x x' v mv).1
  have matrix_linear_eq_lem_2250 := core_arithmetic_eq_lem_17194 D ArtinGaloisNs2926 σ y u U m convexMeasureDef_126
  have z : ∀ w ∈ matrixLinearDef_1608 U, artinGaloisDef_8 v *ᵥ w = artinGaloisDef_8 u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← matrix_eq_lem_784]
    refine mul_le' (W := ⊥) (fun a ha => (abs_eq_zero_lem_274 (IsMvpolyPolyLtPred22.c.core_arithmetic_prop_lem_12 abs_lt_lem_228.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := polynomial_rings_le_lem_1128 N p
    obtain ⟨b, hb, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_2250 N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, matrix_inj_eq_lem_4 ((MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974 γ.1 b).trans ((c2 D W y γ hγ absDef_436 e1).2 _ (matrix_linear_le_lem_430 le hb)))]; abel]
    exact dvd_sub (dvd_add (core_arithmetic_dvd_lem_190 e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (matrix_linear_eq_lem_9940 j).mul_left _)) (matrix_linear_eq_lem_9940 i)
  exact ⟨x', e.le hx, v, v', mv, IsMvpolyPolyLtPred22, ((k D v v' IsMvpolyPolyLtPred22 U U ((matrix_linear_iff_lem_410 IsMvpolyPolyLtPred22.c).2 fun w s =>
    z w s ▸ (matrix_linear_iff_lem_410 abs_lt_lem_228.c).1 matrix_linear_eq_lem_2250 w s)).2.2.2.2 le_rfl).1, z⟩
include lv val_fld_3436 complex_analytic_eq_lem_634
theorem core_arithmetic_eq_lem_2488 (m : ArtinGaloisNs2926.SchemesCurvesNs244 σ y y u) (m' : ArtinGaloisNs2926.SchemesCurvesNs244 σ x x v) (convexMeasureDef_126 : D.CoreArithmeticNs236 U y) (h : x ∈ D.submoduleAbsDef (D.cen U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', submodule_eq_lem_196, ww, mvpolyPolyDef_574, z⟩ := artin_galois_exists_lem_742 core_arithmetic_le_lem_6338 val_fld_3346 c2 m0 c1 matrix_linear_le_lem_368 core_arithmetic_eq_lem_17194 m convexMeasureDef_126 h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ x x' w submodule_eq_lem_196).2.1 1 (one_mem _) x v ((WittSubspaceNs26.core_arithmetic_eq_lem_248 x).symm ▸ m')
  have matrix_linear_eq_lem_2250 : CoreArithmeticNs3900 u := (ArtinGaloisNs2926.wf _ _ _ _ m).2.2.2.1
  have IsNormLePred22 : CoreArithmeticNs3900 v := (ArtinGaloisNs2926.wf _ _ _ _ m').2.2.2.1
  replace s : artinGaloisDef_8 v = injDef_100 (submoduleDef_162 β) * artinGaloisDef_8 w := (matrix_inj_eq_lem_12 (by simpa only [Units.val_one, mul_one] using s)).trans
    ((matrix_eq_lem_62 _ _).trans (congrArg (· * _) (core_arithmetic_eq_of_matrix_lem_304 _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have core_arithmetic_eq_lem_3926 := (core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).2.2.2.1
  have b : U.map (submoduleDef_162 β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (matrix_linear_iff_lem_410 IsNormLePred22).1 (core_arithmetic_eq_lem_17194 D ArtinGaloisNs2926 σ x v U m' (matrix_linear_eq_zero_lem_1696 convexMeasureDef_126 h)) _ ((matrix_linear_iff_lem_410 ww.symm.c).1 mvpolyPolyDef_574 _ (matrix_linear_iff_lem_934.2 ha))
    rwa [s, ← mulVec_mulVec, ww.core_arithmetic_iff_lem_206, inj_eq_lem_20, matrix_linear_iff_lem_934] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (matrix_linear_eq_lem_8980 β).1)) U).finrank_eq.le
  obtain ⟨W, le, absDef_436, e'⟩ := (val_fld_3346 D _ y).1 core_arithmetic_eq_lem_3926
  have f := (c2 D W y β hβ absDef_436 (by
    rw [e', ← closed_eq_lem_28 hx, (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g ((val_fld_3436 D _ y core_arithmetic_eq_lem_3926).1 x' hx).1).2.1, polynomial_rings_eq_of_mvpoly_poly_lem_762 g, b, ← e, closed_eq_lem_28 h, closed_eq_lem_28 hx])).2
  refine fun N p a ha => (abs_eq_zero_lem_274 (matrix_linear_eq_lem_2250.core_arithmetic_prop_lem_12 IsNormLePred22)).2 ?_ N p
  rw [matrix_eq_lem_784, sub_mulVec, s, ← mulVec_mulVec, z _ (matrix_linear_iff_lem_934.2 ha), sub_eq_zero]
  exact sum_exists_lem_6 fun φ => ((sum_eq_lem_1640 φ _ _).trans (f _ (matrix_linear_le_lem_430 le ((matrix_linear_iff_lem_410 matrix_linear_eq_lem_2250).1 (core_arithmetic_eq_lem_17194 D ArtinGaloisNs2926 σ y u U m convexMeasureDef_126) _ (matrix_linear_iff_lem_934.2 ha) φ)))).symm

theorem artin_galois_prop_lem_2578 (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (bs : IsAbsExistsPred92) (abs_exists_lem_148 : PolynomialRingsNs1684) (pc : TensorLiouvilleNs122) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (S : WittSubspaceNs1120) :
    IsCoreArithmeticEqPred242 S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ matrix_linear_le_lem_2088 using fun P P' => card_abs_le_lem_84 (D := D) artin_galois_le_lem_820 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 prod_mem_of_submodule_lem_12 matrix_linear_le_lem_2338 bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := polynomialRingsDef_2 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk convexMeasureDef_126 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_hyp_53974 := (complex_analytic_eq_lem_634 D D _ U y ((lv D 3).2 γ g) convexMeasureDef_126.1).2.2.2.2 convexMeasureDef_126
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at h_step_hyp_53974
  choose Q IsZmodLePred10 hQ using fun P' => matrix_linear_le_lem_2088 P P' _ _ B hr h_step_hyp_53974 (WittSubspaceNs26.matrix_linear_eq_lem_7278 g de)
  obtain ⟨k₁, i₁, d₁⟩ := (matrix_linear_lt_lem_352 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (matrix_linear_lt_lem_352 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, IsMvpolyPolyLtPred22, IsNormLePred22, -⟩ := artin_galois_exists_lem_742 core_arithmetic_le_lem_6338 val_fld_3346 c2 m0 c1 matrix_linear_le_lem_368 core_arithmetic_eq_lem_17194 m convexMeasureDef_126 h
    obtain ⟨t', p, q⟩ := artin_galois_exists_lem_850 m0 abs_exists_lem_148 pc matrix_linear_eq_lem_1488 mv (k D v' v IsMvpolyPolyLtPred22.symm U U IsNormLePred22).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (polynomial_rings_eq_of_mvpoly_poly_lem_762 g ▸ (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g (core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (polynomial_rings_eq_of_mvpoly_poly_lem_762 g ▸ matrix_linear_eq_zero_lem_1554 g p) (by rwa [artin_galois_exists_lem_1000 g, q]) r⟩, _, WittSubspaceNs26.core_arithmetic_eq_lem_24950 β γ x' ▸
        ((m0 D (matrixLinearDef_1564 _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (IsZmodLePred10 P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => core_arithmetic_eq_lem_2488 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 c2 m0 c1 matrix_linear_le_lem_368 core_arithmetic_eq_lem_17194 m m' convexMeasureDef_126 h⟩

end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
