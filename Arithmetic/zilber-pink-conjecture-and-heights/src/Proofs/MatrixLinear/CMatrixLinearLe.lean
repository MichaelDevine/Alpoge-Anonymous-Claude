import Proofs.PolynomialRings.CInjCardExists
import Proofs.CombinatoricsGraph.PolynomialRingsNs64DetNeZero
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open Matrix PureShimura MixedShimura MixedShimura.D MixedShimuraBounds.PolynomialRingsNs64
open PureShimura.MatrixLinearNs806.MatrixLinearNs812 (matrix_linear_exists_lem_520)
open MatrixLinearNs2372 (artinGaloisDef_1040)
open PureShimuraBounds (MatrixLinearNs1282 ArtinGaloisNs818 ConvexMeasureNs1340 PolynomialRingsNs712 IsCombinatoricsGraphLePred60)
open CoreArithmeticNs1418 (E Le)
open ArtinGaloisNs298.S (core_arithmetic_le_lem_90 core_arithmetic_eq_lem_16174)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436
variable {F : ℕ → ℕ} {D : PolynomialRingsNs280} {R R' : ℕ}

theorem matrix_linear_le_lem_1994 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : CoreArithmeticStruct268)
include a
theorem matrix_linear_eq_lem_8532 {P c y} (s : MatrixLinearNs1282 R P) (h : D.PolynomialRingsNs6 P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : ConvexMeasureNs1340 D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, polynomial_rings_prop_lem_1074 a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem matrix_linear_le_lem_2050 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (G : PolynomialRingsNs712 F) : IsPolynomialRingsLePred136 F := by
  have up : ∀ {R k y}, CoreArithmeticNs1418.ContainsSpecialLinear R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (CoreArithmeticNs1418.matrix_linear_eq_lem_192 b (l.mono o)).trans (core_arithmetic_le_lem_354 G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .abelian_heights_le_lem_14
  have polynomial_rings_not_lem_24 : ∀ {R}, Le 0 R 2 := .abelian_heights_le_lem_14
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 witt_subspace_eq_lem_3180 t => ?_⟩
  · have MatrixLinearNs1918 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (ArtinGaloisNs298.S.ad (A s.2.1.1) (A s'.2.1.1)).core_arithmetic_le_lem_78 (by simp)
    have nu := up s.1 (core_arithmetic_le_lem_90 (ArtinGaloisNs298.S.ad (core_arithmetic_eq_lem_16174 ce polynomial_rings_not_lem_24) n1) (A le_rfl)) (by norm_num)
    refine matrix_linear_eq_lem_8532 a (P := ⟨MatrixLinearNs806.matrixLinearDef_486 e P.1 P'.1, MatrixLinearNs806.matrixLinearDef_486 e P⁻¹.1 P'⁻¹.1, by rw [MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, P.mul_inv, P'.mul_inv, MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_1240],
      by rw [MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, P.inv_mul, P'.inv_mul, MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_1240]⟩) (polynomial_rings_le_lem_834 (fun i j => ⟨abs_le_lem_1166 e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        abs_le_lem_1166 e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (core_arithmetic_le_lem_4074 G R).le)
      (card_eq_lem_578 a.G.f.val_fld_214 p (one_div_pos.2 MatrixLinearNs1918) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
    have MatrixLinearNs1918 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 g (1 / R) (one_div_pos.2 MatrixLinearNs1918) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := card_abs_exists_lem_22 a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) := (core_arithmetic_le_lem_90 (ArtinGaloisNs298.S.ad (A hg) (A hg)) (ArtinGaloisNs298.S.ad (A hg) (A hg))).core_arithmetic_le_lem_78 (by simp)
    have nu := up s2.1 (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (ArtinGaloisNs298.S.ad (core_arithmetic_le_lem_90 polynomial_rings_not_lem_24 (A hg)) polynomial_rings_not_lem_24) (ArtinGaloisNs298.S.ad (core_arithmetic_eq_lem_16174 cg polynomial_rings_not_lem_24) n1)) (core_arithmetic_eq_lem_16174 (Le.coreArithmeticDef_56 (j := 0) le_rfl) polynomial_rings_not_lem_24)) (by norm_num)
    refine matrix_linear_eq_lem_8532 a (polynomial_rings_le_lem_834 (abs_iff_lem_196 (x := R) P fun k i => ?_) (up s2.1 (ArtinGaloisNs298.S.ad (core_arithmetic_le_lem_90 (A s2.2.1.1).core_arithmetic_eq_lem_178
      (core_arithmetic_eq_lem_16174 (ArtinGaloisNs298.S.ad (A le_rfl) n1) (A s2.2.1.1))) (ArtinGaloisNs298.S.ad (A le_rfl) n1)) (by norm_num))) (core_arithmetic_exists_lem_182 _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := witt_subspace_eq_lem_336 k i
      obtain ⟨Q, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := witt_subspace_eq_lem_3180 i p q
      rw [MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_12418] at core_arithmetic_le_lem_2942
      have := (norm_le_lem_130 R (algebraMap ℚ ℂ (b i p q)) ⟨Q, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ core_arithmetic_le_lem_2942).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem matrix_linear_lt_lem_290 : IsPolynomialRingsEqPred1446 F := by
  rintro ms core_arithmetic_le_lem_6338 G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, core_arithmetic_eq_lem_23628⟩
  have MatrixLinearNs1918 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (core_arithmetic_le_lem_4074 G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 MatrixLinearNs1918) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((core_arithmetic_le_lem_6338 _ _ _ (PureShimura.L.abelian_heights_eq_lem_404 h3.2)).2.1 N').1 core_arithmetic_eq_lem_23628
  have abelianHeightsDef_260 := (red B.E _ (matrix_linear_le_lem_1994 witt_subspace_eq_lem_2272 (f1.trans (core_arithmetic_le_lem_4074 G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.card_prod_le_lem_40 (matrix_linear_le_lem_1994 s2 f1) (matrix_linear_le_lem_1994 s1 f1)
    (r2 g _ _ _ R _ B.sum_prod_eq_lem_184 (by omega) s2 witt_subspace_eq_lem_3180 h1.2.1) (matrix_linear_eq_lem_8532 a (polynomial_rings_le_lem_834 u f1) v (one_div_pos.2 MatrixLinearNs1918) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (PureShimura.L.abelian_heights_eq_lem_404 h3.2) hw
  have e1 : 3 ^ e ≤ IsCombinatoricsGraphLePred60 F R := (CoreArithmeticNs1418.matrix_linear_eq_lem_192 s1.1 ((core_arithmetic_eq_lem_16174 (Le.abelian_heights_le_lem_14 (j := 0)) (Le.coreArithmeticDef_56 (j := 0) he)).mono (by norm_num))).trans
    ((core_arithmetic_le_lem_354 G (m := 0) s1.1 le_rfl).trans (core_arithmetic_le_lem_5572 G (by norm_num) R))
  have e2 : F (F (F R)) ≤ IsCombinatoricsGraphLePred60 F R := core_arithmetic_le_lem_5572 G (m := 3) (by norm_num) R
  have matrix_linear_eq_lem_9940 : 2 ≤ IsCombinatoricsGraphLePred60 F R := le_trans (le_trans (by norm_num) s1.1) (core_arithmetic_le_lem_5572 G (m := 0) (by norm_num) R)
  have matrix_linear_eq_lem_662 := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize IsCombinatoricsGraphLePred60 F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 matrix_linear_eq_lem_662
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (mvpoly_poly_eq_lem_1986 _ _ _).1) fun x => k _ _ 2 ((abelianHeightsDef_260 _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 matrix_linear_eq_lem_9940,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans polynomial_rings_eq_lem_4406.symm,
    ⟨L, fun k i j => y _ (mvpoly_poly_eq_lem_1986 k i j).2, polynomial_rings_eq_lem_3516⟩, N', hw⟩
end MixedShimuraBounds.C
