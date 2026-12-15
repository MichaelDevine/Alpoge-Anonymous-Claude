import Proofs.CoreArithmetic.PureShimuraBoundsCoreArithmeticEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs78MvpolyPolyDeriv
import Proofs.ArtinGalois.MatrixLinearNs160AbsExists372
import Proofs.MatrixLinear.ESubmoduleExistsPrime
import Proofs.LinearRecurrence.ArtinGaloisNs896LinearRecurrenceMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura ArtinGaloisNs2270 MatrixLinearNs2236 Matrix
open J (core_arithmetic_le_lem_8)
section
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsTotDegExistsPred14 : Prop := ∀ D D' R, MatrixLinearNs1292.ArtinGaloisNs72 R D → MatrixLinearNs1292.ArtinGaloisNs72 R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → CoreArithmeticNs2530 (F R') (coreArithmeticDef_2380 D D' n j)
def IsMatrixLinearEqPred1370 : Prop := ∀ D U R, MatrixLinearNs1292.ArtinGaloisNs1640 R D U → CoreArithmeticNs2530 (F R) (ArtinGaloisStruct516 S D U)
def IsMatrixLinearLePred30 : Prop := ∀ D D' U U' f R, MatrixLinearNs1292.ArtinGaloisNs72 R D → MatrixLinearNs1292.ArtinGaloisNs1640 R D U → MatrixLinearNs1292.ArtinGaloisNs1640 R D' U' → f ≤ R → CoreArithmeticNs2530 (F R) (coreArithmeticDef_370 S D D' U U' f)
def IsMatrixLinearEqPred1962 : Prop := ∀ D D' U U' R, MatrixLinearNs1292.ArtinGaloisNs72 R D → MatrixLinearNs1292.ArtinGaloisNs72 R D' → MatrixLinearNs1292.ArtinGaloisNs1640 R D U → MatrixLinearNs1292.ArtinGaloisNs1640 R D' U' → CoreArithmeticNs2530 (F R) (coreArithmeticDef_2890 S D D' U U')
end
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {R : ℕ}
theorem polynomial_rings_le_lem_6 {U} (h : MatrixLinearNs1292.ArtinGaloisNs1640 R D U) : ArtinGaloisNs818 D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem matrix_linear_eq_lem_13366 (matrixLinearDef_184 : X.IsPolynomialRingsEqPred76) (h : IsCoreArithmeticExistsPred234 S) (g : PolynomialRingsNs712 F) (i : X.IsCoreArithmeticEqPred1898 F S) : IsMatrixLinearEqPred1370 (IsCombinatoricsGraphLePred60 F) S := fun D U R s =>
  CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (h D U _ (matrixLinearDef_184 _ ((polynomial_rings_le_lem_6 s).1.trans (core_arithmetic_le_lem_8 g R))) (i D U R s))
theorem matrix_linear_eq_lem_1720 (matrixLinearDef_184 : X.IsPolynomialRingsEqPred76) (h : IsCoreArithmeticExistsPred208 S) (g : PolynomialRingsNs712 F) (i : X.IsCoreArithmeticEqPred1898 F S) (mvpoly_poly_tot_deg_le_lem_236 : IsMvpolyPolyDerivEventuallyPred2 F) : IsMatrixLinearLePred30 (IsCombinatoricsGraphLePred60 F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := mvpoly_poly_tot_deg_le_lem_236 D R _ (artinGaloisDef_132 c) le_rfl
  obtain ⟨c₀, PP, ⟨-, matrix_linear_exists_lem_470⟩, -, artin_galois_le_lem_820⟩ := d.red
  exact CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (h D D' U U' f _ (matrixLinearDef_184 _ d.matrix_linear_mem_of_mvpoly_poly_lem_134) (i D U R s) ⟨c.core_arithmetic_eq_lem_15082, d.matrix_linear_le_lem_2338, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := matrix_linear_exists_lem_470 x m; ⟨γ, a, fun U N o n => (MatrixLinearNs806.MatrixLinearNs160.abs_exists_lem_372 (artin_galois_le_lem_820 P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (core_arithmetic_le_lem_8 g R)))
theorem matrix_linear_eq_lem_13512 (h : MatrixLinearNs922 S) (g : PolynomialRingsNs712 F) (co : IsTotDegExistsPred14 F) (en : IsCoreArithmeticLePred492 F S) (is : coreArithmeticDef_2694 F S) (pl : IsMatrixLinearLePred30 F S) : IsMatrixLinearEqPred1962 (IsCombinatoricsGraphLePred60 F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨IsSumEqPred54, _, en⟩ : CoreArithmeticNs2530 (F^[2] R) _ := en D n _ (c.mono (core_arithmetic_le_lem_8 g R)) l
  obtain ⟨artinGaloisDef_324, _, is⟩ := CoreArithmeticNs2530.up (is D R c) (absSumDef_8 g R 1 2)
  have : n ≤ F^[2] R := l.trans (absSumDef_8 g R 1 2)
  have abs_lt_lem_418 : ContainsSpecialLinear (F^[2] R) := (artinGaloisDef_132 c).1.trans (absSumDef_8 g R 0 2)
  have m := absSumDef_8 g R 0 3
  exact CoreArithmeticNs2530.matrix_linear_le_lem_32 g 4 99 (h D U D' U' _ n IsSumEqPred54 artinGaloisDef_324 (abs_lt_lem_418.trans (absSumDef_8 g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply mu abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))))
theorem linear_recurrence_prop_lem_26 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (h : IsCardSumNePred2 S) (g : PolynomialRingsNs712 F) (em : IsCardSumExistsPred10 F) (matrixLinearDef_1370 : MatrixLinearNs1292.CoreArithmeticNs3092 F) (mvpoly_poly_tot_deg_le_lem_236 : IsMvpolyPolyDerivEventuallyPred2 F) (hm : MatrixLinearNs1876.MatrixLinearNs206 F S)
    (mvpolyPolyDef_720 : coreArithmeticDef_2844 F S) (r1 : IsMatrixLinearEqPred1370 F S) (pa : IsMatrixLinearEqPred1962 F S) : X.artinGaloisDef_1054 (IsCombinatoricsGraphLePred60 F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := absSumDef_8 g R 1 2
  have m' := absSumDef_8 g R 1 3
  have abs_lt_lem_418 : ContainsSpecialLinear (F^[2] R) := s.1.trans (absSumDef_8 g R 0 2)
  refine CoreArithmeticNs2530.matrix_linear_le_lem_32 g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | MatrixLinearNs1292.ArtinGaloisNs1640 (F^[3] R) (E j) W}) abs_lt_lem_418 (absSumDef_8 g R 2 4)
    (s.2.1.1.trans (absSumDef_8 g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, polynomial_rings_le_lem_1128⟩ := a j
  have d := mvpoly_poly_tot_deg_le_lem_236 _ _ _ (artinGaloisDef_132 c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.core_arithmetic_eq_lem_15082, polynomial_rings_le_lem_1128, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (matrix_linear_le_lem_2262 s (core_arithmetic_le_lem_8 g R)) (artinGaloisDef_132 c) a2 a1, mvpolyPolyDef_720 _ _ c⟩,
    MatrixLinearNs1292.CoreArithmeticNs3798.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (core_arithmetic_le_lem_6338 _ U₀ _ (L.abelian_heights_eq_lem_404 ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.matrix_linear_iff_lem_1258.2 fun φ => L.matrix_iff_lem_134 φ (α j) D.y₀ ▸ polynomial_rings_le_lem_1128 _⟩)).1
    exact ((matrixLinearDef_1370 _ _ U₀ U₀ ⟨(artinGaloisDef_132 c).1, (artinGaloisDef_132 c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (abs_lt_lem_418.trans (absSumDef_8 g R 2 3)))⟩), (PolynomialRingsNs606.R.submodule_iff_lem_204 (((lv _ 3).1 γ).1 q).1 u.core_arithmetic_eq_lem_15082 o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (submoduleDef_162 γ).mulVecLin (Function.LeftInverse.injective (g := (submoduleDef_162 γ⁻¹).mulVec) (PolynomialRingsNs606.R.core_arithmetic_eq_lem_376 γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem polynomial_rings_eq_lem_5384 (p : ArtinGaloisNs1064.IsValIffPred16) (r : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (matrixLinearDef_184 : X.IsPolynomialRingsEqPred76) (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (h : X.artinGaloisDef_1054 F S) : X.IsArtinGaloisEqPred2012 (IsCombinatoricsGraphLePred60 F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (core_arithmetic_le_lem_8 g R)
  have abs_lt_lem_418 := s.1
  have := s.2.1.1
  refine ⟨CoreArithmeticNs2530.up (h D R s) (absSumDef_8 g R 1 99), CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (E.ArtinGaloisNs210.artin_galois_exists_lem_882 b S D k.ζ), CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (E.ArtinGaloisNs210.ideal_det_prime_exists_lem b S D k.r),
    CoreArithmeticNs2530.matrix_linear_le_lem_32 g 0 99 (ArtinGaloisNs896.artin_galois_exists_lem_556 abs_lt_lem_418 (matrixLinearDef_184 R abs_lt_lem_418).2.1 p (matrixLinearDef_184 R abs_lt_lem_418).2.2 r), CoreArithmeticNs2530.up (ArtinGaloisNs896.card_exists_of_prime_lem_2 ArtinGaloisNs896.linear_recurrence_eq_lem_364 (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
end PureShimuraBounds.PolynomialRingsNs78
