import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.CoreArithmetic.ArtinGaloisNs188ArtinGaloisNs1088

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs188
open PureShimura Matrix
open PureShimura.W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
open K (CoreArithmeticNs1070 absDef)
open PolynomialRingsNs1402.ArtinGaloisNs188 (submodule_eq_lem_242 core_arithmetic_eq_lem_16332 polynomial_rings_eq_lem_360)
variable {D : PolynomialRingsNs280} {R : ℕ}
theorem det_le_lem_26 (p : 0 < R) (k : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ R) : IsMatrixPrimeNormExistsPred4 D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.matrix_eq_lem_870).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, ContainsSpecialLinear R → MatrixLinearNs2282 (convex_measure_le_lem_54 h) R ≤ F R
variable (K : Top F)
include K
theorem core_arithmetic_eq_lem_20236 (h : CoreArithmeticNs3740.MatrixLinearNs2684) : MatrixLinearNs1876.IsCoreArithmeticExistsPred82 F := fun D R s a =>
  ((h D a D.n).core_arithmetic_eq_zero_lem_8 ⟨artin_galois_iff_lem_370.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem polynomialRingsDef_34 (h : CoreArithmeticNs3740.MatrixLinearNs594) : MatrixLinearNs1876.IsCoreArithmeticExistsPred404 F := fun n R b l =>
  ((h n).core_arithmetic_eq_zero_lem_8 ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : PolynomialRingsNs712 F) (emb : CoreArithmeticNs3740.MatrixLinearNs2600) (core_arithmetic_eq_lem_9302 : CoreArithmeticNs3740.MatrixLinearNs1258) (submodulePrimeAbsDef : MatrixLinearNs1846.MatrixLinearNs1382)
include g emb core_arithmetic_eq_lem_9302 submodulePrimeAbsDef
theorem matrixMatrixDef_106 (c : MatrixLinearNs1292.ArtinGaloisNs72 R D) (k : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ R) : PolynomialRingsNs1402.ArtinGaloisNs1780 (IsCombinatoricsGraphLePred60 F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, card_iff_lem_18⟩ := artin_galois_eq_lem_8408 c
  have matrix_linear_le_lem_368 : CoreArithmeticNs3740.CutOutInWeight D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := artin_galois_iff_lem_370.1 card_iff_lem_18.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have norm_le_lem_972 : R ≤ F R := (PureShimuraBounds.K.P.matrix_linear_le_lem_576 9 R).trans (g.le R)
  have complexAnalyticDef_134 := det_le_lem_26 (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.WittSubspaceNs304 D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (matrix_linear_le_lem_368.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (core_arithmetic_eq_lem_9302 D y t matrix_linear_le_lem_368 D.n).core_arithmetic_eq_zero_lem_8 ⟨card_iff_lem_18.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (submodulePrimeAbsDef D y t cr D.n).core_arithmetic_eq_zero_lem_8 ⟨card_iff_lem_18, n, trivial⟩
  obtain ⟨w₀, l₀, polynomial_rings_lt_lem_158, h₃⟩ := h₃.core_arithmetic_eq_zero_lem_8 ⟨card_iff_lem_18, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ polynomial_rings_lt_lem_158 D y t matrix_linear_le_lem_368 D.n).core_arithmetic_eq_zero_lem_8 (R := F R) ⟨(MatrixLinearNs332 D y t).mono card_iff_lem_18.1 norm_le_lem_972, n.trans norm_le_lem_972, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 norm_le_lem_972))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.core_arithmetic_eq_lem_15082 h₂.core_arithmetic_eq_lem_15082
  replace h₁ := h₁ D 1 R t matrix_linear_le_lem_368.matrix_linear_eq_lem_14106.1 le_rfl complexAnalyticDef_134 ex
  replace h₂ := h₂ D 1 R t matrix_linear_le_lem_368.matrix_linear_eq_lem_14106.1 le_rfl complexAnalyticDef_134 ex
  replace h₃ := h₃ D 1 R t matrix_linear_le_lem_368.matrix_linear_eq_lem_14106.1 le_rfl complexAnalyticDef_134 ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ IsCombinatoricsGraphLePred60 F B ∧ (R + a + 2) ^ c₂ ≤ IsCombinatoricsGraphLePred60 F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ IsCombinatoricsGraphLePred60 F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ IsCombinatoricsGraphLePred60 F B := fun B b a l => by
    obtain ⟨s, e, -, polynomialRingsDef_692⟩ := submodule_eq_lem_242 g (le_trans sd.1 b)
    have : CoreArithmeticNs1070 s B 0 := ⟨(e 0).ge⟩
    have : CoreArithmeticNs1070 s R 0 := ⟨b.trans (e 0).ge⟩
    have : CoreArithmeticNs1070 s a 0 := ⟨l.trans (e 0).ge⟩
    have : CoreArithmeticNs1070 s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : CoreArithmeticNs1070 s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : CoreArithmeticNs1070 s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show IsCombinatoricsGraphLePred60 F B = s.convex_measure_le_lem_54 99 from (e 99).symm]
    refine ⟨absDef s _ _, absDef s _ _, fun w u => ?_⟩
    have : CoreArithmeticNs1070 s w 3 := ⟨u.trans (absDef s _ _)⟩
    exact ⟨absDef s _ _, (ack_mono_right 6 (absDef s _ 9)).trans ((polynomialRingsDef_692 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => core_arithmetic_eq_lem_16332 (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 polynomial_rings_le_lem_1128 => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 polynomial_rings_le_lem_1128 (PolynomialRingsNs1568.K.prod_ne_zero_lem_6 E a3.1.1)
  exact polynomial_rings_eq_lem_360 ⟨z0, s, s0, fun i => MatrixLinearNs1846.P.polynomial_rings_exists_lem_10 (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem matrix_linear_le_lem_702 {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (matrix_linear_prop_lem_1024 : MatrixLinearNs1292.IsMatrixLinearExistsPred12 E) : PolynomialRingsNs1402.IsPolynomialRingsExistsPred186 (IsCombinatoricsGraphLePred60 F) := fun D R s h => by
  have l : E R ≤ IsCombinatoricsGraphLePred60 F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (PureShimuraBounds.K.P.matrix_linear_le_lem_576 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_prop_lem_1024.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => polynomial_rings_le_lem_1476 (c1 i j k) l, fun i j k => polynomial_rings_le_lem_1476 (c2 i j k) l,
      fun i => polynomial_rings_le_lem_1476 (matrix_linear_eq_lem_12938 i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := matrix_linear_prop_lem_1024.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := matrixMatrixDef_106 K g emb core_arithmetic_eq_lem_9302 submodulePrimeAbsDef cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, artin_galois_iff_lem_370.1 ((CoreArithmeticNs3798 D').mono (artin_galois_iff_lem_370.2 sd) l), d.cut.matrix_linear_eq_lem_14106.1, fun i j => polynomial_rings_le_lem_1476 (q i j) l,
    ⟨MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_4126 b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb core_arithmetic_eq_lem_9302 submodulePrimeAbsDef [Sc]
theorem core_arithmetic_eq_lem_8354 (g : PolynomialRingsNs712 F) (i : ℕ) : PolynomialRingsNs712 (IsCombinatoricsGraphLePred60^[i] F) ∧ ∀ R, F R ≤ IsCombinatoricsGraphLePred60^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (PureShimuraBounds.K.P.matrix_linear_le_lem_576 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [abs_le_lem_1068]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem matrix_linear_eq_lem_1838 (g : PolynomialRingsNs712 F) {i : ℕ} (l : 728 ≤ i) : @Top (matrix_linear_eq_of_mvpoly_poly_lem_4 g) (IsCombinatoricsGraphLePred60^[i] F) := fun _ _ R _ => artin_galois_le_lem_424 g (by omega) R
theorem matrix_linear_eq_lem_2614 (g : PolynomialRingsNs712 F) (h : @CoreArithmeticNs3740.MatrixLinearNs2684 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) : MatrixLinearNs1876.IsCoreArithmeticExistsPred82 (IsCombinatoricsGraphLePred60^[784] F) := @core_arithmetic_eq_lem_20236 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) _ (matrix_linear_eq_lem_1838 g (by omega)) h
theorem matrix_linear_eq_lem_11704 (g : PolynomialRingsNs712 F) (h : @CoreArithmeticNs3740.MatrixLinearNs594 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) : MatrixLinearNs1876.IsCoreArithmeticExistsPred404 (IsCombinatoricsGraphLePred60^[784] F) := @polynomialRingsDef_34 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) _ (matrix_linear_eq_lem_1838 g (by omega)) h
theorem matrix_linear_prop_lem_1784 (g : PolynomialRingsNs712 F) (emb : @CoreArithmeticNs3740.MatrixLinearNs2600 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) (core_arithmetic_eq_lem_9302 : @CoreArithmeticNs3740.MatrixLinearNs1258 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) (submodulePrimeAbsDef : @MatrixLinearNs1846.MatrixLinearNs1382 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) (matrix_linear_prop_lem_1024 : MatrixLinearNs1292.IsMatrixLinearExistsPred12 F) :
    PolynomialRingsNs1402.IsPolynomialRingsExistsPred186 (IsCombinatoricsGraphLePred60^[784] F) := (congrArg PolynomialRingsNs1402.IsPolynomialRingsExistsPred186 (Function.iterate_succ_apply' IsCombinatoricsGraphLePred60 783 F)).mpr
  (@matrix_linear_le_lem_702 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) _ (matrix_linear_eq_lem_1838 g (by omega)) (core_arithmetic_eq_lem_8354 g 783).1 emb core_arithmetic_eq_lem_9302 submodulePrimeAbsDef _ (core_arithmetic_eq_lem_8354 g 783).2 matrix_linear_prop_lem_1024)

end PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs188
