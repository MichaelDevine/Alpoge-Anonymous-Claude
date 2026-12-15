import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.PolynomialRingsNs1360AbsExists220
import Proofs.CoreArithmetic.KPolynomialRingsNs1906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.H.MatrixLinearNs1612
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806.MatrixLinearNs160 PureShimuraBounds PureShimuraBounds.K
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {D H : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {R R' : ℕ}

theorem matrix_linear_le_lem_1994 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h.2.2 i) l⟩
theorem matrix_linear_eq_zero_of_matrix_lem_8 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (mvpoly_poly_ideal_mem_lem_34 : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (polynomial_rings_eq_lem_3886 : LinearMap.range φ.mulVecLin = D.deriv_sum_eq_of_coeff_lem U) (hz : z ∈ matrixLinearDef_666 (U ⊓ D.cen U))
    (im : (fun x => submoduleMatrixMatrixDef_2 φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * submoduleMatrixMatrixDef_2 φ = 0 ∧ ∀ (H' : PolynomialRingsNs280) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      PureShimuraBounds.MatrixLinearNs898 H' D (φ * β) z ∧ (fun x => submoduleMatrixMatrixDef_2 (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * submoduleMatrixMatrixDef_2 φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : submoduleMatrixMatrixDef_2 φ *ᵥ Pi.single i 1 ∈ matrixLinearDef_666 ((⊤ : MatrixLinearNs1520 H.n).map φ.mulVecLin) := (submodule_mem_lem_98 φ).ge ⟨_, matrix_linear_mem_lem_2534, rfl⟩
    rw [Submodule.map_top, polynomial_rings_eq_lem_3886] at m
    rw [← mulVec_mulVec, matrix_eq_lem_1910, zero_mulVec, matrix_linear_iff_lem_1038.1 (submodule_eq_lem_226.le hz).2 _ (WittSubspaceNs26.submodule_iff_lem_134 (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact mvpoly_poly_ideal_mem_lem_34 x a x' b)) m), neg_zero]
  have le : D.submoduleDef_14 z ≤ U ⊓ D.cen U := sInf_le ⟨fun x a x' b => by rw [matrix_linear_iff_lem_1120.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => submoduleMatrixMatrixDef_2 (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨submoduleMatrixMatrixDef_2 β *ᵥ x, h.2 x m, by simp only [matrix_eq_lem_2850, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨submoduleMatrixMatrixDef_2 β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← matrix_eq_lem_2850, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [matrix_eq_lem_2850, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact matrix_linear_iff_lem_1120.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F)
include g
theorem IsAbsExistsPred156 (nm : ExplicitInequalities F S) {α z} (sh : ArtinGaloisNs818 H R) (sd : ArtinGaloisNs818 D R) (a : MatrixLinearNs1734 R α) (b : IsArtinGaloisEqPred1018 ℝ R z) (m : PureShimuraBounds.MatrixLinearNs898 H D α z) :
    IsArtinGaloisEqPred1512 (F^[9] R) fun p => ∃ x ∈ (fun x => submoduleMatrixMatrixDef_2 α *ᵥ x + z) '' H.X, ConvexMeasureNs1122 ((S.C D).θ 3 x) p := by
  have l : ConvexMeasureSitesNs 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := MatrixLinearNs502.coreArithmeticDef_1832 CoreArithmeticNs186.core_arithmetic_eq_lem_8224 g sd.1
  have d := nm.matrixLinearDef_1292 H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => submoduleMatrixMatrixDef_2 α *ᵥ x + z) '' H.X, ConvexMeasureNs1122 ((S.C D).θ 3 x) p) ↔
      ∃ q, IsPolynomialRingsExistsPred280 H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize IsPolynomialRingsExistsPred280 H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) = G at d
  exact ((CoreArithmeticNs2824.ex (S := fun _ p q => G (q, p)) (h := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem IsConvexMeasureExistsPred2 (polynomial_rings_prop_lem_664 : PolynomialRingsNs736.IsCardExistsPred114 F) (sd : ArtinGaloisNs818 D R) {y n v} (a : D.ConvexMeasureNs1540 U y) (p : D.MatrixLinearNs80 U n v) (hn : n ≤ R) (core_arithmetic_eq_lem_15176 : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.ConvexMeasureNs1540 U y' ∧ IsArtinGaloisEqPred1018 ℝ (F^[10] R) y' := by
  have : complexAnalyticDef_62 (coreArithmeticDef_1832 g sd.1) D 0 := ⟨sd⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) n 0 := ⟨hn⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (v i j).natAbs 0 := .exp_abs_eq_lem (core_arithmetic_eq_lem_15176 i j)
  have : CoreArithmeticNs2824 IsArtinGaloisLePred46 (coreArithmeticDef_1832 g sd.1) (fun _ (p : IsPolynomialRingsEqPred490 D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g sd.1) (polynomial_rings_prop_lem_664 D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (PolynomialRingsNs736.ncard_abs_exists_lem_8 ((coreArithmeticDef_1832 g sd.1).abs_lt_lem_418 9) (absDef (coreArithmeticDef_1832 g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g sd.1) 9) ⟨a.1, core_arithmetic_ne_zero_lem_70 p (abelian_heights_eq_lem_404 a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((matrixLinearDef_666 U).smul_mem_iff (tensorLiouvilleDef_20 p).ne').1 (e ▸ submoduleAbsDef_2 p y')⟩, fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (b i)
    ((core_arithmetic_le_lem_2526 g (n := 1) (by decide) _).trans ((coreArithmeticDef_1832 g sd.1).computable_eq_lem_30 9).ge)⟩
theorem matrix_linear_prop_of_matrix_lem (artin_galois_le_lem_2234 : IsMatrixExistsPred92) (nm : ExplicitInequalities F S) (sub : MatrixLinearNs1292.IsMatrixExistsPred66 F) (polynomial_rings_prop_lem_664 : PolynomialRingsNs736.IsCardExistsPred114 F) (sd : ArtinGaloisNs818 D R) {y n v} (a : D.ConvexMeasureNs1540 U y) (p : D.MatrixLinearNs80 U n v)
    (hn : n ≤ R) (core_arithmetic_eq_lem_15176 : ∀ i j, |v i j| ≤ R) : IsArtinGaloisEqPred1512 (F^[29] R) fun z => ∃ x ∈ D.submoduleAbsDef U y, ConvexMeasureNs1122 ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := IsConvexMeasureExistsPred2 g polynomial_rings_prop_lem_664 sd a p hn core_arithmetic_eq_lem_15176
  rw [show D.submoduleAbsDef U y = D.submoduleAbsDef U y' from Set.ext fun x => and_congr_right fun _ =>
    ((matrixLinearDef_666 U).sub_mem_iff_left a.2.2).trans ((matrixLinearDef_666 U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, polynomial_rings_eq_lem_3886, z, im⟩ := artin_galois_le_lem_2234 D U y' a'
  obtain ⟨c, k⟩ := matrix_linear_eq_zero_of_matrix_lem_8 (W := D.submoduleAbsDef U y') a.2.1 (fun _ => And.left) lie polynomial_rings_eq_lem_3886 z im
  have matrixLinearDef_1370 : MatrixLinearNs1292.WittSubspaceNs628 R U := computable_le_lem_16 p (abelian_heights_eq_lem_404 a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [submoduleDef_248, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (core_arithmetic_eq_lem_15176 j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (coreArithmeticDef_1832 g sd.1).up l
  have s1 := matrix_linear_le_lem_1994 sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, e1, -, sumDef_200, sh, matrix_linear_le_lem_2338, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (polynomial_rings_eq_lem_3886 ▸ MatrixLinearNs1292.WittSubspaceNs628.mono (u (i := 2) (by decide)) (MatrixLinearNs1292.PolynomialRingsNs1360.matrix_linear_eq_lem_10610 g ⟨sd.1, sd.2.1⟩ matrixLinearDef_1370)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh matrix_linear_le_lem_2338
  obtain ⟨m, w⟩ := k H' β β' core_arithmetic_le_lem_4728.2.2 core_arithmetic_le_lem_2850.2.2 e1
  have q : MatrixLinearNs1734 (F^[11] R) (φ * β) := e ▸ fun i j => P.coeff_ne_zero_lem_18 (Int.castRingHom ℚ) (matrix_linear_le_lem_2338 i j)
  rw [show submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ = submoduleMatrixMatrixDef_2 (φ * β) *ᵥ H'.y₀ by rw [matrix_eq_lem_2850, ← mulVec_mulVec, ← sumDef_200]; rfl] at m w
  generalize φ * β = α at m w q
  have : complexAnalyticDef_62 (coreArithmeticDef_1832 g sd.1) H' 11 := ⟨sh⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_1832 g sd.1) y' 10 := ⟨b⟩
  have := LinearRecurrenceNs138.cont_measurable_norm_eq_lem (s := coreArithmeticDef_1832 g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact IsAbsExistsPred156 g nm (matrix_linear_le_lem_1994 sh (u (by decide))) (matrix_linear_le_lem_1994 sd (u (Nat.zero_le _))) (fun i j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (q i j) (u (by decide)))
    (K.core_arithmetic_le_lem (coreArithmeticDef_1832 g sd.1) 20) m
theorem matrix_linear_prop_lem_2200 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (artin_galois_le_lem_2234 : IsMatrixExistsPred92) (nm : ExplicitInequalities F S) (re : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (sub : MatrixLinearNs1292.IsMatrixExistsPred66 F) (polynomial_rings_prop_lem_664 : PolynomialRingsNs736.IsCardExistsPred114 F) :
    IsValExistsPred90 F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (coreArithmeticDef_1832 g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (t hγ) (abelian_heights_eq_lem_404 a)
  obtain ⟨v, p⟩ := ((core_arithmetic_le_lem_6338 D _ _ o).2.1 n).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 (t hγ) d)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) n 0 := ⟨hn⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := matrix_linear_prop_of_matrix_lem g artin_galois_le_lem_2234 nm sub polynomial_rings_prop_lem_664 (matrix_linear_le_lem_1994 sd (u (Nat.zero_le 4))) (y := arithmeticAction γ y) ⟨o.1, o.2.1, (submodule_mem_lem_98 _).ge ⟨y, a.2.2,
    congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (matrix_linear_le_lem_1994 sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast absDef (coreArithmeticDef_1832 g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ arithmeticAction γ '' D.submoduleAbsDef U y, ConvexMeasureNs1122 ((S.C D).θ 3 x) z) ↔ ∃ x ∈ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y), ConvexMeasureNs1122 ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, abelianHeightsDef_526, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 abelianHeightsDef_526, by rw [e, smul_smul]⟩
omit g
theorem matrix_linear_eq_lem_4950 (x : MixedShimura.CoreArithmeticStruct38) : IsCoreArithmeticEqPred2258 := fun artin_galois_le_lem_2234 _ _ g nm re sub polynomial_rings_prop_lem_664 D R sd U y a d =>
  P.matrix_linear_eq_lem_5486 (matrix_linear_prop_lem_2200 g x.lv x.core_arithmetic_le_lem_6338 x.complex_analytic_eq_lem_634 artin_galois_le_lem_2234 nm re sub polynomial_rings_prop_lem_664 D R sd U y a d) ((coreArithmeticDef_1832 g sd.1).up (i := 33) (j := 99))
end MixedShimuraBounds.H.MatrixLinearNs1612
