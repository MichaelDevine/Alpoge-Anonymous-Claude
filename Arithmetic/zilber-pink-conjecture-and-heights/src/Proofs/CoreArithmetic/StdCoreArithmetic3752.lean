import Proofs.MatrixLinear.StdMatrixLinearEq
import Proofs.CoreArithmetic.AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.CoreArithmeticNs560SumIff
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearNs1018
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Std
open Matrix Complex Filter Topology PureShimura.CoreArithmeticNs3740
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs CoreArithmeticNs4008 IsMvpolyPolyIdealMemPred8 IsArtinGaloisEqPred1606 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 WittSubspaceNs304 IsMultiplicativeSpectrumPoint)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730)
open L (artinGaloisDef_1108)
open L (matrix_eq_lem_2850 matrix_eq_lem_870 submodule_abs_mem_lem_16 card_abs_eq_lem_4 matrix_linear_eq_lem_8980)
open W (IsMvpolyPolyExistsPred54)
open CombinatoricsGraphNs1064.P (det_norm_abs_exists_lem polynomial_rings_mem_lem_578 IsCoreArithmeticEqPred2272 norm_mem_lem)
variable {D₀ D D' : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {l t α : CoreArithmeticNs1920 D.n ℚ} {B Z : ℕ}
theorem core_arithmetic_prop_lem_3752 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (gp : IsPolynomialRingsIffPred) (st : IsArtinGaloisEqPred1606) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) (complexAnalyticDef_134 : MatrixLinearNs2184) (tensorKronecker : ArtinGaloisStruct496) (sp : PureShimuraBounds.MatrixLinearNs310.AnalyticZeroFree) {η : ℝ} (val_fld_3528 : 0 < η) :
    IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 17)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 η) fun c D _ y t => ∃ c₁ ≤ c, complexAnalyticDef_106 c₁ η D y fun i => artin_galois_iff_lem_86 (t i) := fun D₀ y₀ t₀ C n => .up (.abelianHeightsDef_120 (j := 2) ((artin_galois_exists_lem_806 cn tr gp st polynomial_rings_iff_lem_218 complexAnalyticDef_134.core_arithmetic_eq_lem_15082 val_fld_3528 D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs560.artin_galois_exists_lem_806 tensorKronecker sp complexAnalyticDef_134.core_arithmetic_eq_lem_15082 val_fld_3528 C b s D ι X t a l u v⟩⟩)
theorem core_arithmetic_eq_lem_8734 (tensorKronecker : ArtinGaloisStruct496) (nm : MatrixLinearNs1174) : IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ Z x y, MatrixLinearReductionNs D Z y → ConvexMeasureGenNs D 1 x y → MatrixLinearReductionNs D (2 ^ c * Z) x := fun n =>
  (nm n).core_arithmetic_eq_lem_240 fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (matrix_linear_le_lem_2120 k.1 _)))
      Z.cast_nonneg
    rw [← ((tensorKronecker D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show derivDef_10 D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem core_arithmetic_prop_lem_1928 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (tensorKronecker : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (nm : MatrixLinearNs1174) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) (sum_eq_lem_2258 : IsCoprimeMemPred4) (IsFinrankHasSumSumExistsPred : MatrixLinearNs2126) (combinatoricsGraphDef_234 : MatrixLinearNs700) (st : IsArtinGaloisEqPred1606)
    (complexAnalyticDef_134 : MatrixLinearNs2184) (sp : PureShimuraBounds.MatrixLinearNs310.AnalyticZeroFree) : MatrixLinearNs1544 := fun η val_fld_3528 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, finrankDef_12⟩ := core_arithmetic_prop_lem_3752 cn tr gp st polynomial_rings_iff_lem_218 complexAnalyticDef_134 tensorKronecker sp val_fld_3528 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, complexAnalyticDef_134⟩ := complexAnalyticDef_134 D₀ y₀ t₀ C n
  obtain ⟨w, _, -, IsFinrankHasSumSumExistsPred⟩ := IsFinrankHasSumSumExistsPred D₀ y₀ t₀ C n
  obtain ⟨e, combinatoricsGraphDef_234⟩ := combinatoricsGraphDef_234 n
  obtain ⟨a, -, mvpolyPolyDef_720⟩ := core_arithmetic_eq_lem_8734 tensorKronecker nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 Γ Y B v k Z f IsNormNormLePred p T q => ?_⟩
  obtain ⟨c₁, c1, finrankDef_12⟩ := finrankDef_12 D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨-, ⟨hy, -⟩, -, complexAnalyticDef_134⟩ := complexAnalyticDef_134 D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  replace IsFinrankHasSumSumExistsPred := IsFinrankHasSumSumExistsPred D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  replace combinatoricsGraphDef_234 := combinatoricsGraphDef_234 D X l s mvpoly_poly_eq_lem_1986.2.2.2.2.1
  replace mvpolyPolyDef_720 := mvpolyPolyDef_720 D l
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := artin_galois_eq_lem_3910 (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have core_arithmetic_iff_lem_736 := (Nat.pow_le_pow_left matrix_linear_le_lem_512 e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have linear_recurrence_eq_lem_476 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize coreArithmeticDef_224 ι y₀ = y at *
  have matrixLinearDef_900 := fun γ (m : γ ∈ Γ) => matrix_mem_lem_62 sum_eq_lem_2258 s (v.1 m)
  obtain ⟨-, g1, g2, -, coreArithmeticDef_2204⟩ := gp D
  have mvpoly_poly_le_of_submodule_lem : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∃ α ∈ CoreArithmeticNs4008 D, artin_galois_iff_lem_86 l * α = α * artin_galois_iff_lem_86 (t i) ∧ α *ᵥ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := fun i l ⟨α, m, e⟩ =>
    have e' : artin_galois_iff_lem_86 l * artin_galois_iff_lem_86 α = artin_galois_iff_lem_86 α * artin_galois_iff_lem_86 (t i) := (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans (matrix_eq_lem_2850 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show artin_galois_iff_lem_86 (t i) *ᵥ y = y from (complexAnalyticDef_134 i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × CoreArithmeticNs1920 D.n ℚ // SchemesCurvesNs922 D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, matrixMatrixDef_106 γ.1 * q.1.2 * matrixMatrixDef_106 γ.1⁻¹), matrix_linear_eq_lem_13144 gp (v.1 γ.2) (matrixLinearDef_900 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show matrixMatrixDef_106 1 * _ * matrixMatrixDef_106 1⁻¹ = _ by
        rw [inv_one, show matrixMatrixDef_106 1 = 1 from L.matrix_eq_lem_1670, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show artinGaloisDef_1108 ℚ (γ.1 * δ.1) * _ * artinGaloisDef_1108 ℚ (γ.1 * δ.1)⁻¹ =
        artinGaloisDef_1108 ℚ γ.1 * (artinGaloisDef_1108 ℚ δ.1 * _ * artinGaloisDef_1108 ℚ δ.1⁻¹) * artinGaloisDef_1108 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.matrix_eq_lem_940, mul_assoc])) }
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := finrankDef_12 k linear_recurrence_eq_lem_476.2.1 Γ {x | MatrixLinearReductionNs D (2 ^ a * Z) x} {q : Fin 2 × CoreArithmeticNs1920 D.n ℚ // SchemesCurvesNs922 D B (t q.1) q.2} (·.1.1)
    (fun q => artin_galois_iff_lem_86 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := mvpoly_poly_le_of_submodule_lem _ _ q.2
      obtain ⟨z, -, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (coreArithmeticDef_2204 _ a3.1).2.2.1 x m.1
      have r := (complexAnalyticDef_134 _).2.2.2.2 B _ q.2
      have r := (matrix_linear_eq_lem_10362 r.1 r.2.1).1
      have cm : Commute (artin_galois_iff_lem_86 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [matrix_linear_ne_zero_lem_38 _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← matrix_linear_mem_lem_1776], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, witt_subspace_eq_lem_336, a3⟩, polynomial_rings_le_lem_1128⟩ := IsFinrankHasSumSumExistsPred _ h h1 (matrix_linear_mem_lem_2484 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, witt_subspace_eq_lem_336.trans p1, a3⟩, e⟩, rfl, _, a2, (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans
        (matrix_eq_lem_2850 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (matrix_linear_le_lem_2120 h2.1 _)).trans (polynomial_rings_le_lem_1128 v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q witt_subspace_eq_lem_336 x m d => by
      have r := fun i => (complexAnalyticDef_134 _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := combinatoricsGraphDef_234 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (matrix_linear_mem_lem_2484 (mvpolyPolyDef_720 _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨core_arithmetic_le_lem_5742.1, core_arithmetic_le_lem_5916 i⟩, ?_, core_arithmetic_le_lem_5742.1, core_arithmetic_le_lem_5742.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 linear_recurrence_eq_lem_476.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(witt_subspace_eq_lem_336 0).1, (witt_subspace_eq_lem_336 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (witt_subspace_eq_lem_336 i).1.subst (motive := fun z => SchemesCurvesNs922 D B (t z) _) (q i).2) ⟨⟨matrix_linear_mem_lem_2484 x1.1 core_arithmetic_iff_lem_736, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans core_arithmetic_iff_lem_736, z.2⟩⟩, core_arithmetic_le_lem_5916, h, h1, fun i => (witt_subspace_eq_lem_336 i).2⟩,
    fun γ m => ⟨matrixLinearDef_900 γ m, fun _ => matrix_linear_eq_lem_10338 (v.1 m), fun x n e => congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem card_abs_eq_lem_4 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ.1 * q.1.2 * matrixMatrixDef_106 γ.1⁻¹) * _ = _
      rw [matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_926, matrix_eq_lem_926, mul_assoc, (matrix_linear_eq_lem_8980 γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := mvpoly_poly_le_of_submodule_lem _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, deriv_norm_le_lem_10 cn u1 core_arithmetic_eq_lem_20322, fun x m => (core_arithmetic_eq_lem_20322 x m).1.trans (Nat.cast_le.2 linear_recurrence_eq_lem_476.2.2), fun i l m x n z => wittMvpolyPolyDef_84 ⟨(i, l), m⟩ x n fun _ => mvpolyPolyDef_720 _ _ _ z⟩
end PureShimura.MatrixLinearNs1676.Std
