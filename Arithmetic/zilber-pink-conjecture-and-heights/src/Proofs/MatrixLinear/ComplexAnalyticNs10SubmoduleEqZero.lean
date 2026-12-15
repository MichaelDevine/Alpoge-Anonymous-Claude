import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.MatrixLinear.WMatrixLinearNs2044
import Proofs.MatrixLinear.MatrixLinearNs2794MatrixLinearExists
import Proofs.CoreArithmetic.MatrixLinearNs310ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs248IntegralExists
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinear394
import Proofs.MatrixLinear.JSqrtMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W.ComplexAnalyticNs10
open Matrix PureShimura PureShimura.CoreArithmeticNs3740 PureShimuraBounds.MatrixLinearNs310
open PureShimura.W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs SchemesCurvesNs450 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMvpolyPolyExistsPred54)
open PureShimuraBounds.K (coreArithmeticDef_2880 CoreArithmeticNs1070 absDef)

def IsSubmoduleEqZeroPred : Prop := ∀ (D₀ : PolynomialRingsNs280) y₀ (s : CoreArithmeticNs1920 D₀.n ℚ) P₀ n R, ArtinGaloisNs818 D₀ R → n ≤ R → IsArtinGaloisEqPred1018 ℝ R y₀ → MatrixLinearNs1734 R s → IsPolynomialRingsNeZeroPred D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * s = s * ω) → CoreArithmeticNs90 D₀ P₀ → (∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, artin_galois_iff_lem_86 s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : PolynomialRingsNs280) ι (Y : ℕ) (t : CoreArithmeticNs1920 D.n ℚ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) → ∀ l α, N.MatrixLinearNs34 D α → l * α = α * artin_galois_iff_lem_86 t → MatrixLinearNs92 D l (α *ᵥ coreArithmeticDef_224 ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.ComplexAnalyticNs154 f →
  (∀ x ∈ SchemesCurvesNs450 D l, norm_integral_eq_of_measurable_lem D k f x ≤ 1) → ∀ x ∈ SchemesCurvesNs450 D l, MatrixLinearReductionNs D Z x →
    ∃ x' ∈ SchemesCurvesNs450 D l, MatrixLinearReductionNs D ((Y + 2) ^ A 892 R) x' ∧ norm_integral_eq_of_measurable_lem D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * norm_integral_eq_of_measurable_lem D k f x'

theorem matrix_linear_eq_lem_4540 (nd : MatrixLinearNs310.WittSubspaceNs386) (core_arithmetic_le_lem_4224 : MatrixLinearNs310.zmodDef_58) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) : IsSubmoduleEqZeroPred := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' complexAnalyticDef_134 e c' u α a e' v Z k f
  have b := h.1
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := MatrixLinearNs2794.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (artin_galois_iff_lem_86 s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show IsCombinatoricsGraphLePred60 (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := MatrixLinearNs248.ideal_prime_eq_lem_30 D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ complexAnalyticDef_134 m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := MatrixLinearNs248.matrix_linear_eq_lem_13502 D _ _ _ u P₂ α a e' i₂ r₂
  have dt := complexAnalyticDef_134.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (matrixDef_390 D.n) f (core_arithmetic_le_lem_4224 _ _ (absDef (coreArithmeticDef_2880 b) _ 891)) (Nat.cast_le.2 (by
    unfold matrixDef_390 MatrixLinearNs2372.N.zmodZmodDef; exact absDef (coreArithmeticDef_2880 b) _ 891)) (coreArithmeticDef_2634 matrix_linear_exists_lem_470 sqrtNormIntegralDef _) (absDef (coreArithmeticDef_2880 b) _ 891) (matrix_linear_iff_lem_946 _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((core_arithmetic_le_lem_6684 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by omega))).trans_eq (congrArg _ ArtinGaloisNs2270.core_arithmetic_le_lem_2860))

theorem matrix_exists_lem_238 {n : ℕ} : artin_galois_iff_lem_86 (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : IsSubmoduleEqZeroPred) {D₀ : PolynomialRingsNs280} {n R : ℕ} (a : ArtinGaloisNs818 D₀ R) (l : n ≤ R)
include h a l
theorem core_arithmetic_eq_lem_3978 (s₀ : IsPolynomialRingsNeZeroPred D₀) (D : PolynomialRingsNs280) (ι) (X Z k : ℕ) (f) (s : IsPolynomialRingsNeZeroPred D) (l' : D.n ≤ n) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4 D₀ D ι X X) (linear_recurrence_eq_lem_476 : 0 < k) (m : f ∈ D.IsNormAbsExistsPred8)
    (b : ∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k f y ≤ 1) (x) (t : MatrixLinearReductionNs D Z x) :
    ∃ y, MatrixLinearReductionNs D ((X + 2) ^ A 892 R) y ∧ norm_integral_eq_of_measurable_lem D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * norm_integral_eq_of_measurable_lem D k f y := by
  have sumDef_200 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have artinGaloisDef_260 : N.MatrixLinearNs34 D (1 : CoreArithmeticNs1920 D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => CoreArithmeticNs3752.poly_coeff_nat_deg_eq_lem ?_) s₀ sumDef_200 (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.mvpoly_poly_eq_lem_1376 W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [matrix_exists_lem_238, one_mulVec])⟩) D ι X 1 s l' complexAnalyticDef_134
    (by simp) (by simp) 1 1 artinGaloisDef_260 (by rw [matrix_exists_lem_238]) ⟨⟨artinGaloisDef_260, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact complexAnalyticDef_134.2.2.2.1 _ sumDef_200⟩ Z k f linear_recurrence_eq_lem_476 m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem core_arithmetic_eq_lem_9206 (complexAnalyticDef_134 : MatrixLinearNs1676.IsSubmoduleExistsPred8) (hk : MatrixLinearNs1676.IsMatrixLinearEqPred678) {y₀ t₀} (c : CoreArithmeticNs3740.CutOutInWeight D₀ y₀ t₀) (ay : IsArtinGaloisEqPred1018 ℝ R y₀) (sq : ∀ i, MatrixLinearNs1734 R (t₀ i)) (D : PolynomialRingsNs280) (ι X t) (s : IsPolynomialRingsNeZeroPred D)
    (l' : D.n ≤ n) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι X X) (e : W.WittSubspaceNs304 D ι t₀ t) (i : Fin 2) : MatrixLinearNs1676.IsMatrixLinearExistsPred22 (A 892 R) D X t i := by
  intro B Z k f linear_recurrence_eq_lem_476 hf u mvpoly_poly_le_of_submodule_lem x m IsMvpolyPolyCardExistsPred10 mvpolyPolyDef_720
  obtain ⟨_, _, -, hB⟩ := complexAnalyticDef_134 D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := q B u mvpoly_poly_le_of_submodule_lem
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := mvpoly_poly_le_of_submodule_lem
  have mvpoly_poly_tot_deg_exists_lem_18 : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artin_galois_iff_lem_86 α) := connectedComponentIn_subset {g : CoreArithmeticNs1920 D.n ℝ | CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g} 1 g
  have h_step_hyp_27058 : artin_galois_iff_lem_86 u * artin_galois_iff_lem_86 α = artin_galois_iff_lem_86 α * artin_galois_iff_lem_86 (t i) := by rw [← MatrixLinearNs1676.matrix_linear_eq_lem_1682, ← MatrixLinearNs1676.matrix_linear_eq_lem_1682, eα]
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.matrix_linear_eq_lem_14106.1 c.matrix_linear_eq_lem_14106.2.2.2 (c.inv i).2.2.1 ⟨p2, core_arithmetic_ne_zero_lem_70, MatrixLinearNs1676.matrix_linear_eq_of_submodule_lem_134 D₀ P p1⟩ matrix_linear_le_lem_512 D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ mvpoly_poly_tot_deg_exists_lem_18.1 h_step_hyp_27058 ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 wittMvpolyPolyDef_84).1, by rw [← MatrixLinearNs1676.matrix_linear_eq_lem_1682, core_arithmetic_eq_lem_20322, matrix_exists_lem_238], by
      rw [mulVec_mulVec, h_step_hyp_27058, ← mulVec_mulVec]; exact congrArg _ ty, mvpoly_poly_tot_deg_exists_lem_18.2 _ (b.2.2.2.1 _ c.matrix_linear_eq_lem_14106.2.2.2)⟩ Z k f linear_recurrence_eq_lem_476 hf IsMvpolyPolyCardExistsPred10 x m mvpolyPolyDef_720

end PureShimuraBounds.W.ComplexAnalyticNs10
