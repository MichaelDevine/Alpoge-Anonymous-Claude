import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.ArtinGalois.CoreArithmeticCalculusNsExistsPred80
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.ArtinGalois.ArtinGaloisNs1886AbsExists402

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.CoreArithmeticCalculusNs
open Matrix Module PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 CoreArithmeticNs3204 CoreArithmeticNs3752 CardStruct)
open ArtinGaloisNs1886 (matrix_linear_le_lem_944 matrix_linear_le_lem_414)
section
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def IsArtinGaloisLePred8 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AlgClosureLoc10) [NumberField k] ξ, IsArtinGaloisEqPred1890 C y k ξ → C.ArtinGaloisNs846 k y' → H.ConvexMeasurePermNs D y (A ^ c) ∨
  ConvexMeasureNs1494 k (fun O => H.ArtinGaloisNs2700 C y O ∨ (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y')) O ∧ y' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y})) (ht ξ / A + A ^ c)
def IsFinrankLePred88 (c : ℝ) : Prop := ∀ y (k : AlgClosureLoc10) [NumberField k] ξ (t : ℝ), IsArtinGaloisEqPred1890 C y k ξ → ConvexMeasureNs1494 k (H.ArtinGaloisNs2700 C y) t →
  ht ξ ≤ c * (discrFinrankLogDef_6 k + t + (finrank ℚ k : ℝ) ^ 2)
def ArtinGaloisNs2338 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k], C.ArtinGaloisNs846 k₀ y → k₀ ≤ k → C.ArtinGaloisNs846 k y' →
  CoreArithmeticNs1070 D (A ^ c) y y' ∨ ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + (A + finrank ℚ k) ^ c)
theorem ArtinGaloisNs2338.up {c c' : ℕ} (h : ArtinGaloisNs2338 C c) (l : c ≤ c') : ArtinGaloisNs2338 C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨V, M, a1, a2, a3, polynomial_rings_le_lem_1128.trans (pow_le_pow_right₀ (by linarith) l), polynomial_rings_le_lem_1056⟩)
  fun h => combinatorics_graph_le_lem_994 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open PureShimuraBounds PureShimuraBounds.PolynomialRingsNs274 in
theorem val_exists_lem_88 {R : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R) {ζ : ℂ} (h : PolynomialRingsNs410 R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, ArtinGaloisNs1728 O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := abs_lt_lem_418
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : PolynomialRingsNs410 (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 (by simp; omega) (by omega)) h (by omega)) ((K.coreArithmeticDef_2880 abs_lt_lem_418).matrix_linear_le_lem_32 0 4)
  have h2 : PolynomialRingsNs410 (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 (polynomial_rings_le_lem_1476 ((K.CoreArithmeticNs186.norm_le_lem_130 R ζ h).2.2.2.1 σ) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) h1
    (ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) ((K.coreArithmeticDef_2880 abs_lt_lem_418).matrix_linear_le_lem_32 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.CoreArithmeticNs186.norm_le_lem_130 R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.CoreArithmeticNs186.norm_le_lem_130 _ _ (poly_coeff_nat_deg_ne_zero_lem h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem abs_sum_eq_lem_10 {a κ W c₁ B c g q e : ℕ} (linear_recurrence_eq_lem_486 : κ ≤ B) (abelianHeightsDef_260 : W ≤ B) (l1 : c₁ ≤ B) (mvpoly_poly_eq_lem_1986 : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) linear_recurrence_eq_lem_486, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have core_arithmetic_eq_lem_23628 := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] PureShimuraBounds.A
theorem card_le_lem_478 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (m0 : MatrixLinearNs14) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
    {A : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear A) (s : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D A) (matrix_linear_exists_lem_470 : PureShimuraBounds.MatrixLinearNs2236.IsCardExistsPred38 D A) (pt : PureShimuraBounds.MatrixLinearNs2236.IsAbsExistsPred154 D A) :
    ∃ κ ≤ PureShimuraBounds.A 99 A, ∃ R : Set (IsPolynomialRingsEqPred490 D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.CoreArithmeticNs236 U y → D.SchemesCurvesNs30 U X →
      ∃ x ∈ D.submoduleAbsDef U y, ∃ t, MatrixLinearNs946 D U t x ∧ ∃ Q : Finset (IsPolynomialRingsEqPred490 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.SchemesCurvesNs244 σ y y u → ∃ x' ∈ Q, ∃ v, C.SchemesCurvesNs244 σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, artin_galois_le_lem_820⟩ := matrix_linear_exists_lem_470
  have matrix_linear_le_lem_2088 := fun P a P' b => MatrixLinearNs160.matrix_linear_prop_lem_468 abs_lt_lem_418 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 prod_mem_of_submodule_lem_12 s (artin_galois_le_lem_820 P a).1 (artin_galois_le_lem_820 P' b).1 ((artin_galois_le_lem_820 P a).2 P' b) ((artin_galois_le_lem_820 P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := ArtinGaloisNs1886.abs_exists_lem_402 abs_lt_lem_418 s tb
  have : A ≤ A := le_rfl
  have : PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 99 A := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  generalize PureShimuraBounds.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.PolynomialRingsNs6 P c y}, re, fun y ⟨P, hP, hr⟩ U X convexMeasureDef_126 de => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := (artin_galois_le_lem_820 P hP).1 U y X hr convexMeasureDef_126.1 de
  obtain ⟨y₁, w, core_arithmetic_eq_lem_13896⟩ := t1 D t U y X v pt convexMeasureDef_126.1 ⟨de.1, coreArithmeticDef_584⟩
  choose! Q IsZmodLePred10 hQ using fun P' b => matrix_linear_le_lem_2088 P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr convexMeasureDef_126 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast core_arithmetic_eq_lem_15176 p q
  refine ⟨y₁, w, _, core_arithmetic_eq_lem_13896, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ IsZmodLePred10).trans (ArtinGaloisNs1886.card_le_of_matrix_lem_2 le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := t2 D _ σ y u U _ y₁ mk convexMeasureDef_126 w core_arithmetic_eq_lem_13896
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (polynomial_rings_le_lem_1128 ▸ tr) r'⟩, _, ((m0 D (matrixLinearDef_1564 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem artin_galois_le_of_log_card_lem (wt : CoreArithmeticNs3752) (h0 : CardStruct) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (val_lt_lem_128 : IsFinrankExistsPred106) (m0 : MatrixLinearNs14) (hK : K) (mkPlacedTensor : IsMatrixLinearEqPred1416) (matrixDetMatrixDef_20 : MixedShimuraBounds.IsFinrankSumLePred) {S : WittSubspaceNs1120} {D : PolynomialRingsNs280}
    {c₂ : ℝ} {N W : ℕ} (sz : IsFinrankLePred88 (S.C D) c₂) (MatrixLinearNs996 : 0 < N) (un : ∀ O σ, ArtinGaloisNs1728 O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k] b (Q : Finset (IsPolynomialRingsEqPred490 D.n ℝ))
      (A A' B q : ℝ), (S.C D).ArtinGaloisNs846 k₀ y → k₀ ≤ k → (S.C D).ArtinGaloisNs846 k y' → D.CoreArithmeticNs236 b x → y ∈ D.submoduleAbsDef b x →
      (∀ σ u, (S.C D).SchemesCurvesNs244 σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).SchemesCurvesNs244 σ x x' v) →
      (∀ x' (k : AlgClosureLoc10) [NumberField k] ξ, IsArtinGaloisEqPred1890 (S.C D) x k ξ → (S.C D).ArtinGaloisNs846 k x' → ConvexMeasureNs1494 k (fun O => H.ArtinGaloisNs2700 (S.C D) x O ∨
        (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 x)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 x')) O ∧ x' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef b x) ∨
        ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have abs_ne_zero_lem_140 := @core_arithmetic_prop_of_tendsto_lem_2 D
  set C := S.C D with hC
  obtain ⟨ComplexAnalyticNs18, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have abelianHeightsDef_526 : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ IsCoreArithmeticLePred110 i' core_arithmetic_eq_lem_9912 hy hQ sum_mem_of_ideal_lem_10 A1 PolynomialRingsNs498 constantZero hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := core_arithmetic_eq_lem_9912.1.1
  let ρ := fun z => IsMvpolyPolyCoeffNeZeroPred (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := core_arithmetic_eq_lem_14220 m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, matrix_linear_iff_lem_146 h m'⟩
  have MatrixLinearNs1222 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have CoreArithmeticNs3954 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((MatrixLinearNs1222 σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ CoreArithmeticNs3954
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, polynomial_rings_eq_lem_3844⟩ := core_arithmetic_le_lem_3998 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : AlgClosureLoc10) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.ArtinGaloisNs846 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg abelianHeightsDef_526 (matrix_linear_exists_lem_1318 _)) PolynomialRingsNs498) constantZero
  have R : ∀ (E : AlgClosureLoc10) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      ConvexMeasureNs1494 E (fun O => H.ArtinGaloisNs2700 C x O ∨ IsAbelianHeightsExistsPred94 (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine combinatorics_graph_le_lem_994 (sum_mem_of_ideal_lem_10 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((artin_galois_iff_lem_52 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (ComplexAnalyticNs18.model.ne x hx) fun _ => rfl).2.trans ?_) PolynomialRingsNs498) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (ComplexAnalyticNs18.model.ne x hx) fun _ => rfl).1 abelianHeightsDef_526
  have matrix_linear_prop_of_prime_lem_26 : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast polynomial_rings_eq_lem_3844.trans d₁) (mul_le_mul (Nat.cast_le.2 (core_arithmetic_le_lem_3998 IsCoreArithmeticLePred110).2) ((le_add_of_nonneg_right zero_le_one).trans matrix_linear_prop_of_prime_lem_26)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := matrixDetMatrixDef_20 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ CoreArithmeticNs3204 k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ CoreArithmeticNs3954 σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := MatrixLinearNs1222 σ a
    rw [← e] at h ne ⊢
    exact combinatorics_graph_le_lem_994 (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (combinatorics_graph_le_lem_994 (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have matrix_linear_eq_lem_9940 : ht ξ ≤ |c₂| * (discrFinrankLogDef_6 k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg log_le_lem_464 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ CoreArithmeticNs3204 k₀ (ρ x) \ {ρ x}))) le_rfl).trans matrix_linear_prop_of_prime_lem_26) t0
    linarith
  let MatrixLinearNs1282 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, convexMeasureDef_830, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, MatrixLinearNs1282 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, MatrixLinearNs1282 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨matrix_linear_mem_lem_1776, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (matrix_linear_mem_lem_1776.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have matrix_linear_eq_lem_662 := (wt k).1 _ (T.filter fun η => ∃ σ, MatrixLinearNs1282 σ ∧ η = fun i => σ (ρ x i)) (fun η => IsAbelianHeightsExistsPred94 (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, ArtinGaloisNs1728 O σ ∧ MatrixLinearNs1282 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := matrix_linear_iff_lem_146 s.1 m
      obtain ⟨E, _, l, IsConvexMeasureEqPred148, core_arithmetic_eq_lem_15772⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨CoreArithmeticNs3954 τ fun a ha => h a (IsCoreArithmeticLePred110 ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (IsConvexMeasureEqPred148.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le convexMeasureDef_830)))))) (combinatorics_graph_le_lem_994 (R E (IsCoreArithmeticLePred110.trans l)
          (fun i => core_arithmetic_eq_lem_15772 (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => core_arithmetic_eq_lem_15772 (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := core_arithmetic_eq_lem_14220 m0 s.1 hx hx (o.symm.trans e)
      exact abs_ne_zero_lem_140 val_lt_lem_128 m0 hK mkPlacedTensor core_arithmetic_eq_lem_9912 hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 wt matrix_linear_eq_lem_662 ((wt k).2.1 N MatrixLinearNs996) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (abelian_heights_le_lem_14 abelianHeightsDef_526 (abs_nonneg _) (abs_nonneg _) (by linarith) A1 constantZero log_le_lem_464 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' matrix_linear_eq_lem_9940))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans convexMeasureDef_830)).trans_eq (by ring)

theorem artin_galois_prop_lem_1144 (wt : CoreArithmeticNs3752) (h0 : CardStruct) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (val_lt_lem_128 : IsFinrankExistsPred106)
    (m0 : MatrixLinearNs14) (hK : K) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (mkPlacedTensor : IsMatrixLinearEqPred1416) (matrixDetMatrixDef_20 : MixedShimuraBounds.IsFinrankSumLePred) {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {β c₁ c₂ : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear β)
    (s : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D β) (matrix_linear_exists_lem_470 : PureShimuraBounds.MatrixLinearNs2236.IsCardExistsPred38 D β) (pt : PureShimuraBounds.MatrixLinearNs2236.IsAbsExistsPred154 D β) (az : PureShimuraBounds.PolynomialRingsNs410 β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (sqrtNormIntegralDef : c₂ ≤ β) (sum_mem_of_ideal_lem_10 : IsArtinGaloisLePred8 (S.C D) c₁) (sz : IsFinrankLePred88 (S.C D) c₂) : ∃ c ≤ PureShimuraBounds.A 120 β, ArtinGaloisNs2338 (S.C D) c := by
  obtain ⟨κ, linear_recurrence_eq_lem_486, R, hR, suppCoeffSumDef_2⟩ := card_le_lem_478 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 prod_mem_of_submodule_lem_12 m0 t1 t2 (S.C D) abs_lt_lem_418 s matrix_linear_exists_lem_470 pt
  obtain ⟨M, M0, MatrixLinearNs328, un⟩ := val_exists_lem_88 abs_lt_lem_418 az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have abelianHeightsDef_260 : W ≤ PureShimuraBounds.A 99 β := hW.trans_le (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have la := artin_galois_le_of_log_card_lem wt h0 f1 val_lt_lem_128 m0 hK mkPlacedTensor matrixDetMatrixDef_20 (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : PureShimuraBounds.A 99 β ≤ PureShimuraBounds.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * PureShimuraBounds.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ PureShimuraBounds.A 120 β := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  replace l1 : c₁ ≤ PureShimuraBounds.A 99 β := PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred l1
  have mvpoly_poly_eq_lem_1986 : 1 ≤ PureShimuraBounds.A 99 β := PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
  generalize PureShimuraBounds.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k],
      (S.C D).ArtinGaloisNs846 k₀ y → k₀ ≤ k → (S.C D).ArtinGaloisNs846 k y' → ∀ b (N : ℕ), D.CoreArithmeticNs236 b y → b ≤ D.submoduleDef_14 y → D.SchemesCurvesNs30 b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (IsPolynomialRingsEqPred490 D.n ℚ) < finrank ℚ b + j → CoreArithmeticNs1070 D (A ^ c) y y' ∨
        ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), abs_sum_eq_lem_10 (g := (3 * (2 * B + 1) ^ 2) ^ j) linear_recurrence_eq_lem_486 abelianHeightsDef_260 l1 mvpoly_poly_eq_lem_1986 (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ IsCoreArithmeticLePred110 i' b N tb lb cont_sum_eq_lem_2 hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, IsZmodLePred10, hQ⟩ := suppCoeffSumDef_2 y hy b N tb cont_sum_eq_lem_2
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases matrix_linear_le_lem_2338 : H.ConvexMeasurePermNs D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, h_mem_hyp_1832, h_eq_hyp_106, matrix_linear_eq_lem_1834, hN'⟩ := matrix_linear_le_lem_2338
        obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_eq_lem_192 core_arithmetic_le_lem_6338 val_fld_3346 prod_mem_of_submodule_lem_12 tb lb w p h_mem_hyp_1832 h_eq_hyp_106 ne cont_sum_eq_lem_2 matrix_linear_eq_lem_1834
        refine (ih A A2 y hy y' k₀ k i₀ IsCoreArithmeticLePred110 i' _ _ s1 s2 witt_subspace_eq_lem_3180 ?_ (by have := Submodule.finrank_lt_finrank_of_lt witt_subspace_eq_lem_2272; omega)).imp
          (fun ⟨V, M, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨V, M, a1, a2, a3, polynomial_rings_le_lem_1128.trans (pow_le_pow_right₀ A1 (by omega)), polynomial_rings_le_lem_1056⟩)
          fun h => combinatorics_graph_le_lem_994 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_step_hyp_23128 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ IsCoreArithmeticLePred110 i' (((val_fld_3346 D b y).2 tb).1 x w)
        (WittSubspaceNs26.closed_eq_lem_28 w.2 ▸ WittSubspaceNs26.matrix_linear_mem_lem_1500 tb.1.1) hQ (fun x' E _ ξ h h' => (sum_mem_of_ideal_lem_10 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left matrix_linear_le_lem_2338)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, cont_sum_eq_lem_2, hN.trans (pow_le_pow_right₀ A1 (by omega)), WittSubspaceNs26.closed_eq_lem_28 w.2 ▸ h⟩)
          fun h => combinatorics_graph_le_lem_994 h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ matrix_linear_le_lem_944 A2 (le_trans (by exact_mod_cast IsZmodLePred10) (matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_step_hyp_23128 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_step_hyp_23128 _ p2) (by gcongr) (by positivity) (by positivity)) (matrix_linear_le_lem_944 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (matrix_linear_le_lem_414 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (IsPolynomialRingsEqPred490 D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ IsCoreArithmeticLePred110 i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (matrix_linear_lt_lem_352 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ IsCoreArithmeticLePred110 i' ⊥ 1 ⟨WittSubspaceNs26.submodule_eq_zero_lem_40 i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(artin_galois_iff_lem_52 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := combinatorics_graph_le_lem_1486 lv complex_analytic_eq_lem_634 (inv_mem hγ) h
  rwa [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at this

open PureShimuraBounds MixedShimuraBounds in
theorem artin_galois_eq_lem_3764 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (t2 : MatrixLinearNs352) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (pt : MatrixLinearNs1876.IsCoreArithmeticEqPred2108) : IsArtinGaloisEqPred386 := fun matrixDetMatrixDef_20 F S p polynomial_rings_prop_lem_664 sum_mem_of_ideal_lem_10 sz D R sd => by
  have g := p.matrixLinearDef_1292.toPolynomialRingsNs712
  have l : F R ≤ IsCombinatoricsGraphLePred60 F R := core_arithmetic_le_lem_5572 (m := 1) (n := 99) g (by norm_num) R
  have convexMeasureDef_642 := (core_arithmetic_le_lem_4074 g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := artin_galois_prop_lem_1144 a.wt a.h0 f1 x.lv x.core_arithmetic_le_lem_6338 x.val_fld_3436 x.val_fld_3346 x.complex_analytic_eq_lem_634 y.prod_mem_of_submodule_lem_12 y.conj y.m0 y.k y.t1 t2 matrix_linear_lt_lem_352 y.matrix_linear_eq_lem_11420 matrixDetMatrixDef_20 (le_trans sd.1 convexMeasureDef_642)
    (MatrixLinearNs1876.abs_le_lem_2226 (MatrixLinearNs1876.artin_galois_le_lem_1416 sd) convexMeasureDef_642) (PureShimura.MatrixLinearNs806.MatrixLinearNs160.ideal_le_lem_80 x.core_arithmetic_le_lem_6338 F g p.red D R _ sd le_rfl) (pt F g polynomial_rings_prop_lem_664 D R _ sd le_rfl) (artin_galois_le_lem_3056 n.ζ l) (n.r.trans l) l l
    (sum_mem_of_ideal_lem_10 D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((core_arithmetic_le_lem_4240 (n := 9 * 14) (by norm_num) _).trans ((artin_galois_le_lem_1066 g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (core_arithmetic_le_lem_2334 g (by omega))))))
end MixedShimura.CoreArithmeticCalculusNs
