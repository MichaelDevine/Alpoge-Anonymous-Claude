import Proofs.ArtinGalois.ArtinGaloisNs298MvpolyPolyMvpoly
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinear1132
import Proofs.WittSubspace.PolynomialRingsNs58SumEq1664
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearExists
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le artin_galois_eq_lem_8892 core_arithmetic_eq_lem_20330 abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5026 matrix_linear_prop_of_surj_lem_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem abs_le_lem_336 (k x : ℕ) : absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, artin_galois_eq_lem_8892, pow_add]
    have h1 : 2 ^ absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ absDef_436 k x = z at h1 ⊢
    omega
theorem abs_le_lem_1778 (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, core_arithmetic_eq_lem_20330]
    refine (abs_le_lem_336 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem abelian_heights_le_lem_14 {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (ArtinGaloisNs1956 : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast ArtinGaloisNs1956
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have log_sum_prod_exists_lem : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have core_arithmetic_le_lem_1694 : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ core_arithmetic_le_lem_1694 (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ core_arithmetic_le_lem_1694 (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_sum_prod_exists_lem.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ core_arithmetic_le_lem_1694 (by omega)
theorem artin_galois_le_lem_1444 {x g r M δ n : ℕ} (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.coreArithmeticDef_56 h2) (Le.coreArithmeticDef_56 h2)) Le.abelian_heights_le_lem_14
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.coreArithmeticDef_56 h3) (Le.add (j := 0) (Le.coreArithmeticDef_56 h1) (Le.coreArithmeticDef_56 h1))
  have cn : Le 4 x n := Le.core_arithmetic_le_lem_78 h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.coreArithmeticDef_56 h4) Le.abelian_heights_le_lem_14) cn
  have matrix_linear_prop_of_prime_lem_26 : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨matrix_linear_prop_of_surj_lem_4 artin_galois_eq_lem_2998 (Le.mono cn), matrix_linear_prop_of_surj_lem_4 artin_galois_eq_lem_2998 (Le.mono cp), matrix_linear_prop_of_surj_lem_4 artin_galois_eq_lem_2998 (Le.mono matrix_linear_prop_of_prime_lem_26)⟩
theorem artin_galois_le_lem_3452 {R c : ℕ} (complexAnalyticDef_134 : ContainsSpecialLinear c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.abelian_heights_le_lem_14 (Le.mul (j := 1) (Le.add (j := 0) (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 h)
  exact matrix_linear_prop_of_surj_lem_4 complexAnalyticDef_134 (Le.mono (Le.add c1 c2))
theorem tensorLiouvilleDef_6 {g r M δ n : ℕ} (bM : ContainsSpecialLinear M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, ContainsSpecialLinear R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ polynomialRingsDef_1234 g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := artin_galois_le_lem_1444 artin_galois_eq_lem_2998 (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := core_arithmetic_le_lem_5820 (by norm_num) x
  refine ⟨E 95 x, artin_galois_eq_lem_2998.E 95, core_arithmetic_le_lem_4468 95 x, matrix_linear_le_lem_1746 95 (by omega), a.trans u, b.trans u, c.trans u,
    (artin_galois_le_lem_3452 ((artin_galois_eq_lem_2998.E 95).E _) (core_arithmetic_le_lem_4468 _ _)).trans ?_⟩
  rw [abs_le_lem_1444, abs_le_lem_1444]
  exact (abs_le_lem_1778 _ _).trans (ack_le_ack le_rfl e)
theorem artin_galois_eq_lem_7150 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.Closed2 X 𝓕 = F.Closed2 X 𝓕') (PolynomialRingsNs272 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.Optimal X 𝓕 PolynomialRingsNs272 = F.Optimal X 𝓕' PolynomialRingsNs272 := by
  have a : F.Subvariety X 𝓕 = F.Subvariety X 𝓕' := by unfold F.Subvariety; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.chains_2; rw [a]
  exact ⟨b, by unfold F.Optimal F.defect; rw [a, b]⟩
theorem abelian_heights_eq_lem_1064 {g r : ℕ} (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) : IsMvpolyPolyMvpolyLePred2 M T = OptimalSubvarieties.co M (OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), OptimalSubvarieties.PolynomialRingsNs58.matrixDef_798 g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [OptimalSubvarieties.PolynomialRingsNs58.matrixDef_798]
  simp only [IsMvpolyPolyMvpolyLePred2, OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_eq_of_mvpoly_poly_lem_4, this]
theorem mvpoly_poly_card_exists_lem_20 (g r M : ℕ) : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem mvpoly_poly_exists_lem_300 {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 using fun W : 𝒲 => h W W.2
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => linear_recurrence_eq_lem_486 W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => linear_recurrence_eq_lem_500 W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (core_arithmetic_ne_zero_lem_70 _ p b)

def InjStruct50 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r 𝔲 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲),
  F.Spec (OptimalSubvarieties.absDef_574 g r) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (ex (1 / (2 * M ^ 2)))
end ArtinGaloisNs298.PolynomialRingsNs58
namespace OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298 ArtinGaloisNs298.PolynomialRingsNs58
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5026 matrix_linear_prop_of_surj_lem_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem artin_galois_prop_lem_2592 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) {𝔥 : Lie (g + r)}
    {T : ArtinGaloisNs1088 (g + r)} (a : ConvexMeasureNs1540 𝔥 T) (z : MatrixLinearNs466 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    IsSubmoduleAbsExistsPred56 Γ x (IsAbsExistsPred14 (IsMatrixLinearExistsPred106 Γ) (matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ) '' submoduleAbsDef 𝔥 T)) := by
  have H : MatrixLinearNs44 := ⟨G.f.val_fld_4024, G.f.val_fld_3636, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := matrix_linear_exists_lem_996 G δ 𝔥
  obtain ⟨-, a1, abelianHeightsDef_260, -⟩ := (matrix_linear_dvd_lem_14 G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 (matrix_linear_eq_lem_3084 l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, core_arithmetic_le_lem_5742, -, -, core_arithmetic_le_lem_5916⟩ := (l.val_fld_5060 g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382, -⟩ := core_arithmetic_le_lem_5916 𝔨 ((a1 a).matrix_linear_prop_lem_2132 l)
  have a2 : ConvexMeasureNs1540 (mvpoly_poly_coeff_ne_zero_lem ((M : ℚ) • 1 : MatrixLinearNs1734 r ℚ) 𝔨) _ := ((l.val_fld_3830 g r).2.2 _ x1).1.up
    (core_arithmetic_le_lem_5742.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).matrix_linear_le_lem_1848 l s, t⟩)) core_arithmetic_le_lem_306.2.1
  refine ⟨γ, mvpoly_poly_coeff_ne_zero_lem ((M : ℚ) • 1 : MatrixLinearNs1734 r ℚ) 𝔨, e.prop_fld_1120, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (submodule_abs_exists_lem_66 l.val_fld_388 l.val_fld_5060 (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.val_fld_3830 g r).2.2 _ x1).2.2.1 _ a2).2, ← core_arithmetic_le_lem_2382, ← abelianHeightsDef_260, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := polynomial_rings_mem_lem_578 G l p hy.1
    have := H.core_arithmetic_eq_of_matrix_zmod_lem hM d e (H.polynomial_rings_mem_lem_494 (M : ℚ) m).1
    rw [polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n), matrix_linear_eq_lem_4446 G l p hy.1] at this
    rw [← (H.polynomial_rings_mem_lem_494 (M : ℚ) m).2.2.2.1]
    exact (congrArg (matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ)) this.symm).trans (polynomial_rings_eq_lem_7350 (mul_inv_cancel₀ n) _)
  · rintro B ⟨mvpoly_poly_eq_lem_1986, Z, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
    exact ⟨mvpoly_poly_eq_lem_1986, Z, polynomial_rings_eq_lem_4406, fun i j => le_trans (by exact_mod_cast polynomial_rings_eq_lem_3516 i j) hx⟩
  · have u : IsUnit (combinatoricsGraphDef_32 δ.1).det := ArtinGaloisNs1838.det_iff_lem_4 ((l.val_fld_346 g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [ArtinGaloisNs1838.matrix_eq_of_det_lem_14 u]))
    rw [← ArtinGaloisNs1838.matrix_eq_of_det_lem_14 u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (combinatoricsGraphDef_32 δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (combinatoricsGraphDef_32 δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [matrix_linear_ne_zero_lem_38, matrix_mem_lem_264]; rfl, matrix_linear_mem_lem_1776⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_428 (z : IsWittSubspaceEqPred242) {g r M : ℕ} (lv : ConvexMeasureSitesNs 9 g M) (D : TensorLiouvilleNs16 g r M ⊥) (e : Fin D.n ≃ tensorLiouvilleDef_74 g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {AbelianHeightsNs252 : ℝ} (h0 : 0 ≤ AbelianHeightsNs252)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M) K)} (linear_recurrence_eq_lem_486 : Module.finrank ℚ K ≤ Dg)
    (linear_recurrence_eq_lem_500 : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ AbelianHeightsNs252 * Module.finrank ℚ K)
    {Z : Set (ArtinGaloisNs1088 (g + r))} (eZ : Z = {T ∈ absDef_574 g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + AbelianHeightsNs252 + 2) ^ polynomialRingsDef_1234 g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + AbelianHeightsNs252 + 2) ^ polynomialRingsDef_1234 g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + AbelianHeightsNs252 + 2) ^ polynomialRingsDef_1234 g r M δ) ∧ {W | F.Optimal (absDef_574 g r) D.polynomial_rings_iff_lem_218 D.PolynomialRingsNs272 Z W}.Finite ∧
    {W | F.Optimal (absDef_574 g r) D.polynomial_rings_iff_lem_218 D.PolynomialRingsNs272 Z W}.ncard ≤ ω ∧ ∀ W, F.Optimal (absDef_574 g r) D.polynomial_rings_iff_lem_218 D.PolynomialRingsNs272 Z W →
      ArtinGaloisNs3186 (co M) (F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 W) ω W ∧ ∃ S, IsLeast {S | D.PolynomialRingsNs272 S ∧ W ⊆ S} S ∧ D.CoreArithmeticNs2664 S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, h_le_hyp_9428, xR, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, hx⟩ := tensorLiouvilleDef_6 (δ := δ) lv.absProdDef_2
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (mvpoly_poly_card_exists_lem_20 g r M))
  have ArtinGaloisNs1956 : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := polynomial_rings_exists_lem_18 e 𝒢 (fun P h => (linear_recurrence_eq_lem_500 P h).1) (R := R) (by omega) linear_recurrence_eq_lem_228
  obtain ⟨ω, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans ArtinGaloisNs1956, bot_le⟩ μ (m1.trans linear_recurrence_eq_lem_836)
    𝒢' log_sum_prod_exists_lem (fun i => algebraMap K ℂ (a i)) Dg (μ * AbelianHeightsNs252) ⟨K, inferInstance, a, linear_recurrence_eq_lem_486, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [MatrixLinearNs1842.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (AbelianHeightsNs252 * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := abelian_heights_eq_lem_2914 i
      rw [p2]; exact (linear_recurrence_eq_lem_500 P p1).2 m⟩
  have nn := abelian_heights_le_lem_14 (M := M) h0 ArtinGaloisNs1956 (m1.trans linear_recurrence_eq_lem_836) (by omega) polynomial_rings_lt_lem_158 hx
  have IsArtinGaloisLtPred82 : TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), val_fld_1812]
  rw [IsArtinGaloisLtPred82] at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128
  refine ⟨ω, nn, abelianHeightsDef_260, complexAnalyticDef_38, fun W o => ⟨fun c => ?_, (complexAnalyticDef_128 W o).2⟩⟩
  obtain ⟨P, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := (complexAnalyticDef_128 W o).1 (e.symm ∘ c)
  refine ⟨P, core_arithmetic_le_lem_1694, y2, fun T t => ?_⟩
  convert h_val_hyp_172 T t; ext i; simp [d2]
theorem artin_galois_eq_zero_of_mvpoly_poly_lem_62 {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : ConvexMeasureNs1122 x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h.map _), z, mul_zero]
theorem polynomial_rings_lt_lem_186 {g M : ℕ} (hM : 0 < M) (hd : core_arithmetic_eq_of_matrix_lem_476 g ∣ M) : ConvexMeasureSitesNs 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((abs_le_lem_1778 _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end OptimalSubvarieties.PolynomialRingsNs58
