import Proofs.MatrixLinear.AbAbs232
import Proofs.PolynomialRings.PolynomialRingsNs328MatrixLinearNs2450

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.Ab
open Matrix Complex PureShimura.L PureShimura.PolynomialRingsNs280 Filter
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 matrix_linear_prop_lem_28 convexMeasureDef_696 core_arithmetic_eq_zero_lem_696 matrix_linear_eq_of_matrix_lem_1010 matrix_eq_lem_502 core_arithmetic_eq_zero_lem_236 core_arithmetic_eq_lem_3660 matrix_eq_lem_2502)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2 polynomial_rings_prop_lem_12)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 matrix_iff_lem_2 core_arithmetic_iff_of_matrix_lem_22 core_arithmetic_le_lem_288)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

def core_arithmetic_eq_lem_17920 (y : IsPolynomialRingsEqPred490 D.n ℝ) (v : CoreArithmeticNs1920 D.n ℂ) : Bool → CoreArithmeticNs1920 D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * v * D.mvpoly_poly_coeff_ne_zero_lem y
theorem polynomial_rings_prop_lem_2038 {u v : CoreArithmeticNs1920 D.n ℂ} (h : D.WittSubspacePointsNs4 (u - v) y) : core_arithmetic_eq_lem_17920 y u = core_arithmetic_eq_lem_17920 y v := by
  rw [PolynomialRingsNs280.WittSubspacePointsNs4, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem matrix_linear_eq_lem_10014 (h : y ∈ D.X) (v : CoreArithmeticNs1920 D.n ℂ) : D.WittSubspacePointsNs4 (v - (core_arithmetic_eq_lem_17920 y v false + (1 - D.pm y) * core_arithmetic_eq_lem_17920 y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h)
  have b : D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y := core_arithmetic_eq_lem_3660 (matrix_eq_lem_502 (convexMeasureDef_696 h))
  have c : D.pm y * D.mvpoly_poly_coeff_ne_zero_lem y = 0 := (core_arithmetic_eq_zero_lem_236 (matrix_linear_eq_of_matrix_lem_1010 (convexMeasureDef_696 h))).2
  have d : D.mvpoly_poly_coeff_ne_zero_lem y * D.pm y = 0 := (matrix_eq_lem_2502 (A := D.artinGaloisDef_152 y) (X := matrix_linear_prop_lem_28 (D.artinGaloisDef_152 y)) (by
    simp only [matrix_linear_prop_lem_28, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [PolynomialRingsNs280.WittSubspacePointsNs4, core_arithmetic_eq_lem_17920]
  generalize D.pm y = m at *
  generalize D.mvpoly_poly_coeff_ne_zero_lem y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem matrix_linear_eq_lem_11874 (h : y ∈ D.X) {z : CoreArithmeticNs1920 D.n ℝ} (e : complexAnalyticDef_62 y y z = 0) : D.WittSubspacePointsNs4 (z.map ofReal) y := by
  have c : Commute (D.artinGaloisDef_152 y) (z.map ofReal) := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.mvpoly_poly_coeff_ne_zero_lem y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [PolynomialRingsNs280.WittSubspacePointsNs4, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h), show D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y from core_arithmetic_eq_lem_3660 (matrix_eq_lem_502 (convexMeasureDef_696 h))]
  simp
theorem matrix_linear_prop_lem_1580 {z : CoreArithmeticNs1920 D.n ℝ} {μ : ℝ} (h : AbelianHeightsNs314 μ ((2 : ℂ) • (core_arithmetic_eq_lem_17920 y (z.map ofReal) false + core_arithmetic_eq_lem_17920 y (z.map ofReal) true))) :
    AbelianHeightsNs314 μ (complexAnalyticDef_62 y y z) := fun i j => by
  have e : ∀ a w : CoreArithmeticNs1920 D.n ℝ, (2 : ℂ) • (N.CoreArithmeticNs322.injDef_100 (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.CoreArithmeticNs322.injDef_100 (ofRealHom.mapMatrix a)) +
      (1 - matrix_linear_prop_lem_28 (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * matrix_linear_prop_lem_28 (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.CoreArithmeticNs322.injDef_100, matrix_linear_prop_lem_28, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [core_arithmetic_eq_lem_17920, PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]
  refine Eq.trans ?_ (congrArg (fun A : CoreArithmeticNs1920 D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [core_arithmetic_eq_lem_20202]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem mvpolyPolyDef_420 {ξ : X → IsPolynomialRingsEqPred490 D.n ℂ} (h : MatrixLinearNs2738 w 1 fun x => ad D.L ℂ (ξ x)) :
    (MatrixLinearNs2738 w 1 fun x => D.e2 (ξ x)) ∧ MatrixLinearNs2738 w 1 fun x => complexAnalyticDef_2 (D.e2 (ξ x)) :=
  have : MatrixLinearNs2738 w 1 fun x => D.e2 (ξ x) := by
    simp only [PolynomialRingsNs280.e2, pow_two]
    exact ((MatrixLinearNs2738.const 1).add h).add ((h.core_arithmetic_mem_lem_6 h).smul _)
  ⟨this, ((MatrixLinearNs2738.const _).core_arithmetic_mem_lem_6 this.mvpoly_poly_eq_lem_4).core_arithmetic_mem_lem_6 (.const _)⟩
theorem IsAbelianHeightsLePred110 {y : X → IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearNs2738 w 1 fun x => D.artinGaloisDef_152 (y x)) {v : X → CoreArithmeticNs1920 D.n ℂ} (k : MatrixLinearNs2738 w m v) (b : Bool) :
    MatrixLinearNs2738 w m fun x => core_arithmetic_eq_lem_17920 (y x) (v x) b := by
  have a := ((h.smul I).core_arithmetic_prop_lem_12 (h.core_arithmetic_mem_lem_6 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.core_arithmetic_mem_lem_6 h)).smul (2 : ℂ)⁻¹).mvpoly_poly_eq_lem_14
  simp only [← pow_two] at a c
  cases b
  exacts [(a.core_arithmetic_mem_lem_6 k).r ((MatrixLinearNs2738.const 1).core_arithmetic_prop_lem_12 a), (((MatrixLinearNs2738.const 1).core_arithmetic_prop_lem_12 c).core_arithmetic_mem_lem_6 k).r c]
end
theorem matrixLinearDef_184 {R S : Type} [NormedField R] [Norm S] {z : CoreArithmeticNs1920 D.n R} {A : CoreArithmeticNs1920 D.n S} {K μ : ℝ} (h : AbelianHeightsNs314 μ z) (k : AbelianHeightsNs314 (K * |μ|) A) :
    AbelianHeightsNs314 (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem sum_exists_lem_330 (norm_exists_lem_134 : ComplexAnalyticNs6.IsDiffExistsPred10) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) : IsDiffExistsPred6 := fun D => by
  obtain ⟨c, -⟩ := norm_exists_lem_134 D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have IsMvpolyPolyCardExistsPred10 : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := mvpolyPolyDef_420 (MatrixLinearNs2738.matrix_linear_eventually_lem_2 (w := fun (p : IsPolynomialRingsEqPred490 D.n ℝ × CoreArithmeticNs1920 D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ AbelianHeightsNs314 p.2.2 p.2.1) _ fun p B b h => IsMvpolyPolyCardExistsPred10 _ h.1 B b)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mvpolyPolyDef_420 (MatrixLinearNs2738.matrix_linear_eventually_lem_2 (w := fun (p : IsPolynomialRingsEqPred490 D.n ℝ × (Bool → CoreArithmeticNs1920 D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, AbelianHeightsNs314 p.2.2 (p.2.1 b)) _ fun p B b h => IsMvpolyPolyCardExistsPred10 _ h.1 B b)
  have polynomial_rings_eq_lem_3516 := IsAbelianHeightsLePred110 (y := Prod.fst) (MatrixLinearNs2738.matrix_linear_eventually_lem_2 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((mvpoly_poly_eq_lem_1986.core_arithmetic_mem_lem_6 ((MatrixLinearNs2738.wt fun _ _ h => h.2.2 false).add ((MatrixLinearNs2738.const (1 - D.pm D.y₀)).core_arithmetic_mem_lem_6 (.wt fun _ _ h => h.2.2 true)))).r polynomial_rings_eq_lem_4406)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((eventually_all.2 fun b => (IsAbelianHeightsLePred110 (y := fun _ => D.y₀) (.const _)
    ((a2.core_arithmetic_mem_lem_6 (.wt fun _ _ h => core_arithmetic_iff_of_matrix_lem_22.2 h.2)).r a1) b).ev).and (((polynomial_rings_eq_lem_3516 false).add (polynomial_rings_eq_lem_3516 true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
  have g : PolynomialRingsRingNs (N.PolynomialRingsNs328.polynomialRingsDef_854 _) fun ξ => D.e2 ξ := MatrixLinearNs2564.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((PolynomialRingsRingNs.const (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹).mul g.mvpoly_poly_eq_lem_4).mul (PolynomialRingsRingNs.const (matrix_linear_mem_lem_2370 D.L ℂ))).mul (PolynomialRingsRingNs.const (z.map ofReal))).mul g
  have p : ∀ b, PolynomialRingsRingNs (N.PolynomialRingsNs328.polynomialRingsDef_854 _) fun ξ => core_arithmetic_eq_lem_17920 D.y₀ (complexAnalyticDef_2 (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((PolynomialRingsRingNs.const _).mul v).mul (PolynomialRingsRingNs.const _)) (((PolynomialRingsRingNs.const _).mul v).mul (PolynomialRingsRingNs.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ sumDef_200).2 y h
  have u := (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ sumDef_200).2.1 _ t1)
  have abs_ne_zero_lem_140 := (((artinGaloisDef_260 D).2.2 _ sumDef_200).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (polynomial_rings_prop_lem_12 u)] at abs_ne_zero_lem_140
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((abs_ne_zero_lem_140 _).1 (matrix_linear_eq_lem_11874 h e)).1 ((abs_ne_zero_lem_140 _).1 (matrix_linear_eq_lem_11874 h e)).2),
    fun B μ b => ⟨fun q l => matrixLinearDef_184 q (linear_recurrence_eq_lem_486 l (y, z, μ) B b ⟨h, q⟩), fun q r => matrix_linear_prop_lem_1580 ?_⟩⟩
  have := matrixLinearDef_184 (r false) (linear_recurrence_eq_lem_500 (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← polynomial_rings_prop_lem_2038 ((abs_ne_zero_lem_140 (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (complexAnalyticDef_2 _), mul_eq_one_comm.1 (polynomial_rings_prop_lem_12 u), one_mul, mul_one]
  exact matrix_linear_eq_lem_10014 sumDef_200 _

theorem matrix_linear_eq_lem_10634 (h : y ∈ D.X) (z : CoreArithmeticNs1920 D.n ℝ) : (4 : ℝ) • complexAnalyticDef_62 y y z =
    -(complexAnalyticDef_62 y y (complexAnalyticDef_62 y y (complexAnalyticDef_62 y y (complexAnalyticDef_62 y y (complexAnalyticDef_62 y y z)))) + (5 : ℝ) • complexAnalyticDef_62 y y (complexAnalyticDef_62 y y (complexAnalyticDef_62 y y z))) := by
  have k := (WittSubspaceNs26.matrix_mem_lem_114 h).1
  simp only [core_arithmetic_eq_lem_20202, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem matrix_linear_eq_zero_of_cont_norm_lem {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def prodDef_68 (n : ℕ) : CoreArithmeticNs1920 n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem matrix_linear_eq_lem_6368 : IsPolynomialRingsEqPred280 := fun lv gram artin_galois_le_of_submodule_sum_lem D => by
  obtain ⟨c₁, hs⟩ := artin_galois_le_of_submodule_sum_lem D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := core_arithmetic_le_lem_288 (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh core_arithmetic_eq_lem_15176 τ hτ _ h0 hη hw => ?_⟩
  have h_step_hyp_1910 : PolynomialRingsNs1658 (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨supp_coeff_le_of_mvpoly_poly_lem_80, n, w, hn, h_deriv_hyp_20, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB core_arithmetic_eq_lem_15176 h_step_hyp_1910 h_step_hyp_1910
  have st : MatrixLinearNs92 (ρ false) (ρ false) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A⁻¹ v) := fun γ => matrix_linear_mem_lem_1312 (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := matrix_linear_eq_of_mvpoly_poly_lem h_deriv_hyp_20 sp
  have s0 : Stab (complexAnalyticDef_62 (τ false) (τ false)) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A⁻¹ v) := matrix_linear_mem_of_submodule_lem_68 _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact cont_abs_mem_lem_2 lv F st hτ matrix_linear_le_lem_1484 (by rw [h0]; exact zero_mem _) γ)
  have WittSubspaceNs1172 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ WittSubspaceNs1172 (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ matrix_linear_exists_lem_1464 hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (artin_galois_le_lem_50 (supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)).1 hBe a.1 a.2))
    (li.map' (prodDef_68 _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have matrix_deriv_coeff_eq_lem : Continuous fun t : Bool → IsPolynomialRingsEqPred490 D.n ℝ => ad D.L ℝ (t false) :=
    (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := matrix_linear_eq_zero_of_cont_norm_lem F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => complexAnalyticDef_62 (t false) (t false)
      (submoduleDef_244 ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((matrix_deriv_coeff_eq_lem.matrix_mul continuous_const).sub (continuous_const.matrix_mul matrix_deriv_coeff_eq_lem)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (submodule_eq_lem_40 _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (submodule_mem_lem_328 (sub ⟨i, rfl⟩))) (s0 _ (submodule_mem_lem_328 (sub ⟨i, rfl⟩)))))
      simp only [core_arithmetic_eq_zero_lem_842] at hs
      refine funext fun p => congrFun₂ (small li (matrix_linear_eq_lem_10634 ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le WittSubspaceNs1172) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := h_deriv_hyp_20 i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact sqrtNormIntegralDef b hb, by rw [← core_arithmetic_le_lem_1308, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)).2 _ rfl
      have := norm_le_lem_362 (norm_le_lem_362 (matrix_iff_lem_2.2 (artin_galois_le_lem_50 mvpoly_poly_eq_lem_1986 hBe)) h1) (matrix_iff_lem_2.2 (artin_galois_le_lem_50 polynomial_rings_eq_lem_4406 hBe)) p q
      refine ((congrArg (fun A : CoreArithmeticNs1920 D.n ℝ => ‖A p q‖) (core_arithmetic_eq_lem_4906 lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ WittSubspaceNs1172 (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => matrix_linear_mem_of_submodule_lem_68 _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (submodule_mem_lem_328 matrix_linear_le_lem_1484))

end PureShimura.MatrixLinearNs1216.Ab
