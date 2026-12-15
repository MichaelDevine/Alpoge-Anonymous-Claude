import Proofs.MatrixLinear.HTotDegNe
import Proofs.CoreArithmetic.AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.H
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
open W (CombinatoricsGraphNs12 MvpolyPolyStruct108)
open MatrixLinearNs2372 (absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {κ κ' : Type} {β β' : ℝ}
theorem matrix_linear_exists_lem_572 {f : ℕ → ℕ} {e : ℕ} (h : ∀ W, 2 ≤ W → f W ≤ W ^ e) : ∃ a, a = e ∧ ∀ W, 2 ≤ W → f W ≤ W ^ a := ⟨e, rfl, h⟩
theorem matrix_linear_le_lem_1120 {W x y i j : ℕ} (w : 2 ≤ W) (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x + y ≤ W ^ (i + j + 1) := by
  have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
  have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
  have := Nat.mul_le_mul_left (W ^ (i + j)) w
  rw [pow_succ]; omega
theorem matrix_linear_le_lem_424 {W x y i j : ℕ} (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x * y ≤ W ^ (i + j) := (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
theorem matrix_linear_le_lem_2080 {W x i c : ℕ} (a : x ≤ W ^ i) : x ^ c ≤ W ^ (i * c) := (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
theorem matrix_linear_le_lem_764 {W c : ℕ} (w : 2 ≤ W) : c ≤ W ^ c := (Nat.lt_pow_self w).le
theorem matrix_linear_le_lem_1690 (W : ℕ) : W ≤ W ^ 1 := (pow_one W).ge
set_option maxHeartbeats 800000 in
theorem matrix_linear_prop_lem_1480 (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (mu : MatrixLinearNs656) (up : MatrixLinearNs2050) (norm_iff_lem_82 : MatrixLinearNs2556) (fg : IsNormExistsPred60) (matrixDetMatrixDef_20 : MatrixLinearNs2684) (core_arithmetic_eq_lem_9302 : MatrixLinearNs1258) (artin_galois_eq_lem_6500 : PureShimura.MatrixLinearNs1846.MatrixLinearNs314) (re : PureShimura.MatrixLinearNs1846.MatrixLinearNs362) :
    PureShimura.MatrixLinearNs1846.MatrixLinearNs2666 := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, log_sum_prod_exists_lem, norm_iff_lem_82⟩ := mu g, norm_iff_lem_82 g
  refine ⟨_, Nat.mul_pos m1 log_sum_prod_exists_lem, fun M M0 d q p b c₁ _ coreArithmeticDef_2492 D₀ y₀ t₀ C n => ?_⟩
  obtain ⟨cr, hr⟩ := PureShimuraBounds.CoreArithmeticNs3752.val_le_lem_282 re n
  obtain ⟨⟨matrix_linear_eq_lem_2250, up⟩, c₂, matrixDetMatrixDef_20⟩ := up n g q, matrixDetMatrixDef_20 D₀ C.matrix_linear_eq_lem_14106.1 n
  obtain ⟨⟨cs, _, -, core_arithmetic_eq_lem_9302⟩, cc, _, -, artin_galois_eq_lem_6500⟩ := core_arithmetic_eq_lem_9302 D₀ y₀ t₀ C n, artin_galois_eq_lem_6500 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, h_step_hyp_11430, p1⟩ := matrix_linear_exists_lem_572 (f := fun W => W * (W + 6 * M ^ 2) ^ matrix_linear_eq_lem_2250) fun W w => matrix_linear_le_lem_424 (matrix_linear_le_lem_1690 W) (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1690 W) (matrix_linear_le_lem_764 w)))
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq h_step_hyp_11430
  obtain ⟨a₂, h_step_hyp_57288, p2⟩ := matrix_linear_exists_lem_572 (f := fun W => W ^ c₂ * W ^ a₁ * p ^ n) fun W w => matrix_linear_le_lem_424 (matrix_linear_le_lem_424 le_rfl le_rfl) (matrix_linear_le_lem_2080 (matrix_linear_le_lem_764 w))
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq h_step_hyp_57288
  obtain ⟨a₃, h_step_hyp_9704, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_exists_lem_572 (f := fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs) fun W w => matrix_linear_le_lem_1120 w (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_424 (matrix_linear_le_lem_764 w) (matrix_linear_le_lem_1690 W)) (matrix_linear_le_lem_424 (matrix_linear_le_lem_764 w) (matrix_linear_le_lem_1690 W)))) (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1690 W) le_rfl) (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_424 (matrix_linear_le_lem_764 w) (matrix_linear_le_lem_1690 W)) (matrix_linear_le_lem_424 (matrix_linear_le_lem_764 w) (matrix_linear_le_lem_1690 W)))) (matrix_linear_le_lem_424 (matrix_linear_le_lem_764 w) (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w le_rfl (matrix_linear_le_lem_1690 W)))))))
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq h_step_hyp_9704
  obtain ⟨a₄, h_step_hyp_26142, matrix_linear_le_lem_512⟩ := matrix_linear_exists_lem_572 (f := fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁) fun W w => matrix_linear_le_lem_424 (matrix_linear_le_lem_1690 W) (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1690 W) le_rfl) (matrix_linear_le_lem_2080 le_rfl)))
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq h_step_hyp_26142
  obtain ⟨a₅, h_step_hyp_5350, core_arithmetic_iff_lem_736⟩ := matrix_linear_exists_lem_572 (f := fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc)) fun W w => matrix_linear_le_lem_424 (matrix_linear_le_lem_1690 W) (matrix_linear_le_lem_1120 w le_rfl (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1120 w le_rfl le_rfl) (matrix_linear_le_lem_764 w))))
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq h_step_hyp_5350
  obtain ⟨a₆, h_step_hyp_29168, matrix_linear_eq_lem_10522⟩ := matrix_linear_exists_lem_572 (f := fun W => (W ^ a₂ + W + Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n) fun W w => matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_2080 (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1120 w (matrix_linear_le_lem_1120 w le_rfl (matrix_linear_le_lem_1690 W)) (matrix_linear_le_lem_764 w)) le_rfl)) (matrix_linear_le_lem_424 (matrix_linear_le_lem_1690 W) le_rfl)) (matrix_linear_le_lem_424 le_rfl le_rfl)
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq h_step_hyp_29168
  beta_reduce at p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 matrix_linear_eq_lem_10522
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 (show Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M) ≤ M ^ (g + g) by simp)
  refine ⟨a₆, (), trivial, fun D ι B t s hn complexAnalyticDef_134 E r τ 𝒥 Γ k IsNormLePred22 mvpolyPolyDef_720 L fr bs => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := norm_iff_lem_82 M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s IsNormLePred22 mvpolyPolyDef_720
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s complexAnalyticDef_134.2.2.2.2.1 IsNormLePred22 rfl (6 * M ^ 2) (by positivity)
  have h_step_hyp_56320 : ∀ i, CoreArithmeticStepNs2 D (Γ ⊓ Γ₁) 1 (p * 1) (absMeasurableDef D τ M b 𝒥 · i) := fun i => core_arithmetic_iff_lem_556.2 ⟨by
      have := mvpoly_poly_eq_lem_1986 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := IsNormLePred22.cen
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := matrix_linear_eq_of_matrix_lem_4 sqrtNormIntegralDef st _ (sg y (matrix_linear_iff_lem_488.2 m)).1
    have := mvpolyPolyDef_720.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (matrix_linear_iff_lem_488.2 m)
    rw [absMeasurableDef, absMeasurableDef, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, coreArithmeticDef_2492 δ σ _ (sg y (matrix_linear_iff_lem_488.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold MatrixLinearNs70 at fr
  unfold PolynomialRingsNs852 at bs ⊢
  generalize absMeasurableDef D τ M b 𝒥 = θ at polynomial_rings_eq_lem_4406 h_step_hyp_56320 fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have CoreArithmeticNs3740 : 2 ≤ W := by omega
  have L₂ : ConvexMeasureCellNs8 D (Γ ⊓ Γ₁) (W ^ a₁) := (matrix_linear_le_lem_1314 L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W CoreArithmeticNs3740))⟩
  have ir := complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D
  have en := finrank_submodule_le_lem_8.trans hn
  have linear_recurrence_eq_lem_96 : ∀ T y, IsMultiplicativeSpectrumPoint D T y → CoreArithmeticNs86 ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at this
    exact polynomial_rings_lt_lem_86 this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, IsMultiplicativeSpectrumPoint D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (linear_recurrence_eq_lem_96 T y x).1))
  have fin : ∀ {m} (φ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, CombinatoricsGraphNs186 β (l * θ y i)) → ∀ j,
      CombinatoricsGraphNs186 (((W ^ a₂ + W + Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, coreArithmeticDef_224 1 y = y → IsMultiplicativeSpectrumPoint D T y →
      CoreArithmeticNs86 ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, convexMeasureDef_642, l1⟩ := linear_recurrence_eq_lem_96 T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (matrix_linear_eq_lem_10522 V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k convexMeasureDef_642, fun o => MatrixLinearNs1846.P.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [MatrixLinearNs1846.P.mono (mul_pow l _ k ▸ MatrixLinearNs1846.P.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have matrix_linear_le_lem_368 := @IsAbelianHeightsLePred24 D _ ir L₂.1 (finrank_le_of_lin_indep_lem_2 L₂.1 fun j f => matrixDetMatrixDef_20 D ι B _ _ 0 j f s hn complexAnalyticDef_134 L₂).1
    rw [z]
    by_cases v : ∃ T y, IsMultiplicativeSpectrumPoint D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => core_arithmetic_iff_lem_556.2 ⟨one_mem (CoreArithmeticNs3660 D), by simp⟩, fun f h =>
        (matrix_linear_le_lem_368 (matrix_linear_eq_lem_10288 h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := matrix_linear_le_lem_368 (z ▸ matrix_linear_eq_of_mvpoly_poly_lem_66 h_step_hyp_56320 (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => core_arithmetic_iff_lem_556.2 ⟨(CoreArithmeticNs3660 D).algebraMap_mem c, by simp⟩, fun f h =>
      (matrix_linear_le_lem_368 (matrix_linear_eq_lem_10288 h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact MatrixLinearNs1846.P.mono (MatrixLinearNs1846.P.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have matrix_linear_ne_zero_lem_334 := core_arithmetic_ne_zero_lem_70 W CoreArithmeticNs3740
  have core_arithmetic_exists_lem_1208 : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (matrix_linear_le_lem_512 W CoreArithmeticNs3740)
  have h_eq_hyp_1864 := fun x v => (one_mul _).ge.trans (core_arithmetic_exists_lem_1208 1 x (by omega) v)
  have matrixLinearDef_510 : ∀ j m (f : Fin m → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, CoreArithmeticStepNs2 D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ deriv_eq_zero_lem D := fun j m f u v => (matrixDetMatrixDef_20 D ι B _ _ _ m f s hn complexAnalyticDef_134 L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (deriv_eq_zero_lem D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W CoreArithmeticNs3740)))
  obtain ⟨m, φ, w, v, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, ⟨polynomialRingsDef_754, y₁, core_arithmetic_le_lem_1694, y2⟩, h_step_hyp_15942⟩ := artin_galois_eq_lem_6500 D ι B t s hn complexAnalyticDef_134 E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact MatrixLinearNs1846.P.mono MatrixLinearNs1846.P.mvpoly_poly_eq_lem (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (h_eq_hyp_1864 _ (by omega))), log_sum_prod_exists_lem, fun y e x => ⟨n0 _ y x, polynomial_rings_lt_lem_86 (abelian_heights_eq_lem_2914 _ y e x)
        (by norm_cast; exact h_eq_hyp_1864 _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (matrix_linear_eq_lem_7406 (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => MatrixLinearNs1846.P.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact core_arithmetic_exists_lem_1208 _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ MatrixLinearNs1846.P.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (CombinatoricsGraphNs186 _) (show (σ * (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.detDef_26 (IsAbsPropPred2 D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (MatrixLinearNs1846.P.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear artin_galois_eq_lem_6500 fr bs coreArithmeticDef_2492 mu norm_iff_lem_82 up u mvpoly_poly_eq_lem_1986 mvpolyPolyDef_720 IsNormLePred22 matrixDetMatrixDef_20 core_arithmetic_exists_lem_1208 p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 sqrtNormIntegralDef L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ h_step_hyp_56320 i) fun j f h => polynomial_rings_eq_lem_4406 _ 1 j f ⟨le_rfl, by simp⟩ (core_arithmetic_iff_lem_556.2 h)
  obtain ⟨cont_deriv_norm_eq_lem_4, c1, h_step_hyp_9260⟩ := hr (deriv_eq_zero_lem D) (by omega)
  choose e e0 _ e1 using fun j => by
    have mvpoly_poly_ideal_mem_lem_34 : ∀ o : Option (MatrixLinearNs2372.MatrixLinearNs1568 g M), CoreArithmeticStepNs2 D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [matrix_linear_eq_lem_10288 (matrix_linear_ne_zero_lem_38.1 j) inf_le_left, h_step_hyp_56320 i]
    exact h_step_hyp_9260 _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) k.succ_pos (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (matrix_linear_eq_of_mvpoly_poly_lem_66 mvpoly_poly_ideal_mem_lem_34 u).1.1 (matrix_linear_eq_of_mvpoly_poly_lem_66 mvpoly_poly_ideal_mem_lem_34 u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => matrixLinearDef_510 i _ _ fun a => matrix_linear_eq_of_mvpoly_poly_lem_66 mvpoly_poly_ideal_mem_lem_34 (u a),
      {y | (∃ l, SchemesCurvesNs922 D (W ^ a₃) (t 0) l ∧ coreArithmeticDef_224 l y = y) ∧ IsMultiplicativeSpectrumPoint D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, polynomial_rings_le_lem_1128⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, abelianHeightsDef_526, r1⟩ := h_step_hyp_15942 l y a1 a2 a3 polynomial_rings_le_lem_1128,
          polynomial_rings_lt_lem_86 (linear_recurrence_eq_lem_96 _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact h_eq_hyp_1864 _ (by omega)) (linear_recurrence_eq_lem_96 _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (core_arithmetic_iff_lem_736 W CoreArithmeticNs3740)
        refine ⟨_, mul_ne_zero abelianHeightsDef_526 (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert MatrixLinearNs1846.P.mono (MatrixLinearNs1846.P.mul (MatrixLinearNs1846.P.pow (r1 (i₀ y)) (k + 1)) (MatrixLinearNs1846.P.mul (MatrixLinearNs1846.P.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert MatrixLinearNs1846.P.mono (MatrixLinearNs1846.P.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ polynomialRingsDef_754.1.1 (matrix_linear_eq_of_mvpoly_poly_lem_66 mvpoly_poly_ideal_mem_lem_34 u).1.1 (core_arithmetic_eq_lem_9302 D ι B t s hn complexAnalyticDef_134 E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans matrix_linear_ne_zero_lem_334))
        ⟨matrix_linear_prop_lem_1702 polynomialRingsDef_754.1 (matrix_linear_eq_of_mvpoly_poly_lem_66 mvpoly_poly_ideal_mem_lem_34 u).1, fun γ a x y c => (congrArg₂ (· * ·) (polynomialRingsDef_754.2 γ a.1 x y c) ((matrix_linear_eq_of_mvpoly_poly_lem_66 mvpoly_poly_ideal_mem_lem_34 u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun polynomial_rings_le_lem_1128 => h y ⟨⟨l, a1, a2⟩, a3, polynomial_rings_le_lem_1128⟩))).resolve_left fun x => y2 (x y₁ core_arithmetic_le_lem_1694)⟩ g1 (g2 Γ B _ _ L (matrix_linear_ne_zero_lem_38.1 j))
  refine ⟨m, (matrixLinearDef_510 _ _ _ (fun j => matrix_linear_eq_lem_10288 (matrix_linear_ne_zero_lem_38.1 j) inf_le_left) matrix_linear_mem_lem_1776).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (matrix_linear_eq_lem_10522 W CoreArithmeticNs3740)),
    fun y j => e j * φ y j, ⟨fun j => matrix_linear_prop_lem_356 (matrix_linear_ne_zero_lem_38.1 j) _, fun f h => (matrix_linear_ne_zero_lem_38.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => MatrixLinearNs1846.P.mono ((e1 j).2 y c l β h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.H
