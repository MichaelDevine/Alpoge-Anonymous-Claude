import Mathlib
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv ConvexMeasureSitesNs val_iff_lem_160)

theorem matrix_linear_eq_lem_5604 {R : Set ℂ} {P : ℚ[X]} (h : IsLinearRecurrenceNeZeroPred2 R P) (T : ℕ) : IsLinearRecurrenceNeZeroPred2 R (P ^ T) := fun a m =>
  ⟨by rw [map_pow]; exact pow_ne_zero _ (h a m).1, fun b coreArithmeticDef_2492 linear_recurrence_exists_lem_8 => by
    rw [map_pow, map_pow, map_pow, (h a m).2 b coreArithmeticDef_2492 linear_recurrence_exists_lem_8, mul_pow]⟩

theorem matrix_linear_prop_lem_1332 {A : Type} [Ring A] [Algebra ℚ A] {a y : A} (h : Commute a y) (P : ℚ[X]) :
    Commute a (aeval y P) := by
  refine Polynomial.induction_on P (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c _ => ?_)
  · rw [aeval_C]; exact (Algebra.commutes c a).symm
  · rw [map_add]; exact hP.add_right hQ
  · rw [map_mul, map_pow, aeval_C, aeval_X]; exact (show Commute a (algebraMap ℚ A c) from (Algebra.commutes c a).symm).mul_right (h.pow_right _)

theorem matrix_linear_eq_lem_9964 {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (M : CoreArithmeticNs1920 m ℚ) (P : ℚ[X]) :
    (aeval M P).map (Rat.cast : ℚ → F) = aeval (M.map (Rat.cast : ℚ → F)) P := by
  have h : ∀ N : CoreArithmeticNs1920 m ℚ, N.map (Rat.cast : ℚ → F) = (Algebra.ofId ℚ F).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ F) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem matrix_linear_eq_lem_2964 {m : ℕ} {F : Type} [Field F] [CharZero F] (M : CoreArithmeticNs1920 m ℚ) (k : ℕ) :
    (M ^ k).map (Rat.cast : ℚ → F) = (M.map (Rat.cast : ℚ → F)) ^ k := map_pow (Rat.castHom F).mapMatrix M k

theorem matrix_linear_eq_of_det_lem_60 {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (G : CoreArithmeticNs1920 m F) (P : ℚ[X]) (f coreArithmeticDef_2748 T : ℕ)
    (hB : aeval (G ^ f) P ^ f = (G ^ f) ^ coreArithmeticDef_2748) (hd : IsUnit (aeval (G ^ f) P).det)
    (hT : ∀ ζ : CoreArithmeticNs1920 m F, ζ ^ f = 1 → ζ ^ T = 1) : aeval (G ^ f) P ^ T = G ^ (coreArithmeticDef_2748 * T) := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hd
  have c1 : Commute (G ^ coreArithmeticDef_2748) (u : CoreArithmeticNs1920 m F) := by
    rw [hu]; exact (matrix_linear_prop_lem_1332 ((Commute.refl G).pow_right f) P).pow_left coreArithmeticDef_2748
  have c2 := c1.units_inv_right
  have inv : ∀ k : ℕ, (u : CoreArithmeticNs1920 m F) ^ k * (↑u⁻¹ : CoreArithmeticNs1920 m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  have inv' : ∀ k : ℕ, (↑u⁻¹ : CoreArithmeticNs1920 m F) ^ k * (u : CoreArithmeticNs1920 m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  have z := hT (G ^ coreArithmeticDef_2748 * ↑u⁻¹) (by rw [c2.mul_pow, ← pow_mul, mul_comm coreArithmeticDef_2748 f, pow_mul, ← hB, ← hu, inv])
  rw [c2.mul_pow] at z
  rw [← hu, pow_mul]
  calc (u : CoreArithmeticNs1920 m F) ^ T = 1 * (u : CoreArithmeticNs1920 m F) ^ T := (one_mul _).symm
    _ = (G ^ coreArithmeticDef_2748) ^ T * (↑u⁻¹ : CoreArithmeticNs1920 m F) ^ T * (u : CoreArithmeticNs1920 m F) ^ T := by rw [z]
    _ = (G ^ coreArithmeticDef_2748) ^ T := by rw [mul_assoc, inv', mul_one]

theorem matrix_linear_eq_lem_5630 : IsPrimeEqPred68 := by
  intro h_step_hyp_21122 h_step_hyp_15484 IsMatrixMatrixExistsPred12 D r₀ abelianHeightsDef_526
  obtain ⟨coreArithmeticDef_2748, h_step_hyp_23762, hA⟩ := h_step_hyp_15484 D.n
  have hT : ∀ q : Nat.Primes, ∃ c, 0 < c ∧ ∀ (ζ : CoreArithmeticNs1920 D.n ℚ_[q.1]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 :=
    fun q => IsMatrixMatrixExistsPred12 D.n q.1
  choose convexMeasureDef_830 h_step_hyp_4102 h_card_hyp_30 using hT
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then convexMeasureDef_830 ⟨q, h⟩ else 1)
  have MatrixLinearNs2180 : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact h_step_hyp_4102 _
    · rw [dif_neg h]; exact one_pos
  have MatrixLinearNs2504 : ∀ q : Nat.Primes, q.1 ∣ r₀ → convexMeasureDef_830 q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then convexMeasureDef_830 ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd abelianHeightsDef_526 hq)))
    rwa [dif_pos q.2] at this
  refine ⟨coreArithmeticDef_2748 * T, mul_pos h_step_hyp_23762 MatrixLinearNs2180, fun p _ x 𝔱 δ' g f linear_recurrence_eq_lem_96 IsMatrixLinearLePred76 it _ _ hg => ?_⟩
  have e : ∀ a, submoduleMatrixMatrixDef_2 δ' *ᵥ matrix_linear_prop_of_prime_lem_26 a = matrix_linear_prop_of_prime_lem_26 (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : submoduleMatrixMatrixDef_2 δ' *ᵥ x = x := by
    have : Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' (𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℚ))) ≤ LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this IsMatrixLinearLePred76.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, h_step_hyp_1450⟩ := hA δ' f p linear_recurrence_eq_lem_96 hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff h_step_hyp_23762.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow linear_recurrence_eq_lem_96.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (matrix_linear_eq_lem_5604 h_step_hyp_1450 T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, h_cont_hyp_150⟩ : ∃ G : CoreArithmeticNs1920 D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [matrix_linear_eq_lem_9964, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ coreArithmeticDef_2748 := by
    rw [← hB, hG]
    exact (matrix_linear_eq_lem_2964 _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (matrix_linear_eq_lem_2964 _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (coreArithmeticDef_2748 * T)).map (· q)
  rw [h_cont_hyp_150, matrix_linear_eq_lem_2964, hB]
  exact matrix_linear_eq_of_det_lem_60 G P f coreArithmeticDef_2748 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := MatrixLinearNs2504 q.1 hq
    rw [hs, pow_mul, h_card_hyp_30 q.1 ζ f linear_recurrence_eq_lem_96 h, one_pow]

end PureShimura.TensorLiouvilleNs180
