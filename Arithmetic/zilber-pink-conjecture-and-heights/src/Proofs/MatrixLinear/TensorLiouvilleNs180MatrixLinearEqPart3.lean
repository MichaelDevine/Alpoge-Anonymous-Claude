import Proofs.MatrixLinear.TensorLiouvilleNs180MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.TensorLiouvilleNs180MatrixDetExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv ConvexMeasureSitesNs val_iff_lem_160)
theorem matrix_linear_eq_lem_1578 : IsPrimeEqPred50 := by
  intro h_step_hyp_21122 h_step_hyp_15484 IsMatrixMatrixExistsPred12 D r₀ abelianHeightsDef_526
  obtain ⟨coreArithmeticDef_2748, h_step_hyp_23762, hA⟩ := h_step_hyp_15484 D.n
  choose convexMeasureDef_830 matrixLinearDef_164 h_step_hyp_4102 h_card_hyp_30 using fun q : Nat.Primes => (IsMatrixMatrixExistsPred12 D.n q.1).ex
  have h_step_hyp_59164 : ∀ q : ℕ, PureShimuraBounds.Y.ArtinGaloisNs1958 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D.n).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 q)) (PureShimuraBounds.Y.CoreArithmeticNs3798 (if h : q.Prime then convexMeasureDef_830 ⟨q, h⟩ else 1)) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) := fun q => by
    split_ifs with h
    exacts [matrixLinearDef_164 ⟨q, h⟩, inferInstance]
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
