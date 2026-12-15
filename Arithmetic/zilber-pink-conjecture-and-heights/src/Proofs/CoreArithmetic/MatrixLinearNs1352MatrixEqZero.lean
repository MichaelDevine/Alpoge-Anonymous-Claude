import Proofs.CoreArithmetic.MatrixLinearNs1352CoreArithmeticMem
import Proofs.LinearRecurrence.CoreArithmeticNs2402MultiplicativeSpectrumPoint
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
open Matrix MvPowerSeries CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

variable {n l p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A : Type} [CommRing A]

theorem matrix_eq_zero_lem_228 (d : Derivation ℤ A A) (M N : CoreArithmeticNs1920 n A) : (M * N).map d = M.map d * N + M * N.map d := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem cont_has_deriv_eventually_lem (d : Derivation ℤ A A) (M : CoreArithmeticNs1920 n A) (v : IsPolynomialRingsEqPred490 n A) : d ∘ (M *ᵥ v) = M.map d *ᵥ v + M *ᵥ (d ∘ v) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
theorem ideal_mem_lem_190 (d : Derivation ℤ A A) (v : IsPolynomialRingsEqPred490 n A) : (ad H.L A v).map d = ad H.L A (d ∘ v) := by
  ext i j
  simp [matrix_sum_eq_lem_22, mul_comm]
theorem card_norm_le_of_matrix_lem_2 {I : Ideal A} {M : CoreArithmeticNs1920 n A} (h : ∀ i j, M i j ∈ I) (P Q : CoreArithmeticNs1920 n A) (i j) : (P * (M * Q)) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => I.mul_mem_left _ (sum_mem fun _ _ => I.mul_mem_right _ (h _ _))
theorem convex_measure_eq_lem_918 (d : MatrixLinearRingNs4 A) (a b : A) : d (a * b) = a * d b + b * d a := d.leibniz a b
theorem core_arithmetic_eq_zero_lem_642 (d : MatrixLinearRingNs4 A) : d 1 = 0 := d.map_one_eq_zero
theorem core_arithmetic_eq_lem_1246 (d : MatrixLinearRingNs4 A) (a : A) (k : ℕ) : d (a ^ k) = k * (a ^ (k - 1) * d a) := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
def coreArithmeticDef_2428 {R : Type} [CommRing R] [Algebra R A] (d : Derivation R A A) : MatrixLinearRingNs4 A := d.restrictScalars ℤ
variable (p H μ A) in
def logSumDef_26 : CoreArithmeticNs1920 n A := diagonal fun i => (p : A) ^ (1 + H.wt i ⬝ᵥ μ).toNat
theorem core_arithmetic_eq_of_abs_lem_26 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) : logSumDef_26 p H μ A * coeffDef_30 p H μ A = (p : A) ^ 2 • 1 := by
  rw [logSumDef_26, coeffDef_30, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  ext i
  have := abs_le.1 (w i)
  rw [← pow_add]; congr 1; omega

variable {m : ℕ}
def matrix_eq_lem_36 (i : Fin m) : MatrixLinearRingNs4 (MatrixLinearNs1250 m A) := coreArithmeticDef_2428 (pderiv i)
theorem deriv_prime_eq_zero_lem_2 (i : Fin m) (c : A) : matrix_eq_lem_36 i (C c : MatrixLinearNs1250 m A) = 0 := pderiv_C
variable {φ₀ : A →+* A} {φ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A} (h : IsCoreArithmeticEqPred306 p φ₀ φ) (hp : p.Prime)
include h hp
theorem artin_galois_ne_zero_lem_302 (i) : φ (X i) ∈ IsIdealCoeffSumIffPred (Fin m) A := h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (mvpoly_poly_mem_lem_184 i) _ hp.pos
theorem ideal_sum_eq_zero_lem {k} {f : MatrixLinearNs1250 m A} (a : f ∈ IsIdealCoeffSumIffPred (Fin m) A ^ k) : φ f ∈ IsIdealCoeffSumIffPred (Fin m) A ^ k :=
  matrix_linear_mem_of_ideal_lem_2 (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact artin_galois_ne_zero_lem_302 h hp i)) a
theorem sum_eq_lem_1456 (d : MatrixLinearRingNs4 (MatrixLinearNs1250 m A)) (h0 : ∀ c, d (C c) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (matrix_eq_lem_36 i f) :=
  log_card_sum_le_lem inferInstance φ (artin_galois_ne_zero_lem_302 h hp) d (fun c => by rw [h.2.2.2, h0]) f
omit h hp

theorem matrixDef_160 (fb : IsFinrankExistsPred178) : IsCoreArithmeticEqZeroPred38 := fun n l H s => (fb n l H s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ h_eq_hyp_5822 h f f' polynomialRingsDef_124 => by
  have mvpoly_poly_le_of_submodule_lem := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (IsWittSubspaceLtPred2 h.1) mvpoly_poly_le_of_submodule_lem).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' h_eq_hyp_5822 _ φ x' (IsWittSubspaceLtPred2 h.1) mvpoly_poly_le_of_submodule_lem).2 G' f'
  let θ : MatrixLinearRingNs4 (MatrixLinearNs1250 m'' A) → CoreArithmeticNs1920 n (MatrixLinearNs1250 m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : MatrixLinearRingNs4 (MatrixLinearNs1250 m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → MatrixLinearNs1250 m'' A) (B : Fin k → IsPolynomialRingsEqPred490 n (MatrixLinearNs1250 m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, matrix_eq_lem_36 i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← matrix_sum_eq_lem_132, ← L.matrix_linear_eq_zero_lem_1314, ← L.sum_mem_lem_2116]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_eq_lem_1456 h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : MatrixLinearRingNs4 (MatrixLinearNs1250 m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (matrix_eq_lem_36 i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) polynomialRingsDef_124
    have e2 := F d
    have matrix_linear_eq_lem_9940 := F' d
    simp only [matrix_eq_zero_lem_228] at e1
    simp only [IsSumEqPred30, RingHom.comp_apply] at e2 matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 : ∑ i, d (φ (X i)) • (θ (matrix_eq_lem_36 i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (matrix_eq_lem_36 i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using sum_eq_lem_1456 h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [matrix_linear_eq_lem_662]
    simp only [θ]
    replace polynomialRingsDef_124 : _ = _ := polynomialRingsDef_124
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + polynomialRingsDef_124 * u + Γ.map φ * e2 - matrix_linear_eq_lem_9940 * Γ - v * polynomialRingsDef_124
  have all : ∀ k, ∀ d : MatrixLinearRingNs4 (MatrixLinearNs1250 m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ IsIdealCoeffSumIffPred (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => abs_dvd_lem (h.1.1.pow 2) ?_
      have := card_norm_le_of_matrix_lem_2 (I := IsIdealCoeffSumIffPred (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (matrix_eq_lem_36 i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => matrix_linear_mem_lem_1880 ?_ (ideal_sum_eq_zero_lem h hp (ih _ (deriv_prime_eq_zero_lem_2 q) i j))
        rw [h.2.2.1, core_arithmetic_eq_lem_1246]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (mvpoly_poly_mem_lem_184 q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * logSumDef_26 p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (logSumDef_26 p H μ _), core_arithmetic_eq_of_abs_lem_26 w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* MatrixLinearNs1250 m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => witt_subspace_eq_zero_lem_8 inferInstance fun k => all k d h0 i j)⟩

end PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
