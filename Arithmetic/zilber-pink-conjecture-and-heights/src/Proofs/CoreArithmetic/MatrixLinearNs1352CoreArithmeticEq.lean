import Proofs.CoreArithmetic.MatrixLinearNs1352MatrixEqZero
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
open Matrix MvPowerSeries CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A : Type} [CommRing A]
variable {m : ℕ}
variable {φ₀ : A →+* A} {φ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A} (h : IsCoreArithmeticEqPred306 p φ₀ φ) (hp : p.Prime)
include h hp
omit h hp
theorem core_arithmetic_eq_lem_18368 (fb : IsIdealExistsPred2) : IsCoreArithmeticEqZeroPred48 := fun n l H s => (fb n l H s).core_arithmetic_eq_lem_240 fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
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
