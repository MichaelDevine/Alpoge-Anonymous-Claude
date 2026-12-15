import Proofs.PolynomialRings.HyperbolicMvpolyPoly444Part2
import Proofs.PolynomialRings.HyperbolicTransPart2

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs2278

open Arithmetic2.Hyperbolic

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def mvpolyPolyDef_328 (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    Space2 n × ℂ) :
    ι → ℂ :=
  fun i => mvpolyPolyDef_1128 p (S i) / mvpolyPolyDef_1128 p (Polynomial.C Δ)

theorem witt_subspace_exists_lem_80 (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), mvpolyPolyDef_778 ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : Space2 n × ℂ, mvpolyPolyDef_1128 p (Polynomial.C Δ) ≠ 0 →
        mvpolyPolyDef_1128 p P = mvpolyPolyDef_1128 p (Polynomial.C Δ) ^ d * aeval (mvpolyPolyDef_328 Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [mvpolyPolyDef_778]
    · simp [mvpolyPolyDef_1128]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1280] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, polynomial_rings_eq_of_mvpoly_poly_lem_1280, poly_eq_of_mvpoly_lem_40]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1280] at hP ⊢
      rw [map_mul, hP, polynomial_rings_eq_of_mvpoly_poly_lem_1280, hS, map_mul, aeval_X]
      ring
    · have h : mvpolyPolyDef_1128 p (S i) = mvpolyPolyDef_1128 p (Polynomial.C Δ) * mvpolyPolyDef_328 Δ S p i := by
        simp only [mvpolyPolyDef_328, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem poly_ne_zero_of_mvpoly_lem_6 (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : Space2 n × ℂ, mvpolyPolyDef_1128 p (Polynomial.C Δ) ≠ 0 →
        mvpolyPolyDef_1128 p P = mvpolyPolyDef_1128 p (Polynomial.C Δ) ^ d' * aeval (mvpolyPolyDef_328 Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := witt_subspace_exists_lem_80 hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1280] at hP ⊢
    rw [map_mul, map_pow, hP, polynomial_rings_eq_of_mvpoly_poly_lem_1280, poly_eq_of_mvpoly_lem_40, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem poly_ne_zero_lem_48 {Z : CombinatoricsGraphNs30 n} (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) {p : Space2 n × ℂ} (hp : p ∈
    Z.matrix_linear_nonempty_lem_12) :
    mvpolyPolyDef_1128 p (Polynomial.C Δ) ≠ 0 := by
  rw [IsConvexMeasureExistsPred82.poly_eq_lem_346]
  exact hp.2

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_16 {Z : CombinatoricsGraphNs30 n} (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z)
    (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : Space2 n × ℂ} (hp : p ∈ Z.matrix_linear_nonempty_lem_12) : aeval (mvpolyPolyDef_328 Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := witt_subspace_exists_lem_80 hS G
  have h0 := IsConvexMeasureExistsPred82.polynomial_rings_eq_zero_of_mvpoly_poly_lem_40 (S := P) (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1280, hP, hG, mul_zero]) hp
  rw [hP' p (poly_ne_zero_lem_48 IsConvexMeasureExistsPred82 hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (poly_ne_zero_lem_48 IsConvexMeasureExistsPred82 hp))

theorem norm_eq_lem_12 {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : matrixNormSumDef (fun j => c * v j) = ‖c‖ ^
    2 * matrixNormSumDef v := by
  simp [matrixNormSumDef, mul_pow, Finset.mul_sum]

theorem witt_subspace_exists_lem_6 {Z : CombinatoricsGraphNs30 n} (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (hB : MvpolyPolyNormStruct)
    (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : Dominates k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖aeval (mvpolyPolyDef_328 Δ S p) F‖ ^ 2 ≤ B * matrixNormSumDef fun j => aeval (mvpolyPolyDef_328 Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := poly_ne_zero_of_mvpoly_lem_6 hS F
  choose d hG using fun j => poly_ne_zero_of_mvpoly_lem_6 hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : Dominates k (fun j => mvpolyPolyDef_778 ξ t (Q j)) (mvpolyPolyDef_778 ξ t P) := by
    simp only [hP, hQ]
    exact hd.polynomial_rings_eq_lem_82 _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q IsConvexMeasureExistsPred82 hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := poly_ne_zero_lem_48 IsConvexMeasureExistsPred82 hp
  have h1 := hB' p hp
  simp only [← polynomial_rings_eq_of_mvpoly_poly_lem_610, hP' p hΔ, hQ' _ p hΔ, norm_eq_lem_12, norm_mul, mul_pow] at h1
  have hc : 0 < ‖mvpolyPolyDef_1128 p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end Arithmetic2.Hyperbolic.PolynomialRingsNs2278
