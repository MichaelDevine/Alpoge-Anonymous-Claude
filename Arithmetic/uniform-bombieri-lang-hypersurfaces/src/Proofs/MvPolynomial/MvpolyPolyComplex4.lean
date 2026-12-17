import Proofs.MvPolynomial.MvpolyPolyRingHom44
import Proofs.Valuation.ValuationMvpolyPoly6

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs6708

open aux_sym_5167.AuxNs5459

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def mvpolyDef_76 (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    AuxStruct22 n × ℂ) :
    ι → ℂ :=
  fun i => auxDef_11006 p (S i) / auxDef_11006 p (Polynomial.C Δ)

theorem aux_lem_12963 (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), auxDef_7241 ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : AuxStruct22 n × ℂ, auxDef_11006 p (Polynomial.C Δ) ≠ 0 →
        auxDef_11006 p P = auxDef_11006 p (Polynomial.C Δ) ^ d * aeval (mvpolyDef_76 Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [auxDef_7241]
    · simp [auxDef_11006]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← eq_of_mvpoly_poly_lem_56] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, eq_of_mvpoly_poly_lem_56, poly_aeval_eq_of_mvpoly_lem_7]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← eq_of_mvpoly_poly_lem_56] at hP ⊢
      rw [map_mul, hP, eq_of_mvpoly_poly_lem_56, hS, map_mul, aeval_X]
      ring
    · have h : auxDef_11006 p (S i) = auxDef_11006 p (Polynomial.C Δ) * mvpolyDef_76 Δ S p i := by
        simp only [mvpolyDef_76, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem mvpoly_poly_ne_zero_lem_26 (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : AuxStruct22 n × ℂ, auxDef_11006 p (Polynomial.C Δ) ≠ 0 →
        auxDef_11006 p P = auxDef_11006 p (Polynomial.C Δ) ^ d' * aeval (mvpolyDef_76 Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := aux_lem_12963 hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← eq_of_mvpoly_poly_lem_56] at hP ⊢
    rw [map_mul, map_pow, hP, eq_of_mvpoly_poly_lem_56, poly_aeval_eq_of_mvpoly_lem_7, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem poly_ne_zero_of_complex_lem_2 {Z : aux_sym_280 n} (aux_sym_5944 : AuxNs5296 ξ t Δ Z) {p : AuxStruct22 n × ℂ} (hp : p ∈
    Z.aux_sym_8060) :
    auxDef_11006 p (Polynomial.C Δ) ≠ 0 := by
  rw [aux_sym_5944.poly_eval_eq_of_complex_lem_4]
  exact hp.2

theorem aeval_eq_zero_of_mvpoly_complex_lem_3 {Z : aux_sym_280 n} (aux_sym_5944 : AuxNs5296 ξ t Δ Z)
    (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : AuxStruct22 n × ℂ} (hp : p ∈ Z.aux_sym_8060) : aeval (mvpolyDef_76 Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := aux_lem_12963 hS G
  have h0 := aux_sym_5944.eq_zero_of_mvpoly_poly_lem_4 (S := P) (by rw [eq_of_mvpoly_poly_lem_56, hP, hG, mul_zero]) hp
  rw [hP' p (poly_ne_zero_of_complex_lem_2 aux_sym_5944 hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (poly_ne_zero_of_complex_lem_2 aux_sym_5944 hp))

theorem norm_eq_of_complex_lem {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : aux_sym_1914 (fun j => c * v j) = ‖c‖ ^
    2 * aux_sym_1914 v := by
  simp [aux_sym_1914, mul_pow, Finset.mul_sum]

theorem aux_sym_385 {Z : aux_sym_280 n} (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (hB : mvpolyPolyComplexDef_46)
    (hS : ∀ i, auxDef_7241 ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : AuxNs4911 k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060, ‖aeval (mvpolyDef_76 Δ S p) F‖ ^ 2 ≤ B * aux_sym_1914 fun j => aeval (mvpolyDef_76 Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := mvpoly_poly_ne_zero_lem_26 hS F
  choose d hG using fun j => mvpoly_poly_ne_zero_lem_26 hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : AuxNs4911 k (fun j => auxDef_7241 ξ t (Q j)) (auxDef_7241 ξ t P) := by
    simp only [hP, hQ]
    exact hd.aux_lem_454 _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q aux_sym_5944 hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := poly_ne_zero_of_complex_lem_2 aux_sym_5944 hp
  have h1 := hB' p hp
  simp only [← eq_of_mvpoly_poly_lem_27, hP' p hΔ, hQ' _ p hΔ, norm_eq_of_complex_lem, norm_mul, mul_pow] at h1
  have hc : 0 < ‖auxDef_11006 p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end aux_sym_5167.AuxNs5459.AuxNs6708
