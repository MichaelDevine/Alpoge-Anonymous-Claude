import Proofs.Finset.AlgHomFinsetSum
import Proofs.IntermediateField.IntermediateFieldPolyTraceEq

open aux_sym_5167.AuxNs5459 MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs2899

variable {k K F : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  [Algebra (MvPolynomial (Fin n) k) K]

theorem mvpoly_alg_hom_injective_of_aeval_lem (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := by
  intro p q h
  rw [hφ, hφ] at h
  exact (algebraicIndependent_iff_injective_aeval.1 hξ) h

theorem mvpoly_of_alg_hom_aeval_lem (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (mvpoly_alg_hom_injective_of_aeval_lem hξ hφ)

theorem poly_aeval_eq_of_mvpoly_lem_9 (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (w : K)
    (Q : Polynomial (MvPolynomial (Fin n) k)) : auxDef_7241 ξ w Q = Polynomial.aeval w Q := by
  have e : (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom =
      algebraMap (MvPolynomial (Fin n) k) K := RingHom.ext fun p => (hφ p).symm
  rw [auxDef_7241, e, Polynomial.aeval_def]

theorem mvpoly_eq_lem_27 {l : MvPolynomial (Fin n) k} (hl : l ≠ 0) (N : ℕ) :
    (l ^ N).totalDegree = N * l.totalDegree := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hl) hl, ih]
    ring

theorem mvpoly_poly_le_of_alg_hom_lem_2 (h_step_7549 : mvpolyPolyCoeffDef_24) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : AuxNs4074 k ξ J w) : IsIntegral (MvPolynomial (Fin n) k) w ∧
      ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
        J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r) := by
  have := mvpoly_of_alg_hom_aeval_lem hξ hφ
  obtain ⟨Q, h_step_30683, hQi, h_step_40344, hQb⟩ := (h_step_7549 k K n J ξ w hξ).1 h
  rw [poly_aeval_eq_of_mvpoly_lem_9 hφ] at h_step_40344
  have hw : IsIntegral (MvPolynomial (Fin n) k) w := ⟨Q, h_step_30683, h_step_40344⟩
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hw h_step_40344
  have hcu : IsUnit c := (hQi.isUnit_or_isUnit hc).resolve_left (minpoly.not_isUnit _ _)
  have hQ : minpoly (MvPolynomial (Fin n) k) w = Q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hw) h_step_30683
      ⟨hcu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  rw [hQ]
  exact ⟨hw, hQb⟩

theorem of_mvpoly_poly_lem_71 (h_step_7549 : mvpolyPolyCoeffDef_24) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w)
    (h : ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
      J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r)) : AuxNs4074 k ξ J w := by
  have := mvpoly_of_alg_hom_aeval_lem hξ hφ
  refine (h_step_7549 k K n J ξ w hξ).2 ⟨minpoly _ w, minpoly.monic hw,
    (minpoly.prime_of_isIntegrallyClosed hw).irreducible, ?_, h⟩
  rw [poly_aeval_eq_of_mvpoly_lem_9 hφ]
  exact minpoly.aeval _ w

theorem exists_of_mvpoly_alg_hom_lem_3 (h_step_7549 : mvpolyPolyCoeffDef_24) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w) : ∃ J, AuxNs4074 k ξ J w := by
  set q := minpoly (MvPolynomial (Fin n) k) w with hq
  refine ⟨(Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree,
    of_mvpoly_poly_lem_71 h_step_7549 hξ hφ hw fun r => ?_⟩
  rw [← hq]
  rcases lt_or_ge r q.natDegree with hr | hr
  · calc (q.coeff r).totalDegree
        ≤ (Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree :=
          Finset.le_sup (f := fun r => (q.coeff r).totalDegree) (Finset.mem_range.2 (by omega))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  · rcases hr.eq_or_lt with hr | hr
    · rw [← hr, Polynomial.coeff_natDegree, (minpoly.monic hw).leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr]
      simp

variable [Field F] [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
  [Algebra F K] [IsScalarTower (MvPolynomial (Fin n) k) F K] [FiniteDimensional F K]

theorem mvpoly_trace_le_of_aeval_lem (h_step_7549 : mvpolyPolyCoeffDef_24) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : AuxNs4074 k ξ J w) : ∃ p : MvPolynomial (Fin n) k, p.totalDegree ≤ J ∧
      Algebra.trace F K w = algebraMap (MvPolynomial (Fin n) k) F p := by
  obtain ⟨hw, hb⟩ := mvpoly_poly_le_of_alg_hom_lem_2 h_step_7549 hξ hφ h
  obtain ⟨N, hN⟩ := trace_alg_hom_eq_lem_2 (F := F) hw
  refine ⟨(N : MvPolynomial (Fin n) k) * -(minpoly (MvPolynomial (Fin n) k) w).nextCoeff, ?_, hN⟩
  have hnc : (minpoly (MvPolynomial (Fin n) k) w).nextCoeff.totalDegree ≤ J := by
    rw [Polynomial.nextCoeff]
    split_ifs with h0
    · simp
    · have h1 := hb ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1)
      rwa [show (minpoly (MvPolynomial (Fin n) k) w).natDegree -
        ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1) = 1 by omega, mul_one] at h1
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_natCast (C : k →+* MvPolynomial (Fin n) k) N, totalDegree_C, totalDegree_neg, zero_add]
  exact hnc

include F in
theorem of_mvpoly_alg_hom_lem_10 (h_step_7549 : mvpolyPolyCoeffDef_24) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {l g : MvPolynomial (Fin n) k}
    (hl : Prime l) (aux_sym_2961 : l.totalDegree = 1) (hlg : ¬ l ∣ g) {J i : ℕ} {u : K}
    (hw : AuxNs4074 k ξ (J + i) (algebraMap (MvPolynomial (Fin n) k) K l ^ i * u))
    (hg : IsIntegral (MvPolynomial (Fin n) k) (algebraMap (MvPolynomial (Fin n) k) K g * u)) :
    AuxNs4074 k ξ J u := by
  obtain ⟨hwi, hwb⟩ := mvpoly_poly_le_of_alg_hom_lem_2 h_step_7549 hξ hφ hw
  obtain ⟨hu, aux_sym_8921, h_step_36023⟩ := poly_alg_hom_eq_of_prime_lem_2 (F := F) hl hlg hwi hg
  refine of_mvpoly_poly_lem_71 h_step_7549 hξ hφ hu fun r => ?_
  by_cases hc : (minpoly (MvPolynomial (Fin n) k) u).coeff r = 0
  · rw [hc]
    simp
  have h1 := hwb r
  rw [← h_step_36023 r, ← aux_sym_8921, totalDegree_mul_of_isDomain hc (pow_ne_zero _ hl.ne_zero),
    mvpoly_eq_lem_27 hl.ne_zero, aux_sym_2961, mul_one, add_mul] at h1
  linarith

end aux_sym_5167.AuxNs5459.AuxNs2899
