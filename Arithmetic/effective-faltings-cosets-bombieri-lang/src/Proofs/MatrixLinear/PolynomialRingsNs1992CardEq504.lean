import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem card_eq_lem_504 (r n : ℕ) : Fintype.card (ConvexMeasureNs106 (primeDef_54 r n)) = r * n := by
  let e : ConvexMeasureNs106 (primeDef_54 r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem matrix_linear_eq_of_prime_lem_70 (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : CombinatoricsGraphNs4 (primeDef_54 r (m + 1))) :
    (weight (fun v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) => p ^ v.1.2) a : ℝ) = deg_ne_lem p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, val_iff_lem_160, Pi.one_apply, one_mul, primeDef_54]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem matrix_linear_lt_lem_20 : IsPolynomialRingsEqPred1534 := by
  intro polynomial_rings_eq_lem_776 core_arithmetic_eq_lem_482 low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_le_hyp_838
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_eq_hyp_322 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold polynomialRingsDef_1092
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h_mem_hyp_1032 : Q ∈ IsSubmoduleAbsLePred p _ K 1 (N : ℕ) := supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hγ a ha).le.trans h_le_hyp_838
  obtain ⟨ρ, R, hρ, h_step_hyp_14068, hRs, h_eq_hyp_7892, h_step_hyp_35234⟩ :=
    polynomial_rings_eq_lem_776 p K r m Q N 1 (N + 1) hQ h_mem_hyp_1032 Nat.one_pos hN (by rw [mul_one]) h_eq_hyp_322
  set w : ConvexMeasureNs106 (primeDef_54 r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_weighted_homog_hyp_12 : PolynomialRingsNs1378 w R (c * ρ) := by
    intro a ha
    have h1 := supp_iff_lem_50.1 h_step_hyp_35234 a ha
    have h2 := matrix_linear_eq_of_prime_lem_70 p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, h_ne_zero_hyp_1506, h_le_hyp_6126, h_step_hyp_54284, h_eq_hyp_838⟩ := core_arithmetic_eq_lem_482 p (ConvexMeasureNs106 (primeDef_54 r (m + 1))) K w _ _ R ρ c hρ h_step_hyp_14068 hRs h_eq_hyp_7892 h_weighted_homog_hyp_12
  have h_supp_le_hyp_2 : ∀ a ∈ G.support, deg_ne_lem p 1 a ≤ polynomialRingsDef_1092 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (ConvexMeasureNs106 (primeDef_54 r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_eq_hyp_838 a ha)
    rw [matrix_linear_eq_of_prime_lem_70 p a, card_eq_lem_504, hc] at h1
    unfold polynomialRingsDef_1092
    push_cast at h1 ⊢
    have h2 : deg_ne_lem p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 h_ne_zero_hyp_1506
  set G' := PolynomialRingsNs1992.comp p _ K (deg_ne_lem p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', PolynomialRingsNs1992.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_ne_zero_hyp_712 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_mem_hyp_650 : G' ∈ submoduleAbsDef_16 p _ K 1 (deg_ne_lem p 1 a₀) := by
    refine supp_iff_lem_32.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_supp_mem_hyp_26 : G' ∈ supported K {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_le_hyp_6126 ⊢
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨d, hd, h_eq_hyp_6104⟩ := (mem_vars_iff_mem_support v).1 core_arithmetic_eq_lem_15176
    exact h_le_hyp_6126 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_eq_hyp_6104⟩)
  have h_mem_hyp_1672 : G' ∈ IsIdealSuppAbsExistsPred p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := PolynomialRingsNs1992.submodule_abs_exists_lem_50 (δ := deg_ne_lem p 1 a₀) hγ h_step_hyp_54284 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (IsIdealSuppAbsExistsPred p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (PolynomialRingsNs1992.ideal_prime_eq_zero_lem_2 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h_step_hyp_40868⟩ := low p K r m G' (deg_ne_lem p 1 a₀) h_ne_zero_hyp_712 h_supp_mem_hyp_26 h_mem_hyp_650
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h_supp_le_hyp_2 a₀ ha₀)
  · rw [h_step_hyp_40868]
    refine PolynomialRingsNs1992.ideal_le_lem_74 ?_ Q (PolynomialRingsNs1992.witt_subspace_mem_lem_572 h_mem_hyp_1672 I)
    push_cast
    linarith

end Arithmetic2.PolynomialRingsNs1992
