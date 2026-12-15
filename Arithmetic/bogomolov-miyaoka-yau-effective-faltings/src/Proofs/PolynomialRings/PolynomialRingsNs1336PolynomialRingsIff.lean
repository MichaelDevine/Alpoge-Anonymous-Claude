import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs1336

open Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma polynomial_rings_iff_of_irred_lem_2 {ϖ : O} (hϖ : Irreducible ϖ) (h : PowerSeries O) :
    algebraMap O (PowerSeries O) ϖ ∣ h ↔ PowerSeries.map (IsLocalRing.residue O) h = 0 := by
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  constructor
  · rintro ⟨q, rfl⟩
    have h0 : IsLocalRing.residue O ϖ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, hmax]
      exact Ideal.mem_span_singleton_self ϖ
    rw [map_mul, PowerSeries.algebraMap_apply, PowerSeries.map_C]
    simp [h0]
  · intro h0
    have hc : ∀ n, ϖ ∣ PowerSeries.coeff n h := by
      intro n
      have : IsLocalRing.residue O (PowerSeries.coeff n h) = 0 := by
        simpa using congrArg (PowerSeries.coeff n) h0
      rwa [IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton] at this
    choose b hb using hc
    refine ⟨PowerSeries.mk b, ?_⟩
    ext n
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hb n

private lemma prime_eq_of_irred_lem {ϖ : O} (hϖ : Irreducible ϖ) : Prime (algebraMap O (PowerSeries O) ϖ) := by
  have det_exists_lem_30 := polynomial_rings_iff_of_irred_lem_2 hϖ
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C] at this
    exact hϖ.ne_zero (by simpa using this)
  · intro hu
    have h0 := (det_exists_lem_30 _).mp dvd_rfl
    have hu' := hu.map (PowerSeries.map (IsLocalRing.residue O))
    rw [h0] at hu'
    exact not_isUnit_zero hu'
  · intro a b hab
    rw [det_exists_lem_30, map_mul] at hab
    rcases mul_eq_zero.mp hab with h | h
    · exact Or.inl ((det_exists_lem_30 a).mpr h)
    · exact Or.inr ((det_exists_lem_30 b).mpr h)

private lemma polynomial_rings_exists_lem_380 {A : Type} [CommRing A] (π : A) (f : Fin 3 → A)
    (h : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ f l) : ∃ e, (∀ l, π ^ e ∣ f l) ∧ ∃ l, ¬ π ^ (e + 1) ∣ f l := by
  classical
  refine ⟨Nat.find h, fun l => ?_, Nat.find_spec h⟩
  by_cases h0 : Nat.find h = 0
  · rw [h0, pow_zero]
    exact one_dvd _
  · have artin_galois_exists_of_submodule_matrix_lem := Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
    push Not at artin_galois_exists_of_submodule_matrix_lem
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    exact artin_galois_exists_of_submodule_matrix_lem l

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma deriv_eq_of_mvpoly_poly_lem_214 {A : Type} [CommRing A] [Algebra O A] (D : Derivation O A A)
    (Y : Fin 3 → A) (P : MvPolynomial (Fin 3) O) :
    D (aeval Y P) = ∑ k, aeval Y (pderiv k P) * D (Y k) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul]
    simp only [Fin.sum_univ_three, pderiv_X, map_mul, map_add]
    fin_cases n <;> simp <;> ring

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma artin_galois_eq_of_mvpoly_poly_lem_2 (Y : Fin 3 → PowerSeries O) (P : MvPolynomial (Fin 3) O) :
    eval Y (map (algebraMap O (PowerSeries O)) P) = aeval Y P := by
  rw [eval_map, aeval_def]

theorem polynomial_rings_prop_of_deriv_prime_lem {K : Type} [Field K]
    (ι : PowerSeries O →+* K) (hι : Function.Injective ι) {δ : ℕ} {G : PolynomialRingsNs232 O}
    (hG : G.IsHomogeneous δ) (h_step_hyp_55254 : IsNodal (map (IsLocalRing.residue O) G))
    {Y : Fin 3 → PowerSeries O} (hY : ∀ p : PowerSeries O, Prime p → ∃ j, ¬ p ∣ Y j)
    (h_step_hyp_59642 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0)
    (h_log_height_hyp_54 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0) {t : K} (i : Fin 3)
    (ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l))
    {a : O} (ha : a ≠ 0) (core_arithmetic_prop_lem_2528 : t * ι (algebraMap O (PowerSeries O) a) ∈ ι.range) :
    t ∈ ι.range := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ : Prime (algebraMap O (PowerSeries O) ϖ) := prime_eq_of_irred_lem hϖ
  set π : PowerSeries O := algebraMap O (PowerSeries O) ϖ with h_step_hyp_21618
  set D := PowerSeries.derivative (R := O) with h_step_hyp_8568
  simp only [pderiv_map, artin_galois_eq_of_mvpoly_poly_lem_2] at h_step_hyp_59642 h_log_height_hyp_54 ht
  obtain ⟨j, hj⟩ := hY π hπ
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ := h_log_height_hyp_54
  have hfin : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ aeval Y (pderiv l G) := by
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit h_ne_zero_hyp_608
    exact ⟨n, convexMeasureDef_642, hn⟩
  obtain ⟨e, he, l1, val_fld_1682⟩ := polynomial_rings_exists_lem_380 π (fun l => aeval Y (pderiv l G)) hfin
  set w : Fin 3 → PowerSeries O := fun k => Y j * D (Y k) - D (Y j) * Y k with hw
  have h_dvd_hyp_124 : ∀ k, π ^ e ∣ w k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨linear_recurrence_eq_lem_486, schemes_curves_mem_lem_272⟩ := hcon
    have hex : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ w l :=
      ⟨e, linear_recurrence_eq_lem_486, fun h => schemes_curves_mem_lem_272 ((pow_dvd_pow π (Nat.le_succ e)).trans h)⟩
    obtain ⟨μ, hμ, linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := polynomial_rings_exists_lem_380 π w hex
    have h_exp_le_hyp_42 : μ < e := by
      by_contra hle
      push Not at hle
      exact schemes_curves_mem_lem_272 ((pow_dvd_pow π hle).trans (hμ linear_recurrence_eq_lem_486))
    choose polynomial_rings_lt_lem_158 hw0 using hμ
    have h_le_hyp_568 : ¬ π ∣ polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_476 := by
      intro h
      apply core_arithmetic_exists_lem_758
      rw [hw0 linear_recurrence_eq_lem_476, pow_succ]
      exact mul_dvd_mul_left _ h
    have hH : ∀ l, π ∣ ∑ k, aeval Y (pderiv k (pderiv l G)) * polynomial_rings_lt_lem_158 k := by
      intro l
      obtain ⟨h, hh⟩ := he l
      have hD : D (aeval Y (pderiv l G)) = ∑ k, aeval Y (pderiv k (pderiv l G)) * D (Y k) :=
        deriv_eq_of_mvpoly_poly_lem_214 D Y _
      have hE : ∑ k, Y k * aeval Y (pderiv k (pderiv l G)) = (δ - 1) • aeval Y (pderiv l G) := by
        have := congrArg (aeval Y) (hG.pderiv (i := l)).sum_X_mul_pderiv
        simpa [map_sum, map_mul, aeval_X, map_nsmul] using this
      have h_eq_hyp_6942 : D (aeval Y (pderiv l G)) = π ^ e * D h := by
        rw [hh, Derivation.leibniz, h_step_hyp_21618, ← map_pow, Derivation.map_algebraMap, smul_zero, add_zero,
          smul_eq_mul]
      have h1 : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
          π ^ e * (Y j * D h - D (Y j) * ((δ - 1) • h)) := by
        have hsum : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
            Y j * D (aeval Y (pderiv l G)) - D (Y j) * ∑ k, Y k * aeval Y (pderiv k (pderiv l G)) := by
          rw [hD]
          simp only [hw, Fin.sum_univ_three]
          ring
        rw [hsum, hE, h_eq_hyp_6942, hh]
        simp only [nsmul_eq_mul]
        ring
      have h2 : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
          π ^ μ * ∑ k, aeval Y (pderiv k (pderiv l G)) * polynomial_rings_lt_lem_158 k := by
        simp only [hw0, Fin.sum_univ_three]
        ring
      have h3 : π ^ μ * π ∣ π ^ μ * ∑ k, aeval Y (pderiv k (pderiv l G)) * polynomial_rings_lt_lem_158 k := by
        rw [← pow_succ, ← h2, h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π h_exp_le_hyp_42) _
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp h3
    let k := IsLocalRing.ResidueField O
    let L := FractionRing (PowerSeries k)
    let _ : Algebra k L := ((algebraMap (PowerSeries k) L).comp (PowerSeries.C (R := k))).toAlgebra
    let ψ : PowerSeries O →+* L :=
      (algebraMap (PowerSeries k) L).comp (PowerSeries.map (IsLocalRing.residue O))
    have hψ : ∀ h, ψ h = 0 ↔ π ∣ h := by
      intro h
      rw [polynomial_rings_iff_of_irred_lem_2 hϖ]
      simp only [ψ, RingHom.comp_apply]
      exact IsFractionRing.to_map_eq_zero_iff
    have h_eq_hyp_6194 : (algebraMap k L).comp (IsLocalRing.residue O) = ψ.comp (algebraMap O (PowerSeries O)) := by
      ext a
      simp [ψ, RingHom.algebraMap_toAlgebra, PowerSeries.map_C]
    have hcomp : ∀ P : MvPolynomial (Fin 3) O,
        aeval (ψ ∘ Y) (map (IsLocalRing.residue O) P) = ψ (aeval Y P) := by
      intro P
      rw [aeval_def, eval₂_map, h_eq_hyp_6194, aeval_def, eval₂_comp_left]
    have he1 : 1 ≤ e := by omega
    have hy := h_step_hyp_55254 L (ψ ∘ Y) (ψ ∘ polynomial_rings_lt_lem_158) j ?_ ?_ ?_ ?_ ?_
    · exact h_le_hyp_568 ((hψ _).mp (congrFun hy linear_recurrence_eq_lem_476))
    · exact fun h => hj ((hψ _).mp h)
    · have h_eq_hyp_1886 : w j = 0 := by simp only [hw]; ring
      rw [hw0 j] at h_eq_hyp_1886
      have : polynomial_rings_lt_lem_158 j = 0 := (mul_eq_zero.mp h_eq_hyp_1886).resolve_left (pow_ne_zero _ hπ.ne_zero)
      simp [this]
    · rw [hcomp, h_step_hyp_59642, map_zero]
    · funext l
      simp only [deriv_sum_eq_lem_42, pderiv_map, hcomp, Pi.zero_apply]
      exact (hψ _).mpr ((dvd_pow_self π (by omega)).trans (he l))
    · intro l _
      simp only [Function.comp_apply, pderiv_map, hcomp, ← map_mul, ← map_sum]
      exact (hψ _).mpr (hH l)
  obtain ⟨h1, h_step_hyp_26740⟩ := he l1
  have h_step_hyp_27396 : ¬ π ∣ h1 := by
    intro h
    apply val_fld_1682
    rw [h_step_hyp_26740, pow_succ]
    exact mul_dvd_mul_left _ h
  have h_step_hyp_10702 : Y j * (Y ⨯₃ fun k => D (Y k)) l1 = (Y ⨯₃ w) l1 := by
    simp only [hw, cross_apply]
    fin_cases l1 <;> simp <;> ring
  have h_dvd_hyp_78 : π ^ e ∣ Y j * (Y ⨯₃ fun k => D (Y k)) l1 := by
    rw [h_step_hyp_10702]
    simp only [cross_apply]
    fin_cases l1 <;> simp <;>
      exact dvd_sub (dvd_mul_of_dvd_right (h_dvd_hyp_124 _) _) (dvd_mul_of_dvd_right (h_dvd_hyp_124 _) _)
  obtain ⟨q, hq⟩ := h_dvd_hyp_78
  have coeff_ne_zero_of_val_lem : ∀ n, ι (π ^ n) ≠ 0 := fun n =>
    (map_ne_zero_iff ι hι).mpr (pow_ne_zero _ hπ.ne_zero)
  have key : t * ι (h1 * Y j) = ι (Y i ^ (δ - 3) * q) := by
    have h := ht l1
    rw [h_step_hyp_26740] at h
    apply mul_left_cancel₀ (coeff_ne_zero_of_val_lem e)
    calc ι (π ^ e) * (t * ι (h1 * Y j)) = (t * ι (π ^ e * h1)) * ι (Y j) := by
          simp only [map_mul]; ring
      _ = ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => D (Y k)) l1) * ι (Y j) := by rw [h]
      _ = ι (Y i ^ (δ - 3) * (Y j * (Y ⨯₃ fun k => D (Y k)) l1)) := by simp only [map_mul]; ring
      _ = ι (π ^ e) * ι (Y i ^ (δ - 3) * q) := by rw [hq]; simp only [map_mul]; ring
  obtain ⟨b, hb⟩ := core_arithmetic_prop_lem_2528
  obtain ⟨r, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hd : ¬ π ∣ h1 * Y j := fun h => (hπ.dvd_or_dvd h).elim h_step_hyp_27396 hj
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b * (h1 * Y j) = algebraMap O (PowerSeries O) a * (Y i ^ (δ - 3) * q) := by
    apply hι
    rw [map_mul, hb, map_mul ι (algebraMap O (PowerSeries O) a), ← key]
    ring
  have h_step_hyp_58322 : π ^ r ∣ b := by
    apply hπ.pow_dvd_of_dvd_mul_right r hd
    rw [supp_coeff_le_of_mvpoly_poly_lem_80, hu, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨b', hb'⟩ := h_step_hyp_58322
  have h_eq_hyp_8490 : ι (π ^ r) * ι b' = ι (π ^ r) * (t * ι (algebraMap O (PowerSeries O) u)) := by
    rw [← map_mul, ← hb', hb, hu, map_mul, map_pow, map_mul, map_pow]
    ring
  have h2' := mul_left_cancel₀ (coeff_ne_zero_of_val_lem r) h_eq_hyp_8490
  refine ⟨b' * algebraMap O (PowerSeries O) (↑u⁻¹ : O), ?_⟩
  rw [map_mul, h2', mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one, map_one, mul_one]

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs1336
