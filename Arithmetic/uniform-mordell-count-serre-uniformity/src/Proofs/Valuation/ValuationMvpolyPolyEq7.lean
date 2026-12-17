module
public import Proofs.NumberField.NumberFieldMvpolyPoly105

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain PowerSeries

private theorem aeval_of_mvpoly_lem_11 {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_mem_of_mvpoly_lem_40 {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem mvpoly_eq_of_coeff_lem_2 {σ : Type} {B : MvPolynomial σ ℚ}
    (hB : ∀ m, ∃ z : ℤ, B.coeff m = z) :
    ∃ F : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) F = B := by
  classical
  choose z hz using hB
  refine ⟨∑ m ∈ B.support, MvPolynomial.monomial m (z m), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ B.support
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [MvPolynomial.coeff_monomial, hb])
      (fun h => absurd hm h)]
    simp [hz]
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp only [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hb) hm)]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem power_series_of_subring_lem {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem aux_lem_18603 : numberFieldMvpolyPowerSeriesDef_3 := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := mvpoly_eq_of_coeff_lem_2 (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have h_step_38711 : t ∈ O := le_of_lt hx
  let h_step_15089 : O := ⟨t, h_step_38711⟩
  let h_step_32393 : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have h_step_40608 : PowerSeries.map O.subtype h_step_32393 = φ := by
    ext n
    simp [h_step_32393]
  set P := PowerSeries.trunc M h_step_32393 with hP
  have h_step_26073 : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval h_step_15089) := by
    rw [← h_step_40608, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype h_step_15089
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases aux_sym_9449 : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, aux_sym_9449, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr aux_sym_9449
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let h_step_42461 : O := ⟨c, hc1⟩
  let h_step_21965 : O := (j₀ : O)
  let aux_sym_8180 : O := h_step_21965 + h_step_15089
  let aux_sym_10865 : O := h_step_21965 + P.eval h_step_15089 + h_step_15089 ^ M * h_step_42461
  have h_step_30374 : (aux_sym_8180 : L) = x := by simp [aux_sym_8180, h_step_21965, h_step_15089, t]
  have h_step_33697 : (aux_sym_10865 : L) = y := by
    have e1 : (aux_sym_10865 : L) = (j₀ : L) + O.subtype (P.eval h_step_15089) + t ^ M * c := by
      simp [aux_sym_10865, h_step_21965, h_step_42461, h_step_15089]
    rw [e1, ← h_step_26073]
    linear_combination -hc
  have aux_sym_1515 : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![aux_sym_8180, aux_sym_10865] F) := by
    rw [aeval_of_mvpoly_lem_11]
    congr 1
    ext i
    fin_cases i
    · simp [h_step_30374]
    · simp [h_step_33697]
  set I : Ideal O := Ideal.span {h_step_15089 ^ M}
  have h1 : MvPolynomial.aeval ![aux_sym_8180, aux_sym_10865] F - MvPolynomial.aeval ![aux_sym_8180, h_step_21965 + P.eval h_step_15089] F ∈ I := by
    apply aeval_mem_of_mvpoly_lem_40
    intro i
    fin_cases i
    · change aux_sym_8180 - aux_sym_8180 ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change aux_sym_10865 - (h_step_21965 + P.eval h_step_15089) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![aux_sym_8180, h_step_21965 + P.eval h_step_15089] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C h_step_21965 + Polynomial.X, Polynomial.C h_step_21965 + P]
    let h_step_24845 : Fin 2 → O⟦X⟧ := ![PowerSeries.C h_step_21965 + PowerSeries.X, PowerSeries.C h_step_21965 + h_step_32393]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval h_step_24845 F := by
      apply power_series_of_subring_lem
      have aux_sym_5060 : (PowerSeries.map O.subtype) ∘ h_step_24845 =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [h_step_24845, h_step_21965]
        · simp [h_step_24845, h_step_21965, h_step_40608]
      rw [aeval_of_mvpoly_lem_11 (PowerSeries.map O.subtype), aux_sym_5060]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have h_step_34380 : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - h_step_32393 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := aeval_mem_of_mvpoly_lem_40 (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) h_step_24845 (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, h_step_24845]
        · simpa [g, h_step_24845] using h_step_34380) F
    rw [← aeval_of_mvpoly_lem_11, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have aux_sym_398 : Polynomial.eval h_step_15089 (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![aux_sym_8180, h_step_21965 + P.eval h_step_15089] F := by
      rw [← Polynomial.coe_evalRingHom, aeval_of_mvpoly_lem_11 (Polynomial.evalRingHom h_step_15089)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, aux_sym_8180, add_comm]
      · simp [g]
    rw [← aux_sym_398, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![aux_sym_8180, aux_sym_10865] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [aux_sym_1515, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end AuxNs3019
