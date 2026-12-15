module
public import Proofs.AbelianHeights.CorollariesMvpolyPoly606

@[expose] public section

namespace Corollaries

open IsDedekindDomain PowerSeries

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem matrix_linear_mem_of_mvpoly_poly_lem_152 {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem mvpoly_poly_eq_lem_872 {σ : Type} {B : MvPolynomial σ ℚ}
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

private theorem polynomial_rings_dvd_lem_18 {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem polynomial_rings_eq_lem_4108 : MvpolyPolyPrimeSpectrumStruct6 := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := mvpoly_poly_eq_lem_872 (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have h_mem_hyp_2992 : t ∈ O := le_of_lt hx
  let h_mem_hyp_1224 : O := ⟨t, h_mem_hyp_2992⟩
  let h_step_hyp_36700 : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have h_mem_hyp_3136 : PowerSeries.map O.subtype h_step_hyp_36700 = φ := by
    ext n
    simp [h_step_hyp_36700]
  set P := PowerSeries.trunc M h_step_hyp_36700 with hP
  have h_step_hyp_29500 : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval h_mem_hyp_1224) := by
    rw [← h_mem_hyp_3136, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype h_mem_hyp_1224
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases matrix_linear_exists_lem_1318 : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, matrix_linear_exists_lem_1318, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr matrix_linear_exists_lem_1318
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let h_mem_hyp_3274 : O := ⟨c, hc1⟩
  let h_mem_hyp_1760 : O := (j₀ : O)
  let val_mem_fld : O := h_mem_hyp_1760 + h_mem_hyp_1224
  let polynomial_rings_eq_lem_7340 : O := h_mem_hyp_1760 + P.eval h_mem_hyp_1224 + h_mem_hyp_1224 ^ M * h_mem_hyp_3274
  have h_eq_hyp_5250 : (val_mem_fld : L) = x := by simp [val_mem_fld, h_mem_hyp_1760, h_mem_hyp_1224, t]
  have h_mem_hyp_2612 : (polynomial_rings_eq_lem_7340 : L) = y := by
    have e1 : (polynomial_rings_eq_lem_7340 : L) = (j₀ : L) + O.subtype (P.eval h_mem_hyp_1224) + t ^ M * c := by
      simp [polynomial_rings_eq_lem_7340, h_mem_hyp_1760, h_mem_hyp_3274, h_mem_hyp_1224]
    rw [e1, ← h_step_hyp_29500]
    linear_combination -hc
  have zmodDef_48 : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![val_mem_fld, polynomial_rings_eq_lem_7340] F) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
    congr 1
    ext i
    fin_cases i
    · simp [h_eq_hyp_5250]
    · simp [h_mem_hyp_2612]
  set I : Ideal O := Ideal.span {h_mem_hyp_1224 ^ M}
  have h1 : MvPolynomial.aeval ![val_mem_fld, polynomial_rings_eq_lem_7340] F - MvPolynomial.aeval ![val_mem_fld, h_mem_hyp_1760 + P.eval h_mem_hyp_1224] F ∈ I := by
    apply matrix_linear_mem_of_mvpoly_poly_lem_152
    intro i
    fin_cases i
    · change val_mem_fld - val_mem_fld ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change polynomial_rings_eq_lem_7340 - (h_mem_hyp_1760 + P.eval h_mem_hyp_1224) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![val_mem_fld, h_mem_hyp_1760 + P.eval h_mem_hyp_1224] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C h_mem_hyp_1760 + Polynomial.X, Polynomial.C h_mem_hyp_1760 + P]
    let h_step_hyp_28102 : Fin 2 → O⟦X⟧ := ![PowerSeries.C h_mem_hyp_1760 + PowerSeries.X, PowerSeries.C h_mem_hyp_1760 + h_step_hyp_36700]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval h_step_hyp_28102 F := by
      apply polynomial_rings_dvd_lem_18
      have mvpoly_poly_coeff_eq_lem_106 : (PowerSeries.map O.subtype) ∘ h_step_hyp_28102 =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [h_step_hyp_28102, h_mem_hyp_1760]
        · simp [h_step_hyp_28102, h_mem_hyp_1760, h_mem_hyp_3136]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142 (PowerSeries.map O.subtype), mvpoly_poly_coeff_eq_lem_106]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have h_eq_zero_hyp_102 : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - h_step_hyp_36700 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := matrix_linear_mem_of_mvpoly_poly_lem_152 (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) h_step_hyp_28102 (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, h_step_hyp_28102]
        · simpa [g, h_step_hyp_28102] using h_eq_zero_hyp_102) F
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.eval h_mem_hyp_1224 (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![val_mem_fld, h_mem_hyp_1760 + P.eval h_mem_hyp_1224] F := by
      rw [← Polynomial.coe_evalRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_142 (Polynomial.evalRingHom h_mem_hyp_1224)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, val_mem_fld, add_comm]
      · simp [g]
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![val_mem_fld, polynomial_rings_eq_lem_7340] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [zmodDef_48, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end Corollaries
