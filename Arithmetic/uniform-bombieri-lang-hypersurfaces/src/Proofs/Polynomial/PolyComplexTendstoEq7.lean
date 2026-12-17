module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Valuation.ValuationMvpolyPoly10

@[expose] public section

namespace AuxNs3019.AuxNs273


open Polynomial Filter

private lemma poly_coeff_eq_of_complex_lem {Q : ℂ[X][X]} {x : ℂ} {e : ℕ}
    (aux_sym_2075 : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i) (i : ℕ) :
    Q.coeff i = (X - C x) ^ ((Q.natDegree - i) * e) *
      (Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)) := by
  have hm : ((X - C x) ^ ((Q.natDegree - i) * e)).Monic := (monic_X_sub_C x).pow _
  have h := modByMonic_add_div (Q.coeff i) ((X - C x) ^ ((Q.natDegree - i) * e))
  rw [(modByMonic_eq_zero_iff_dvd hm).2 (aux_sym_2075 i), zero_add] at h
  exact h.symm

theorem of_poly_complex_lem {Q : ℂ[X][X]} (hQ : Q.Monic) {x z₀ : ℂ} {e : ℕ}
    {J : ℂ → ℂ} (aux_sym_5952 : ContinuousAt J z₀) (hJx : J z₀ = x)
    (h_step_9750 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, J z ≠ x)
    {ι : Type*} [Fintype ι] {F H : ι → ℂ → ℂ} (hH : ∀ k, ContinuousAt (H k) z₀)
    (hF : ∀ᶠ z in nhds z₀, ∀ k, F k z = (J z - x) ^ e * H k z)
    (aux_sym_8200 : ∀ᶠ z in nhds z₀, Q.map (evalRingHom (J z)) = ∏ k, (X - C (F k z)))
    (aux_sym_2075 : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i) (k₀ : ι) :
    (polyFinsetCoeffDef_4 Q x e).IsRoot (H k₀ z₀) := by
  let g : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (Q.natDegree + 1),
    (Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval (J z) * H k₀ z ^ i
  have hg : Tendsto g (nhds z₀) (nhds (g z₀)) :=
    tendsto_finsetSum _ fun i _ =>
      ((Polynomial.continuous _).continuousAt.comp aux_sym_5952).mul ((hH k₀).pow i)
  have aux_sym_6647 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, g z = 0 := by
    filter_upwards [h_step_9750, eventually_nhdsWithin_of_eventually_nhds hF,
      eventually_nhdsWithin_of_eventually_nhds aux_sym_8200] with z hz h_step_9177 hpz
    have ht : J z - x ≠ 0 := sub_ne_zero.2 hz
    have aux_sym_5102 : (Q.map (evalRingHom (J z))).eval (F k₀ z) = 0 := by
      rw [hpz, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp)
    rw [eval_map, eval₂_eq_sum_range, h_step_9177 k₀] at aux_sym_5102
    have key : ∀ i ∈ Finset.range (Q.natDegree + 1),
        (evalRingHom (J z)) (Q.coeff i) * ((J z - x) ^ e * H k₀ z) ^ i =
          (J z - x) ^ (Q.natDegree * e) *
            ((Q.coeff i /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval (J z) * H k₀ z ^ i) := by
      intro i hi
      have aux_sym_8526 : i ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      conv_lhs => rw [poly_coeff_eq_of_complex_lem aux_sym_2075 i]
      simp only [coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hde : Q.natDegree * e = (Q.natDegree - i) * e + e * i := by
        rw [mul_comm e i, ← add_mul, Nat.sub_add_cancel aux_sym_8526]
      rw [hde, pow_add, mul_pow, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at aux_sym_5102
    exact (mul_eq_zero.1 aux_sym_5102).resolve_left (pow_ne_zero _ ht)
  have h0 : g z₀ = 0 :=
    tendsto_nhds_unique (hg.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (aux_sym_6647.mono fun z hz => hz.symm))
  rw [IsRoot.def, polyFinsetCoeffDef_4, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  simpa only [g, hJx] using h0

end AuxNs3019.AuxNs273
