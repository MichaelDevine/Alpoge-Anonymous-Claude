module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs144
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphNe

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private theorem abs_le_of_coeff_lem {g : ℤ[X]} {H : ℕ} (hg : g ≠ 0) (hH : ∀ j, |g.coeff j| ≤ (H : ℤ))
    {q : ℚ} (hq : (g.map (Int.castRingHom ℚ)).IsRoot q) : |q.num| ≤ (H : ℤ) ∧ (q.den : ℤ) ≤ H := by
  set p : ℤ[X] := Polynomial.C (q.den : ℤ) * X + Polynomial.C (-q.num) with hp
  have h_ne_zero_hyp_1164 : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have mvpoly_poly_coeff_eq_lem_106 : p.map (Int.castRingHom ℚ) = Polynomial.C (q.den : ℚ) * (X - Polynomial.C q) := by
    have hn : (q.num : ℚ) = q.den * q := by rw [mul_comm, Rat.mul_den_eq_num]
    rw [hp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast, Int.cast_neg, Int.cast_natCast]
    rw [hn, mul_sub, ← C_mul, C_neg, ← sub_eq_add_neg]
  have hdvd : p.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [mvpoly_poly_coeff_eq_lem_106, (isUnit_C.mpr (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0).isUnit).mul_left_dvd]
    exact dvd_iff_isRoot.mpr hq
  have hprim : p.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 : r ∣ (q.den : ℤ) := by
      simpa only [hp, coeff_add, coeff_C_mul, coeff_X_one, coeff_C, mul_one, one_ne_zero, ite_false,
        add_zero] using hr 1
    have h0 : r ∣ q.num := by
      simpa only [hp, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C, mul_zero, ite_true, zero_add,
        dvd_neg] using hr 0
    have hcop : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact q.reduced
    exact hcop.isUnit_of_dvd' h0 h1
  obtain ⟨h, rfl⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p g hprim).mpr hdvd
  have hh : h ≠ 0 := right_ne_zero_of_mul hg
  have hlc : (p * h).leadingCoeff = q.den * h.leadingCoeff := by
    rw [leadingCoeff_mul, hp, leadingCoeff_linear h_ne_zero_hyp_1164]
  have matrix_linear_le_lem_796 : 1 ≤ |h.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hh)
  have hnn : (0 : ℤ) ≤ q.den := by positivity
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne q.num 0 with h0 | h0
    · rw [h0, abs_zero]; positivity
    have matrix_linear_mem_lem_1702 : (p * h).trailingCoeff = -q.num * h.trailingCoeff := by
      rw [trailingCoeff_mul]
      congr 1
      rw [trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr (by simpa [hp] using h0))]
      simp [hp]
    have h_submodule_mem_hyp_18 : 1 ≤ |h.trailingCoeff| := Int.one_le_abs (trailingCoeff_nonzero_iff_nonzero.mpr hh)
    calc |q.num| ≤ |q.num| * |h.trailingCoeff| := le_mul_of_one_le_right (abs_nonneg _) h_submodule_mem_hyp_18
      _ = |(p * h).trailingCoeff| := by rw [matrix_linear_mem_lem_1702, abs_mul, abs_neg]
      _ ≤ H := hH _
  · calc (q.den : ℤ) ≤ q.den * |h.leadingCoeff| := le_mul_of_one_le_right hnn matrix_linear_le_lem_796
      _ = |(p * h).leadingCoeff| := by rw [hlc, abs_mul, abs_of_nonneg hnn]
      _ ≤ H := hH _

theorem poly_card_exists_of_separable_lem {f : ℚ[X]} {e H : ℕ} (hf : f.Separable) (h0 : IsNcardAbsEqZeroPred2 f = 0)
    (hs : AbelianHeightsNs242 f e H) :
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) ∧ l.card ≤ e ∧
      ∀ i ∈ l, AbelianHeightsNs242 (X - Polynomial.C i) 1 H := by
  obtain ⟨m, hm0, h_log_height_le_hyp_20, IsPolyCoeffNatDegLePred6, hcoeff⟩ := hs
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hlift : Polynomial.C (m : ℚ) * f ∈ lifts (Int.castRingHom ℚ) :=
    (lifts_iff_coeff_lifts _).mpr fun n =>
      let ⟨z, _, hz⟩ := hcoeff n; ⟨z, by rw [eq_intCast]; exact hz⟩
  obtain ⟨g, hg⟩ := (mem_lifts _).mp hlift
  have h_le_hyp_6738 : ∀ j, |g.coeff j| ≤ (H : ℤ) := by
    intro j
    obtain ⟨z, h_mem_hyp_3410, hz⟩ := hcoeff j
    have : (g.coeff j : ℚ) = z := by rw [hz, ← hg, coeff_map]; rfl
    rw [Int.cast_inj.mp this]
    exact h_mem_hyp_3410
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hg
    exact hg.elim hm hf.ne_zero
  obtain ⟨c, l, hc, hfl⟩ := combinatorics_graph_ne_zero_lem_218 f hf h0
  refine ⟨c, l, hc, hfl, ?_, ?_⟩
  · rw [natDegree_C_mul hm, hfl, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card] at IsPolyCoeffNatDegLePred6
    exact IsPolyCoeffNatDegLePred6
  intro i hi
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (g.map (Int.castRingHom ℚ)).IsRoot i := by
    rw [hg, IsRoot.def, eval_mul, hfl, eval_mul, eval_prod,
      Finset.prod_eq_zero hi (by simp), mul_zero, mul_zero]
  obtain ⟨hnum, hden⟩ := abs_le_of_coeff_lem hg0 h_le_hyp_6738 witt_subspace_prop_of_mvpoly_poly_lem_138
  refine ⟨i.den, i.den_pos, by exact_mod_cast hden, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · intro j
    have hni : (i.den : ℚ) * i = i.num := by rw [mul_comm]; exact Rat.mul_den_eq_num i
    rcases j with _ | _ | j
    · exact ⟨-i.num, by rw [abs_neg]; exact hnum, by simp [hni]⟩
    · exact ⟨i.den, by simpa using hden, by simp⟩
    · exact ⟨0, by simp, by simp [coeff_X]⟩

end Corollaries
