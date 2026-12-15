module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
import Proofs.WittSubspace.CorollariesFinrankLt70
import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart54
import Proofs.PolynomialRings.CorollariesPolynomialRings170

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain AbcStatement Arithmetic2.V.EffectiveForm CombinatoricsGraphPointsNs

private theorem core_arithmetic_le_lem_1956 {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem abelian_heights_lt_lem_142 {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (core_arithmetic_le_lem_1956 (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem witt_subspace_le_lem_258 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have h_step_hyp_48100 : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have h1 : g + 10 ≤ G^[3] g := hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 2 g) h_step_hyp_48100
  have h2 : G (g + 10) ≤ G^[4] g := hG.abelian_heights_le_lem_2 h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.abelian_heights_le_lem_2 h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.abelian_heights_le_lem_2 (hG.core_arithmetic_le_lem_262 0 g)) (by norm_num)
  have core_arithmetic_eq_lem_23628 : g ≤ G^[5] g := hG.core_arithmetic_le_lem_262 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have h_dvd_hyp_98 : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have h_eq_hyp_32 : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.tensor_liouville_le_lem_8 h_dvd_hyp_98 (hG.tensor_liouville_le_lem_8 le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ h_eq_hyp_32) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem abelian_heights_eq_zero_lem_62 {x : Fin 2 → F} (hx : x 1 = 0) : primeSpectrumLogHeightFinrankDef x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [primeSpectrumLogHeightFinrankDef, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem abelian_heights_le_of_poly_prime_spectrum_lem {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    abelianHeightsDef_528 P a ≤ primeSpectrumIdealNormIdealDef_10 U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => hU v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2
  rw [abelianHeightsDef_528, primeSpectrumIdealNormIdealDef_10]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
  exact hU v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2

private theorem abelian_heights_iff_of_prime_spectrum_lem_8 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : SchemesCurvesNs516 v β (c • x) ↔ SchemesCurvesNs516 v β x := by
  have core_arithmetic_eq_lem_15176 : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [SchemesCurvesNs516, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ core_arithmetic_eq_lem_15176

omit [NumberField F] in
private theorem abelian_heights_eq_lem_42 {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![mvpoly_poly_finrank_eq_zero_lem x, 1] := by
  ext j
  fin_cases j
  · simp only [mvpoly_poly_finrank_eq_zero_lem, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem abelian_heights_eq_lem_3226 : IsFinrankLePred50 := by
  intro G G' hL hRoot h_step_hyp_24628 h_step_hyp_47012 h_step_hyp_8572 h_eq_hyp_8428 g F _ _ hF h_eq_hyp_5778 d f α β hd hf hβ hα0 hα
    h_norm_le_hyp_172 n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, IsPolyCoeffNatDegLePred6, hP⟩ := h_step_hyp_47012 F d f β hd h_norm_le_hyp_172
  have hf' : IsPolyLePred (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, h_eq_hyp_9568⟩ := h_eq_hyp_8428 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := witt_subspace_le_lem_258 hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, h_finrank_le_hyp_142⟩ := h_step_hyp_8572 g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.zmodZmodDef_10 α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ primeSpectrumLogHeightFinrankDef x := by simpa using h_finrank_le_hyp_142 (by omega)
  have h_eq_hyp_6070 : ((E * (k + G g + 1) : ℕ) : ℝ) < primeSpectrumLogHeightFinrankDef x :=
    lt_of_lt_of_le (by exact_mod_cast abelian_heights_lt_lem_142 hk) hxk
  have h_le_hyp_8370 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h_step_hyp_9876 : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast h_le_hyp_8370
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [abelian_heights_eq_zero_lem_62 h] at h_eq_hyp_6070
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := mvpoly_poly_finrank_eq_zero_lem x
  have h_lt_hyp_1910 : ht a = primeSpectrumLogHeightFinrankDef x := abelian_heights_eq_lem_1474 F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.core_arithmetic_le_lem_36 (g + 10)).le
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := (h_eq_hyp_5778 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have h_finrank_le_hyp_42 : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast IsPolyCoeffNatDegLePred6
    linarith
  have h_coeff_eq_hyp_52 : 2 * primeSpectrumLogHeightFinrankDef x - G (G (g + 10)) ≤ abelianHeightsDef_528 P a := by
    have := mul_le_mul_of_nonneg_right h_finrank_le_hyp_42 ((log_height_le_lem_88 a).trans_eq h_lt_hyp_1910)
    rw [h_lt_hyp_1910] at witt_subspace_prop_of_mvpoly_poly_lem_138
    linarith
  obtain ⟨T, hT, h_val_lt_hyp_40⟩ := h_step_hyp_24628 F (f.zmodZmodDef_10 α) β (k + G g)
  obtain ⟨v, hva, mvpolyPolyMatrixDef_154, h_step_hyp_31148⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (abelian_heights_le_of_poly_prime_spectrum_lem (S ∪ T) hno).trans (witt_subspace_le_of_prime_spectrum_lem S T)
    have h_le_hyp_9822 : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at h_eq_hyp_6070 h_step_hyp_9876 hT h_le_hyp_9822 hsum
    linarith
  rw [Finset.mem_union, not_or] at h_step_hyp_31148
  have hx' : x = x 1 • ![a, 1] := abelian_heights_eq_lem_42 hx1
  have hshift : ∀ s, f.zmodZmodDef_10 α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← polynomial_rings_eq_lem_5564, ← hx']
    simp only [hx, zmodZmodDef_10]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨h_step_hyp_35970, h_step_hyp_2550⟩ := h_eq_hyp_9568 v h_step_hyp_31148.1 a hva mvpolyPolyMatrixDef_154
  refine ⟨v, by rw [hshift, abelian_heights_iff_of_prime_spectrum_lem_8 (pow_ne_zero _ hx1)]; exact h_step_hyp_35970, fun m hm coeff_ne_zero_of_val_lem => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact h_val_lt_hyp_40 v h_step_hyp_31148.2 m hmN coeff_ne_zero_of_val_lem
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, abelian_heights_iff_of_prime_spectrum_lem_8 (pow_ne_zero _ hx1)]
    exact h_step_hyp_2550 s (by omega)

end Corollaries.AbelianHeightsNs156
