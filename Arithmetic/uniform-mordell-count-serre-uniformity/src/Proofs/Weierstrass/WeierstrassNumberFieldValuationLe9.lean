module

public import Proofs.Weierstrass.WeierstrassNumberFieldPowerSeries3
public import Proofs.Prime.PrimeEq
public import Proofs.NumberField.NumberFieldValuationPolyLe21
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurentNeZero
public import Proofs.Weierstrass.WeierstrassMatrixZmodEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma aux_sym_5099 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℕ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma aux_le_lem_9178 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma le_of_number_field_lem_125 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x y : K} (hy : w.valuation K y ≤ 1)
    (h : w.valuation K (x * y) = 1) : 1 ≤ w.valuation K x := by
  rw [map_mul] at h
  calc (1 : _) = w.valuation K x * w.valuation K y := h.symm
    _ ≤ w.valuation K x * 1 := mul_le_mul' le_rfl hy
    _ = _ := mul_one _

private lemma le_of_number_field_lem_87 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x c d : K} (hc : w.valuation K c ≤ 1)
    (hd : w.valuation K d ≤ 1) (h : x ^ 2 = c + d * x) : w.valuation K x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h3 : w.valuation K (d * x) ≤ w.valuation K x := by
    rw [map_mul]
    calc w.valuation K d * w.valuation K x ≤ 1 * w.valuation K x := mul_le_mul' hd le_rfl
      _ = _ := one_mul _
  have hsq : w.valuation K x * w.valuation K x ≤ w.valuation K x * 1 := by
    rw [← map_mul, ← pow_two, h, mul_one]
    exact (Valuation.map_add _ _ _).trans (max_le (hc.trans hlt.le) h3)
  have hx0 : (0 : _) < w.valuation K x := lt_trans zero_lt_one hlt
  exact absurd (le_of_mul_le_mul_left hsq hx0) (not_le.mpr hlt)

private lemma le_of_number_field_alg_hom_lem_4 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) {e : ℕ} (he : 0 < e)
    (aux_sym_1515 : ∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) {x : L}
    (h : w'.valuation L' (algebraMap L L' x) ≤ 1) : w.valuation L x ≤ 1 := by
  rw [aux_sym_1515] at h
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.mpr (one_lt_pow₀ hlt he.ne'))

private lemma le_of_number_field_lem_34 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {θ : K} (hθ : w.valuation K θ ≤ 1) (c d : ℤ) :
    w.valuation K ((c : K) + d * θ) ≤ 1 := by
  refine (Valuation.map_add _ _ _).trans (max_le (aux_le_lem_9178 w c) ?_)
  rw [map_mul]
  exact mul_le_one' (aux_le_lem_9178 w d) hθ

private lemma poly_laurent_of_power_series_lem {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma power_series_of_ring_hom_lem_2 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {j₀ : ℤ} {u : L}
    {φ : L⟦X⟧} (h : auxDef_9398 (j₀ : L) u φ) : auxDef_9398 (j₀ : L') (f u) (PowerSeries.map f φ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hd : ∀ χ : L⟦X⟧, PowerSeries.map f (PowerSeries.derivative (R := L) χ) =
      PowerSeries.derivative (R := L') (PowerSeries.map f χ) := by
    intro χ
    ext n
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  refine ⟨?_, by rw [coeff_map, h1], ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  rintro x y rfl rfl
  have := congrArg (PowerSeries.map f) (h2 _ _ rfl rfl)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hd, PowerSeries.map_X,
    map_intCast] at this
  rw [show (C (j₀ : L') : L'⟦X⟧) = (j₀ : L'⟦X⟧) from map_intCast C j₀]
  exact this

private lemma aux_sym_9488 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {p : ℕ}
    {j₀ : ℤ} {u : L} (h : auxDef_1142 p j₀ u) : auxDef_1142 p j₀ (f u) := by
  obtain ⟨a, b, θ, h | h⟩ := h
  · refine ⟨a, b, f θ, Or.inl ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2
  · refine ⟨a, b, f θ, Or.inr ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2

theorem aux_lem_29582 : auxDef_1174 := by
  intro h_step_14678 h_step_16359 h_step_11687 h_step_9318 h_step_33908 h_step_21099 h_step_47448 hAI L _ _ w p j₀ u φ hp h5 h_step_14477 h_step_5457 h_step_38998
  obtain ⟨a, b, θ, h_step_49023⟩ := id h_step_5457
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases h_step_49023 with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_30577 : w.valuation L 6 ≤ 1 := by exact_mod_cast aux_sym_5099 w 6
  have h_step_35262 : w.valuation L 6 = 1 :=
    le_antisymm h_step_30577 (le_of_number_field_lem_125 w (aux_sym_5099 w p) h_step_14477)
  have hvp : w.valuation L (p : L) = 1 :=
    le_antisymm (aux_sym_5099 w p)
      (le_of_number_field_lem_125 w h_step_30577 (by rwa [mul_comm] at h_step_14477))
  have hm1 : w.valuation L (-1) ≤ 1 := by simp
  have h_step_11845 : w.valuation L θ ≤ 1 := by
    rcases h_step_49023 with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩
    · exact le_of_number_field_lem_87 w (d := 0) hm1 (by simp) (by linear_combination hθ)
    · exact le_of_number_field_lem_87 w hm1 hm1 (by linear_combination hθ)
  have hu1 : w.valuation L u = 1 := by
    rcases h_step_49023 with ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩
    · have h_step_45611 : ((a : L) + b * θ) * ((a : L) - b * θ) = p := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have h_step_2030 : (p : L) ^ 2 * (u * ((a : L) - b * θ) ^ 4 - p ^ 2) = 0 := by
        linear_combination ((a : L) - b * θ) ^ 4 * hu + ((((a : L) + b * θ) ^ 3 *
          ((a : L) - b * θ) ^ 3) + (((a : L) + b * θ) ^ 2 * ((a : L) - b * θ) ^ 2) * p +
          (((a : L) + b * θ) * ((a : L) - b * θ)) * p ^ 2 + (p : L) ^ 3) * h_step_45611
      have h_step_15589 : u * (((a : L) - b * θ) ^ 4 / p ^ 2) = 1 := by
        rcases mul_eq_zero.mp h_step_2030 with h | h
        · exact absurd h (pow_ne_zero 2 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b * θ) ≤ 1 := by
        have := le_of_number_field_lem_34 w h_step_11845 a (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have aux_sym_10764 : w.valuation L (u * p ^ 2) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (le_of_number_field_lem_34 w h_step_11845 a b) 4
      refine le_antisymm ?_ (le_of_number_field_lem_125 w ?_ (by rw [h_step_15589, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at aux_sym_10764
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 4
    · have h_step_45611 : ((a : L) + b * θ) * ((a : L) - b - b * θ) = p := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have h_step_2030 : (p : L) ^ 3 * (u * ((a : L) - b - b * θ) ^ 6 - p ^ 3) = 0 := by
        linear_combination ((a : L) - b - b * θ) ^ 6 * hu + ((((a : L) + b * θ) *
          ((a : L) - b - b * θ)) ^ 5 + (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 4 * p +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 3 * p ^ 2 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 2 * p ^ 3 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) * p ^ 4 + (p : L) ^ 5) * h_step_45611
      have h_step_15589 : u * (((a : L) - b - b * θ) ^ 6 / p ^ 3) = 1 := by
        rcases mul_eq_zero.mp h_step_2030 with h | h
        · exact absurd h (pow_ne_zero 3 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b - b * θ) ≤ 1 := by
        have := le_of_number_field_lem_34 w h_step_11845 (a - b) (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have aux_sym_10764 : w.valuation L (u * p ^ 3) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (le_of_number_field_lem_34 w h_step_11845 a b) 6
      refine le_antisymm ?_ (le_of_number_field_lem_125 w ?_ (by rw [h_step_15589, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at aux_sym_10764
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 6
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have h_step_54337 : θ ≠ 0 := by
    rintro rfl
    rcases h_step_49023 with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩ <;> norm_num at hθ
  obtain ⟨L', _, _, _, w', e, -, -, s, he0, aux_sym_1515, -, -, hs, aux_sym_2720⟩ :=
    h_step_11687 L (aux_sym_4300 j₀ (0 : L)) w j₀ p (aux_ne_zero_lem_512 hj) hp hj
      (fun h => aux_ne_zero_lem_1169 h) (fun h => aux_ne_zero_lem_450 h) h_step_35262
      (by rw [aux_eq_lem_15672 hj]; exact aux_le_lem_9178 w j₀)
      (by rw [aux_eq_lem_15672 hj, sub_self, map_zero]; exact zero_lt_one)
  set f := algebraMap L L' with hf
  have h_step_8511 : w'.valuation L' (6 * p : L') = 1 := by
    have h := aux_sym_1515 (6 * p)
    rwa [h_step_14477, one_pow, map_mul, map_ofNat, map_natCast] at h
  have h_step_41659 : w'.valuation L' 6 = 1 := by
    have h := aux_sym_1515 6
    rwa [h_step_35262, one_pow, map_ofNat] at h
  have h_step_19382 : (j₀ = 1728 ∧ f θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ f θ ^ 2 + f θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := by
    rcases h_step_49023 with ⟨h1, hθ, hab, -⟩ | ⟨h1, hθ, hab, -⟩
    · exact Or.inl ⟨h1, by simpa using congrArg f hθ, hab⟩
    · exact Or.inr ⟨h1, by simpa using congrArg f hθ, hab⟩
  have h_step_26923 : f θ ≠ 0 := (map_ne_zero f).mpr h_step_54337
  have aux_sym_4691 : (if j₀ = 1728 then f θ else f θ ^ 2) ≠ 0 := by
    split_ifs
    · exact h_step_26923
    · exact pow_ne_zero 2 h_step_26923
  obtain ⟨e₀, he₀⟩ := h_step_16359 L' (aux_sym_4300 j₀ (0 : L'))
    { u := Units.mk0 _ aux_sym_4691, r := 0, s := 0, t := 0 }
  have h_step_41414 := aux_eq_zero_lem_997 (K := L') hj (Units.mk0 _ aux_sym_4691)
    (fun h => by
      rcases h_step_19382 with ⟨-, hθ, -⟩ | ⟨h', -, -⟩
      · simp only [Units.val_mk0, h, ↓reduceIte]
        linear_combination (f θ ^ 2 - 1) * hθ
      · omega)
    (fun h => by
      rcases h_step_19382 with ⟨h', -, -⟩ | ⟨-, hθ, -⟩
      · omega
      · simp only [Units.val_mk0, show j₀ ≠ 1728 by omega, ↓reduceIte]
        linear_combination
          (f θ ^ 10 - f θ ^ 9 + f θ ^ 7 - f θ ^ 6 + f θ ^ 4 - f θ ^ 3 + f θ - 1) * hθ)
  generalize hW' : ({ u := Units.mk0 _ aux_sym_4691, r := 0, s := 0, t := 0 } : VariableChange L') •
    aux_sym_4300 j₀ (0 : L') = W' at e₀ he₀
  obtain rfl : W' = aux_sym_4300 j₀ (0 : L') := hW'.symm.trans h_step_41414
  have h_step_48278 : ∀ P, P ≠ 0 → (e₀ P).xRep 0 = aux_sym_6330 j₀ (f θ) (P.xRep 0) := by
    intro P hP
    rw [he₀ P hP]
    simp only [Units.val_mk0, aux_sym_6330, add_zero]
    rcases h_step_19382 with ⟨h', hθ, -⟩ | ⟨h', hθ, -⟩
    · simp only [h', ↓reduceIte]
      linear_combination (P.xRep 0) * hθ
    · simp only [show j₀ ≠ 1728 by omega, ↓reduceIte]
      linear_combination (f θ ^ 2 - f θ) * (P.xRep 0) * hθ
  obtain ⟨P, hPs, hP0⟩ := Finset.exists_mem_ne (s := s) (by rw [hs]; nlinarith [hp.two_le])
    (0 : (aux_sym_4300 j₀ (0 : L')).toAffine.Point)
  obtain ⟨a', b', l, Q, hprime, h_step_17229, aux_sym_2101, h_step_2929, hQx⟩ :=
    lt_of_prime_lem_24 hp h5 h_step_19382 e₀ h_step_48278 (aux_eq_zero_lem_1911 hj) P hP0 (aux_sym_2720 P hPs)
  have hpQ : p • Q = 0 := by rw [← h_step_2929]; exact addOrderOf_nsmul_eq_zero Q
  have h_step_8600 : ∀ i : ℕ, 0 < i → i < p → w'.valuation L' ((i • Q).xRep 0) ≤ 1 := by
    intro i hi hip
    have aux_sym_8036 : i • Q ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [h_step_2929] at this
      exact absurd (Nat.le_of_dvd hi this) (by omega)
    have hpi : p • (i • Q) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpQ, smul_zero]
    exact (h_step_9318 L' w' j₀ p s hj hp h5 h_step_8511 hs aux_sym_2720 (i • Q) (i • Q) hpi hpi aux_sym_8036).1
  obtain ⟨T, x, h_step_10413, hx⟩ := h_step_33908 L' j₀ p Q hj hp h5 h_step_2929
  have h_step_17582 : ∀ k : ℕ, 0 < k → k < p → ∀ n, w'.valuation L' (coeff n (x k)) ≤ 1 :=
    fun k hk hkp => (hx k hk hkp).2.2 inferInstance w' h_step_8511 h_step_8600
  have h_step_46913 : 1 < p := hp.one_lt
  obtain ⟨u', φ', h_step_17254, h_step_35573, hcong⟩ := h_step_21099 L' p j₀ a' b' l (f θ) T (x 1) (x l) hp h5 hprime
    h_step_10413 (by simpa using (hx 1 one_pos h_step_46913).1) (hx l h_step_17229 aux_sym_2101).1
    (by rw [(hx l h_step_17229 aux_sym_2101).2.1, (hx 1 one_pos h_step_46913).2.1, one_smul]; exact hQx)
  obtain ⟨G, hG, h_step_18528⟩ := h_step_47448 L' w' j₀ p T hj hp h_step_41659
    (fun k hk hkp => ⟨x k, (hx k hk hkp).1, h_step_17582 k hk hkp⟩)
  obtain ⟨U, hU, h_step_23455, h_step_49890⟩ := aux_eq_lem_15433 (K := L') hj
  have h_step_17572 : w'.valuation L' 2 = 1 := by
    refine le_antisymm (by exact_mod_cast aux_sym_5099 w' 2)
      (le_of_number_field_lem_125 w' (y := 3) (by exact_mod_cast aux_sym_5099 w' 3) ?_)
    norm_num [h_step_41659]
  have h_step_12856 : w'.valuation L' 1728 = 1 := by
    rw [show (1728 : L') = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, h_step_41659, h_step_17572]
    norm_num
  have h_step_14318 : w'.valuation L' (constantCoeff U) = 1 := by
    rw [h_step_23455]
    split_ifs
    · exact h_step_12856
    · rw [Valuation.map_neg]; exact h_step_12856
  have h_step_16482 : ∀ n, w'.valuation L' (coeff n φ') ≤ 1 := by
    refine coeff_le_of_number_field_poly_lem_6 w' (k := if j₀ = 1728 then 2 else 3)
      (by split_ifs <;> norm_num) rfl
      (fun n => ?_) h_step_14318 (G := G - (j₀ : L'⟦X⟧)) (fun n => ?_) (fun μ => ?_)
    · obtain ⟨z, hz⟩ := h_step_49890 n
      rw [hz]
      exact aux_le_lem_9178 w' z
    · rw [map_sub, ← map_intCast (C (R := L')) j₀, coeff_C]
      refine (Valuation.map_sub _ _ _).trans (max_le (h_step_18528 n) ?_)
      split_ifs
      · exact aux_le_lem_9178 w' j₀
      · rw [map_zero]; exact zero_le
    · obtain ⟨g, hg⟩ := hcong μ
      rw [hG, hU] at hg
      have key : G - (j₀ : L'⟦X⟧) - Polynomial.aeval (X ^ (if j₀ = 1728 then 2 else 3) * U)
          (trunc μ φ') = (X ^ (if j₀ = 1728 then 2 else 3) * U) ^ μ * g := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_sub, map_sub, map_intCast, map_mul, map_pow, ← hg, poly_laurent_of_power_series_lem]
      rw [key, mul_pow, ← pow_mul, mul_assoc]
      exact dvd_mul_right _ _
  have h_step_9482 : f u ≠ 0 := (map_ne_zero f).mpr hu0
  have h_step_45676 : auxDef_9398 (j₀ : L') (f u) (PowerSeries.map f φ) := power_series_of_ring_hom_lem_2 f h_step_38998
  have huniq : ∀ (v : L') (χ₁ χ₂ : L'⟦X⟧), v ≠ 0 → auxDef_9398 (j₀ : L') v χ₁ →
      auxDef_9398 (j₀ : L') v χ₂ → χ₁ = χ₂ := by
    obtain ⟨P, -, hP⟩ := h_step_14678 j₀ hj
    intro v χ₁ χ₂ aux_sym_6589 h₁ h₂
    ext n
    rw [(hP L' v χ₁ aux_sym_6589).1 h₁ n, (hP L' v χ₂ aux_sym_6589).1 h₂ n]
  have hdesc : ∀ n, w'.valuation L' (coeff n (PowerSeries.map f φ)) ≤ 1 →
      w.valuation L (coeff n φ) ≤ 1 := by
    intro n h
    rw [coeff_map] at h
    exact le_of_number_field_alg_hom_lem_4 w w' he0 aux_sym_1515 h
  rcases aux_sym_4319 L' p j₀ (f u) u' hp (aux_sym_9488 f h_step_5457) h_step_17254 with h | h
  · subst h
    intro n
    apply hdesc
    rw [huniq _ _ _ h_step_9482 h_step_45676 h_step_35573]
    exact h_step_16482 n
  · have h_step_19278 : u' ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hc0 : constantCoeff φ' = 0 := h_step_35573.1
    have hunit : IsUnit (coeff 1 φ') := by rw [h_step_35573.2.1]; exact h_step_19278.isUnit
    have hψ : PowerSeries.subst φ' (φ'.substInvOfIsUnit hunit) = X :=
      PowerSeries.subst_substInvOfIsUnit_left φ' hc0 hunit
    have h_step_15712 := hAI L' j₀ u' φ' _ hj h_step_19278 h_step_35573 (constantCoeff_substInvOfIsUnit _ _) hψ
    rw [inv_eq_of_mul_eq_one_right h] at h_step_15712
    intro n
    apply hdesc
    rw [huniq _ _ _ h_step_9482 h_step_45676 h_step_15712]
    have h_step_23203 : w'.valuation L' u' = 1 := by
      rw [← inv_eq_of_mul_eq_one_left h, map_inv₀, aux_sym_1515, hu1, one_pow, inv_one]
    refine coeff_le_of_number_field_poly_lem_6 w' one_pos (S := φ')
      (U := PowerSeries.mk fun n => coeff (n + 1) φ') ?_ (fun n => ?_) ?_ (G := X) (fun n => ?_)
      (fun μ => ?_) n
    · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const φ']
      rw [hc0, map_zero, add_zero, pow_one]
    · rw [coeff_mk]
      exact h_step_16482 (n + 1)
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, h_step_35573.2.1, h_step_23203]
    · rw [coeff_X]
      split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
    · rw [one_mul]
      exact poly_aeval_of_power_series_lem hc0 hψ μ

end AuxNs3019
