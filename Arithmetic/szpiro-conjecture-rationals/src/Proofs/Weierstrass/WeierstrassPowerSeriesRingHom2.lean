module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve

private lemma of_weierstrass_power_series_lem_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P) :
    weierstrassPowerSeriesDef_6 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1,
      map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
      map_zero]
  · have h := congrArg (PowerSeries.map f) h3
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C] at h
    simpa using h

private lemma eq_of_weierstrass_power_series_lem_4 (hU : weierstrassPowerSeriesDef) (hT : weierstrassCoeffDef)
    (W : WeierstrassCurve ℤ) {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) :
    ∃ P ψ, P.1 = t ∧ weierstrassPowerSeriesDef_8 W P ψ := by
  obtain ⟨w, hw, -⟩ := hU ℤ W t ht
  obtain ⟨ψ, hψ, -⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).1 _ (of_weierstrass_power_series_lem_7 _ hw)
  exact ⟨(t, w), ψ, rfl, hw, hψ⟩

private lemma coeff_lt_of_weierstrass_power_series_lem (hT : weierstrassCoeffDef) {W : WeierstrassCurve ℤ}
    {P Q : ℤ⟦X⟧ × ℤ⟦X⟧} {φ ψ : ℚ⟦X⟧} (hP : weierstrassPowerSeriesDef_8 W P φ) (hQ : weierstrassPowerSeriesDef_8 W Q ψ)
    {n : ℕ} (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    (∀ j < n, coeff j φ = coeff j ψ) ∧
      ((coeff n P.1 - coeff n Q.1 : ℤ) : ℚ) = coeff n φ - coeff n ψ := by
  have h' : ∀ j < n, coeff j (P.1.map (Int.castRingHom ℚ)) =
      coeff j (Q.1.map (Int.castRingHom ℚ)) := by
    intro j hj
    rw [coeff_map, coeff_map, h j hj]
  obtain ⟨h1, h2⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).2 _ _ φ ψ
    (of_weierstrass_power_series_lem_7 _ hP.1) (of_weierstrass_power_series_lem_7 _ hQ.1) hP.2 hQ.2 n
  refine ⟨h1.1 h', ?_⟩
  rw [← h2 h', coeff_map, coeff_map]
  push_cast
  rfl

private noncomputable def weierstrassPowerSeriesCoeffDef (W : WeierstrassCurve ℤ) (χ : ℚ⟦X⟧) (p n : ℕ) : ℚ :=
  (p * coeff n χ - (if p ∣ n then aux_sym_1277 W p * coeff (n / p) χ else 0) +
    (if p ^ 2 ∣ n then aux_sym_3242 W p * coeff (n / p ^ 2) χ else 0)) / p

private lemma coeff_eq_of_weierstrass_power_series_lem_3 {W : WeierstrassCurve ℤ} {φ ψ : ℚ⟦X⟧} (hφ : weierstrassPowerSeriesPrimeDef_2 W φ)
    (hψ : weierstrassPowerSeriesPrimeDef_2 W ψ) (h_step_1004 : constantCoeff φ = 0) (h_step_43690 : constantCoeff ψ = 0) {n : ℕ}
    (h : ∀ j < n, coeff j φ = coeff j ψ) : ∃ c : ℤ, coeff n φ - coeff n ψ = c := by
  have h_step_41736 : ∀ k : ℕ, 1 < k → coeff (n / k) φ = coeff (n / k) ψ := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        h_step_1004, h_step_43690]
    · exact h _ (Nat.div_lt_self hn hk)
  have hden : ∀ p : ℕ, p.Prime → ¬ p ∣ (coeff n φ - coeff n ψ).den := by
    intro p hp hpd
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : weierstrassPowerSeriesCoeffDef W φ p n - weierstrassPowerSeriesCoeffDef W ψ p n = coeff n φ - coeff n ψ := by
      unfold weierstrassPowerSeriesCoeffDef
      rw [h_step_41736 p hp.one_lt, h_step_41736 (p ^ 2) (Nat.one_lt_pow two_ne_zero hp.one_lt)]
      field_simp
      ring
    have hdvd := Rat.sub_den_dvd (weierstrassPowerSeriesCoeffDef W φ p n) (weierstrassPowerSeriesCoeffDef W ψ p n)
    rw [e] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans hdvd) with h1 | h1
    · exact hφ p n hp h1
    · exact hψ p n hp h1
  have aux_sym_1538 : (coeff n φ - coeff n ψ).den = 1 := by
    by_contra aux_sym_8036
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd aux_sym_8036
    exact hden p hp hpd
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one aux_sym_1538).symm⟩

private def weierstrassPowerSeriesCoeffDef_2 (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) (n : ℕ) (t : ℤ⟦X⟧) : Prop :=
  constantCoeff t = 0 ∧ ∃ P ψ, P.1 = t ∧ weierstrassPowerSeriesDef_8 W P ψ ∧ ∀ j < n, coeff j ψ = coeff j φ

private lemma aux_lem_2432 (hU : weierstrassPowerSeriesDef) (hT : weierstrassCoeffDef)
    (hL : weierstrassPowerSeriesDef_10) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (h_step_1004 : constantCoeff φ = 0)
    (hφ : weierstrassPowerSeriesPrimeDef_2 W φ) {n : ℕ} {t : ℤ⟦X⟧} (ht : weierstrassPowerSeriesCoeffDef_2 W φ n t) :
    ∃ t', weierstrassPowerSeriesCoeffDef_2 W φ (n + 1) t' ∧ ∀ j < n, coeff j t' = coeff j t := by
  obtain ⟨aux_sym_9449, P, ψ, rfl, hP, h_step_43093⟩ := ht
  obtain ⟨c, hc⟩ :=
    coeff_eq_of_weierstrass_power_series_lem_3 hφ (hL W P ψ hP) h_step_1004 hP.2.1 (fun j hj => (h_step_43093 j hj).symm)
  have hcoeff : ∀ j, coeff j (P.1 + C c * X ^ n) = coeff j P.1 + if j = n then c else 0 := by
    intro j
    rw [map_add, coeff_C_mul_X_pow]
  have h_step_42759 : constantCoeff (P.1 + C c * X ^ n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff, coeff_zero_eq_constantCoeff_apply, aux_sym_9449]
    split_ifs with h0
    · subst h0
      have hc0 : (c : ℚ) = 0 := by
        rw [← hc, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h_step_1004,
          hP.2.1, sub_zero]
      rw [zero_add]
      exact_mod_cast hc0
    · rfl
  obtain ⟨Q, χ, h_step_8187, hQ⟩ := eq_of_weierstrass_power_series_lem_4 hU hT W h_step_42759
  have aux_sym_8976 : ∀ j < n, coeff j Q.1 = coeff j P.1 := by
    intro j hj
    rw [h_step_8187, hcoeff, ite_eq_right hj.ne, add_zero]
  obtain ⟨h1, h2⟩ := coeff_lt_of_weierstrass_power_series_lem hT hQ hP aux_sym_8976
  refine ⟨_, ⟨h_step_42759, Q, χ, h_step_8187, hQ, ?_⟩, fun j hj => by rw [hcoeff, ite_eq_right hj.ne, add_zero]⟩
  intro j hj
  rcases Nat.lt_add_one_iff_lt_or_eq.1 hj with hj | rfl
  · rw [h1 j hj, h_step_43093 j hj]
  · rw [h_step_8187, hcoeff, ite_eq_left rfl] at h2
    push_cast at h2
    linarith

private lemma aux_lem_15894 (hU : weierstrassPowerSeriesDef) (hT : weierstrassCoeffDef)
    (hL : weierstrassPowerSeriesDef_10) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (h_step_1004 : constantCoeff φ = 0)
    (hφ : weierstrassPowerSeriesPrimeDef_2 W φ) : ∃ s : ℕ → ℤ⟦X⟧, (∀ n, weierstrassPowerSeriesCoeffDef_2 W φ n (s n)) ∧
      ∀ n, ∀ j < n, coeff j (s (n + 1)) = coeff j (s n) := by
  have base : weierstrassPowerSeriesCoeffDef_2 W φ 0 0 := by
    obtain ⟨P, ψ, hP1, hP⟩ := eq_of_weierstrass_power_series_lem_4 hU hT W (t := 0) (map_zero _)
    exact ⟨map_zero _, P, ψ, hP1, hP, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  choose! g hg hg' using fun n (t : ℤ⟦X⟧) (ht : weierstrassPowerSeriesCoeffDef_2 W φ n t) =>
    aux_lem_2432 hU hT hL h_step_1004 hφ ht
  have hs : ∀ n, weierstrassPowerSeriesCoeffDef_2 W φ n (Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact hg n _ ih
  exact ⟨fun n => Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n, hs, fun n => hg' n _ (hs n)⟩

public theorem aux_lem_10073 : auxDef_10186 := by
  intro hU hT hL W φ h_step_1004 hφ
  obtain ⟨s, hs, hss⟩ := aux_lem_15894 hU hT hL h_step_1004 hφ
  have hstab : ∀ j m, j < m → coeff j (s m) = coeff j (s (j + 1)) := by
    intro j m hm
    induction m with
    | zero => exact absurd hm (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hm with h | h
      · rw [hss m j h, ih h]
      · rw [h]
  have aux_sym_4786 : constantCoeff (PowerSeries.mk fun j => coeff j (s (j + 1))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact (hs 1).1
  obtain ⟨P, ψ, hP1, hP⟩ := eq_of_weierstrass_power_series_lem_4 hU hT W aux_sym_4786
  have hψ : ψ = φ := by
    ext n
    obtain ⟨-, Q, χ, h_step_8187, hQ, h_step_43093⟩ := hs (n + 1)
    have aux_sym_8976 : ∀ j < n + 1, coeff j P.1 = coeff j Q.1 := by
      intro j hj
      rw [hP1, h_step_8187, coeff_mk, hstab j (n + 1) hj]
    rw [(coeff_lt_of_weierstrass_power_series_lem hT hP hQ aux_sym_8976).1 n (Nat.lt_add_one n), h_step_43093 n (Nat.lt_add_one n)]
  exact ⟨P, hψ ▸ hP⟩

end AuxNs3019
