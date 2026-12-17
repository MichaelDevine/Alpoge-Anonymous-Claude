module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve

private lemma of_weierstrass_power_series_lem_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P) :
    weierstrassPowerSeriesDef_6 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    h1, map_zero], by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, h2, map_zero], ?_⟩
  have := congrArg (PowerSeries.map f) h3
  simpa [map_add, map_mul, map_pow] using this

private lemma eq_of_weierstrass_power_series_lem_7 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    weierstrassPowerSeriesDef_11 (W.map f) (P.1.map f, P.2.map f) = (weierstrassPowerSeriesDef_11 W P).map f := by
  simp [weierstrassPowerSeriesDef_11, map_sub, map_mul, map_pow, map_ofNat]

private lemma eq_of_power_series_alg_hom_lem {A : Type} [CommRing A] (g : A⟦X⟧ →ₐ[A] A⟦X⟧) (a : A) : g (C a) = C a := by
  have := g.commutes a
  simpa using this

private lemma of_weierstrass_power_series_lem_13 {A : Type} [CommRing A] {W : WeierstrassCurve A}
    {w₀ t : A⟦X⟧} (hw₀ : weierstrassPowerSeriesDef_6 W (X, w₀)) (ht : constantCoeff t = 0) :
    weierstrassPowerSeriesDef_6 W (t, w₀.subst t) := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  obtain ⟨-, h2, h3⟩ := hw₀
  refine ⟨ht, ?_, ?_⟩
  · exact constantCoeff_subst_eq_zero ht _ h2
  · have := congrArg (substAlgHom (R := A) hs) h3
    simp only [map_add, map_mul, map_pow, eq_of_power_series_alg_hom_lem, substAlgHom_X] at this
    rw [coe_substAlgHom] at this
    exact this

private lemma eq_of_weierstrass_power_series_lem {A : Type} [CommRing A] (W : WeierstrassCurve A)
    {w₀ t : A⟦X⟧} (ht : constantCoeff t = 0) :
    weierstrassPowerSeriesDef_11 W (t, w₀.subst t) = (weierstrassPowerSeriesDef_11 W (X, w₀)).subst t := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  have hg : ∀ f : A⟦X⟧, f.subst t = substAlgHom (R := A) hs f := fun f => by
    rw [coe_substAlgHom]
  rw [hg, hg]
  simp only [weierstrassPowerSeriesDef_11, map_sub, map_mul, map_pow, map_one, map_ofNat, eq_of_power_series_alg_hom_lem, substAlgHom_X]

private lemma aux_lem_2670 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ (x / p).den)
    (hy : ¬ p ∣ (y / p).den) : ¬ p ∣ ((x + y) / p).den := by
  rw [add_div]
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with h | h
  exacts [hx h, hy h]

private lemma aux_lem_5339 {p : ℕ} (z : ℤ) {x : ℚ} (hx : ¬ p ∣ (x / p).den) :
    ¬ p ∣ ((z * x) / p).den := by
  rw [mul_div_assoc]
  intro h
  have := h.trans (Rat.mul_den_dvd _ _)
  simp only [Rat.den_intCast, one_mul] at this
  exact hx this

private lemma of_prime_lem_91 {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ¬ p ∣ (((p : ℚ) ^ d / d) / p).den := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hp.one_lt.ne']
  obtain ⟨v, m, hm, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have aux_sym_6589 : v < d := by
    calc v < p ^ v := Nat.lt_pow_self hp.one_lt
      _ ≤ d := by rw [hdm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  obtain ⟨e, he⟩ : ∃ e, d = e + v + 1 := ⟨d - 1 - v, by omega⟩
  have key : ((p : ℚ) ^ d / d) / p = (((p ^ e : ℕ) : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h_step_54061 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have h_step_49406 : (d : ℚ) = (p : ℚ) ^ v * m := by exact_mod_cast hdm
    rw [h_step_49406]
    conv_lhs => rw [he]
    push_cast
    field_simp
    ring
  rw [key, ← Rat.divInt_eq_div]
  intro h
  have := (Int.natCast_dvd_natCast.mpr h).trans (Rat.den_dvd _ _)
  exact hm (Int.natCast_dvd_natCast.mp this)

private noncomputable def powerSeriesCoeffDef_5 (β : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((coeff (n - 1) β : ℤ) : ℚ) / n

private lemma eq_of_power_series_lem_13 (β : ℤ⟦X⟧) :
    derivative (powerSeriesCoeffDef_5 β) = β.map (Int.castRingHom ℚ) := by
  ext n
  rw [coeff_derivative, coeff_map]
  simp only [powerSeriesCoeffDef_5, coeff_mk, Nat.add_sub_cancel, eq_intCast]
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma eq_zero_of_power_series_lem_2 (β : ℤ⟦X⟧) :
    constantCoeff (powerSeriesCoeffDef_5 β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [powerSeriesCoeffDef_5]

theorem aux_lem_13633 : auxDef_1726 := by
  intro hU W P φ p hp aux_sym_5417 hdvd
  obtain ⟨t, w⟩ := P
  obtain ⟨hP, h_step_1004, hφ⟩ := aux_sym_5417
  dsimp only at hφ hdvd
  obtain ⟨w₀, hw₀, -⟩ := hU ℤ W X (by simp)
  set f := Int.castRingHom ℚ with hf
  have ht : constantCoeff t = 0 := hP.1
  have aux_sym_8012 : constantCoeff (t.map f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ht,
      map_zero]
  have hs : HasSubst (t.map f) := HasSubst.of_constantCoeff_zero' aux_sym_8012
  have h_step_55377 : weierstrassPowerSeriesDef_6 (W.map f) (X, w₀.map f) := by
    simpa using of_weierstrass_power_series_lem_7 f hw₀
  have hw : w.map f = (w₀.map f).subst (t.map f) :=
    (hU ℚ (W.map f) (t.map f) aux_sym_8012).unique (of_weierstrass_power_series_lem_7 f hP) (of_weierstrass_power_series_lem_13 h_step_55377 aux_sym_8012)
  set u₀ := weierstrassPowerSeriesDef_11 W (X, w₀)
  have h_step_22970 : constantCoeff u₀ = ((1 : ℤˣ) : ℤ) := by
    simp [u₀, weierstrassPowerSeriesDef_11, hw₀.2.1]
  set β := invOfUnit u₀ 1
  have h_step_51711 : u₀ * β = 1 := mul_invOfUnit u₀ 1 h_step_22970
  have hunit : weierstrassPowerSeriesDef_11 (W.map f) (t.map f, w.map f) = (u₀.map f).subst (t.map f) := by
    rw [hw, eq_of_weierstrass_power_series_lem _ aux_sym_8012]
    congr 1
    simpa using eq_of_weierstrass_power_series_lem_7 f W (X, w₀)
  have h_step_6070 : (u₀.map f).subst (t.map f) * (β.map f).subst (t.map f) = 1 := by
    rw [← subst_mul hs, ← map_mul, h_step_51711, map_one]
    have := map_one (substAlgHom (R := ℚ) hs)
    rwa [coe_substAlgHom] at this
  have h_step_18507 : φ = (powerSeriesCoeffDef_5 β).subst (t.map f) := by
    apply derivative.ext
    · rw [derivative_subst hs, eq_of_power_series_lem_13, ← hf]
      rw [hunit] at hφ
      linear_combination (-derivative φ) * h_step_6070 + (β.map f).subst (t.map f) * hφ
    · rw [h_step_1004]
      exact (constantCoeff_subst_eq_zero aux_sym_8012 _ (eq_zero_of_power_series_lem_2 β)).symm
  obtain ⟨s, aux_sym_1270⟩ : ∃ s : ℤ⟦X⟧, t = C (p : ℤ) * s :=
    ⟨PowerSeries.mk fun n => coeff n t / p, by
      ext n
      rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hdvd n)]⟩
  intro n
  rw [h_step_18507, coeff_subst' hs]
  apply finsum_induction (fun q : ℚ => ¬ p ∣ (q / p).den)
  · simp [hp.one_lt.ne']
  · intro x y hx hy
    exact aux_lem_2670 hp hx hy
  · intro d
    have key : coeff d (powerSeriesCoeffDef_5 β) • coeff n (t.map f ^ d) =
        ((coeff (d - 1) β * coeff n (s ^ d) : ℤ) : ℚ) * ((p : ℚ) ^ d / d) := by
      rw [← map_pow, coeff_map, aux_sym_1270, mul_pow, ← map_pow, coeff_C_mul]
      simp only [powerSeriesCoeffDef_5, coeff_mk, smul_eq_mul, hf, map_mul, map_pow, eq_intCast]
      push_cast
      ring
    rw [key]
    exact aux_lem_5339 _ (of_prime_lem_91 hp d)

end AuxNs3019
