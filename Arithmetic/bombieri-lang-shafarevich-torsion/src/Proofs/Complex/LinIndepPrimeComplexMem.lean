import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField4
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.AuxNs2443

noncomputable section

open aux_sym_8266.aux_sym_6392.U in
theorem complex_mem_lem_42 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem aux_lem_21477 (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem of_complex_lem_479 (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := aux_lem_21477 L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem of_prime_complex_lem_7 (L M : PeriodPair) (v : ℂ) (hM : aux_sym_1422.G.complexDef_321 L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (of_complex_lem_479 L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with h_step_45057
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set aux_sym_3389 := b / g
  have hz := L.lattice.sub_mem (complex_mem_lem_42 L aux_sym_3389 ha) (complex_mem_lem_42 L a0 hb)
  have hz' : ((aux_sym_3389 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (aux_sym_3389 : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((aux_sym_3389 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := of_complex_lem_479 L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem complex_lem_17 (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (aux_sym_8266.aux_sym_7379 m).toAffine.Point) h) (aux_sym_1422.G.complexDef_307 L m z) =
      aux_sym_1422.G.complexDef_307 L l z := by
  subst h; rfl

theorem complex_eq_lem_12 (l : ℂ) (L : PeriodPair) (h_step_6521 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) (k : ℤ)
    (z : ℂ) : aux_sym_1422.G.complexDef_307 L l ((k : ℂ) * z) = k • aux_sym_1422.G.complexDef_307 L l z := by
  obtain ⟨aux_sym_1264, -, -⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L h_step_6521
  have := map_zsmul (aux_sym_8266.aux_sym_6392.AuxNs5462.auxDef_6574 l L aux_sym_1264) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem eq_of_complex_lem_719 (L M : PeriodPair) (v : ℂ) (hM : aux_sym_1422.G.complexDef_321 L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra aux_sym_8036
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime aux_sym_8036
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine of_prime_complex_lem_7 L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have aux_sym_6142 : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact complex_mem_lem_42 M _ (hsub z hz)

theorem aux_lem_26195 (h_step_1478 : aux_sym_1422.G.auxDef_12234) : aux_sym_1422.G.intermediateFieldRingHomComplexDef_2 := by
  intro F l hl L h_step_6521 h_step_25835 w N hN h_step_12667 L' hL' h_step_6866 σ hF
  have hs : σ l = l := hF l hl
  have h_step_52058 : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 (σ l)) = aux_sym_8266.f (σ l) := by rw [hs]; exact h_step_6521
  obtain ⟨-, aux_sym_5181, -⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L h_step_6521
  obtain ⟨-, h_step_28186, h_step_44416⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 (σ l) L h_step_52058
  set P := aux_sym_1422.G.complexDef_307 L l w with h_step_45036
  obtain ⟨w'', hw''⟩ : ∃ w'', aux_sym_1422.G.complexDef_307 L (σ l) w'' = aux_sym_1422.G.aux_decl_699 σ l P := h_step_44416 _
  have h_step_208 : (N : ℤ) • P = 0 := by
    rw [h_step_45036, ← complex_eq_lem_12 l L h_step_6521]
    exact (aux_sym_5181 _).2 (by exact_mod_cast h_step_12667)
  have h_step_25270 : (N : ℂ) * w'' ∈ L.lattice := by
    have e := complex_eq_lem_12 (σ l) L h_step_52058 N w''
    rw [hw'', ← map_zsmul, h_step_208, map_zero] at e
    exact_mod_cast (h_step_28186 _).1 e
  obtain ⟨L'', h_step_21556⟩ := aux_sym_8266.aux_sym_6392.AuxNs4934.complex_iff_lem_79 L w'' N hN h_step_25270
  obtain ⟨hg2, hg3⟩ := h_step_1478 σ l L L h_step_6521 h_step_52058 w N hN h_step_12667 L' hL' w'' hw'' L'' h_step_21556
  have hj : aux_sym_1422.P.aux_sym_3518 L'' = aux_sym_1422.P.aux_sym_3518 L' := by
    have : aux_sym_1422.P.aux_sym_3518 L'' = σ (aux_sym_1422.P.aux_sym_3518 L') := by
      unfold aux_sym_1422.P.aux_sym_3518; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ h_step_6866]
  obtain ⟨s, hs0, hsL⟩ := aux_sym_1422.J.aux_lem_24236.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have h_step_41376 : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_step_30997 : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (h_step_21556 z).2 ⟨0, by simpa using hz⟩
  have h_step_24720 : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (h_step_21556 z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (complex_mem_lem_42 L _ hk) (complex_mem_lem_42 L _ h_step_25270)
  obtain ⟨n, hn⟩ := h_step_25835 ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact h_step_24720 _ ((hmem _).2 ⟨z, h_step_41376 z hz, rfl⟩))
  have aux_sym_6804 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left aux_sym_6804)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl aux_sym_1930)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have h_step_5611 : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast h_step_5611
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact aux_sym_1930 hga
  have aux_sym_989 : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have h_step_27332 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have h_step_1158 : (b : ℂ) ≠ 0 := by exact_mod_cast aux_sym_989
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have aux_sym_7858 := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff h_step_1158]
    linear_combination aux_sym_7858
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine eq_of_complex_lem_719 L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', h_step_45611⟩ := (hmem z).1 (h_step_30997 z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← h_step_45611, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (complex_mem_lem_42 L' u (h_step_41376 z hz)) (complex_mem_lem_42 L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine eq_of_complex_lem_719 L L'' w'' h_step_21556 b aux_sym_989 fun z hz => ?_
    have aux_sym_2965 : s * z ∈ L''.lattice := (hmem _).2 ⟨z, h_step_41376 z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (complex_mem_lem_42 L'' v (h_step_30997 z hz)) (complex_mem_lem_42 L'' u aux_sym_2965)
  have h_step_3217 : w'' ∈ L''.lattice := (h_step_21556 w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', h_step_45611⟩ := (hmem _).1 h_step_3217
  have h_step_40711 : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← h_step_45611, h, one_mul]; exact hz'
    · rw [← h_step_45611, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 h_step_40711
  have hfix : aux_sym_1422.G.ringHomComplexDef_13 σ l hs P = aux_sym_1422.G.complexDef_307 L l w'' := by
    show cast _ (aux_sym_1422.G.aux_decl_699 σ l P) = _
    rw [← hw'']
    exact complex_lem_17 L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨aux_sym_1264, -, -⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L h_step_6521
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L (aux_sym_8266.aux_decl_67 l) (aux_sym_8266.aux_sym_7379 l) ((k : ℂ) * w + (w'' - k * w))
  rw [aux_sym_1264, (aux_sym_5181 _).2 hk, add_zero]
  exact (complex_eq_lem_12 l L h_step_6521 k w).symm

end

end aux_sym_1422.G.AuxNs2443

namespace aux_sym_1422.G

theorem aux_lem_33033 (h : aux_sym_10825) : intermediateFieldRingHomComplexDef_2 := AuxNs2443.aux_lem_26195 h.1

end aux_sym_1422.G
