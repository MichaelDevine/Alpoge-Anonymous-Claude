import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs202

noncomputable section

open AbelianHeightsNs446.MatrixLinearNs1640.U in
theorem matrix_linear_mem_lem_1434 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem matrix_linear_eq_zero_lem_1102 (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem matrix_linear_dvd_lem_52 (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := matrix_linear_eq_zero_lem_1102 L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem matrix_linear_not_of_prime_lem (L M : PeriodPair) (v : ℂ) (hM : PolynomialRingsNs360.G.IsArtinGaloisIffPred74 L M v) (p : ℕ) (hp : p.Prime)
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
    exact hp1 (matrix_linear_dvd_lem_52 L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with h_step_hyp_50890
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set matrix_linear_eq_lem_4104 := b / g
  have hz := L.lattice.sub_mem (matrix_linear_mem_lem_1434 L matrix_linear_eq_lem_4104 ha) (matrix_linear_mem_lem_1434 L a0 hb)
  have hz' : ((matrix_linear_eq_lem_4104 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (matrix_linear_eq_lem_4104 : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((matrix_linear_eq_lem_4104 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := matrix_linear_dvd_lem_52 L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem matrix_linear_eq_lem_628 (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) h) (PolynomialRingsNs360.G.artinGaloisDef_824 L m z) =
      PolynomialRingsNs360.G.artinGaloisDef_824 L l z := by
  subst h; rfl

theorem matrix_linear_eq_lem_304 (l : ℂ) (L : PeriodPair) (h_step_hyp_7434 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (k : ℤ)
    (z : ℂ) : PolynomialRingsNs360.G.artinGaloisDef_824 L l ((k : ℂ) * z) = k • PolynomialRingsNs360.G.artinGaloisDef_824 L l z := by
  obtain ⟨matrix_linear_le_lem_250, -, -⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L h_step_hyp_7434
  have := map_zsmul (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelianHeightsDef_426 l L matrix_linear_le_lem_250) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem matrix_linear_eq_lem_9228 (L M : PeriodPair) (v : ℂ) (hM : PolynomialRingsNs360.G.IsArtinGaloisIffPred74 L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime coeff_ne_zero_of_val_lem
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine matrix_linear_not_of_prime_lem L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have core_arithmetic_exists_lem_758 : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact matrix_linear_mem_lem_1434 M _ (hsub z hz)

theorem matrix_linear_eq_lem_11074 (h_step_hyp_1704 : PolynomialRingsNs360.G.IsArtinGaloisLtPred92) : PolynomialRingsNs360.G.IsArtinGaloisExistsPred294 := by
  intro F l hl L h_step_hyp_7434 h_step_hyp_29246 w N hN h_deg_tot_deg_le_hyp L' hL' h_step_hyp_7800 σ hF
  have hs : σ l = l := hF l hl
  have h_step_hyp_58816 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 (σ l)) = AbelianHeightsNs446.f (σ l) := by rw [hs]; exact h_step_hyp_7434
  obtain ⟨-, det_exists_lem_30, -⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L h_step_hyp_7434
  obtain ⟨-, h_step_hyp_31964, h_step_hyp_50182⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 (σ l) L h_step_hyp_58816
  set P := PolynomialRingsNs360.G.artinGaloisDef_824 L l w with h_step_hyp_50862
  obtain ⟨w'', hw''⟩ : ∃ w'', PolynomialRingsNs360.G.artinGaloisDef_824 L (σ l) w'' = PolynomialRingsNs360.G.artinGaloisDef_778 σ l P := h_step_hyp_50182 _
  have h_eq_zero_hyp_4 : (N : ℤ) • P = 0 := by
    rw [h_step_hyp_50862, ← matrix_linear_eq_lem_304 l L h_step_hyp_7434]
    exact (det_exists_lem_30 _).2 (by exact_mod_cast h_deg_tot_deg_le_hyp)
  have h_mem_hyp_1974 : (N : ℂ) * w'' ∈ L.lattice := by
    have e := matrix_linear_eq_lem_304 (σ l) L h_step_hyp_58816 N w''
    rw [hw'', ← map_zsmul, h_eq_zero_hyp_4, map_zero] at e
    exact_mod_cast (h_step_hyp_31964 _).1 e
  obtain ⟨L'', h_step_hyp_24320⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L w'' N hN h_mem_hyp_1974
  obtain ⟨hg2, hg3⟩ := h_step_hyp_1704 σ l L L h_step_hyp_7434 h_step_hyp_58816 w N hN h_deg_tot_deg_le_hyp L' hL' w'' hw'' L'' h_step_hyp_24320
  have hj : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L'' = PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' := by
    have : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L'' = σ (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L') := by
      unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ h_step_hyp_7800]
  obtain ⟨s, hs0, hsL⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have h_mem_hyp_3192 : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_mem_hyp_2398 : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (h_step_hyp_24320 z).2 ⟨0, by simpa using hz⟩
  have h_mem_hyp_1938 : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (h_step_hyp_24320 z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (matrix_linear_mem_lem_1434 L _ hk) (matrix_linear_mem_lem_1434 L _ h_mem_hyp_1974)
  obtain ⟨n, hn⟩ := h_step_hyp_29246 ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact h_mem_hyp_1938 _ ((hmem _).2 ⟨z, h_mem_hyp_3192 z hz, rfl⟩))
  have val_fld_4070 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left val_fld_4070)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl core_arithmetic_le_lem_1142)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have h_ne_zero_hyp_186 : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_186
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact core_arithmetic_le_lem_1142 hga
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have h_ne_zero_hyp_982 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have h_ne_zero_hyp_44 : (b : ℂ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_496
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have matrix_linear_eq_lem_9940 := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff h_ne_zero_hyp_44]
    linear_combination matrix_linear_eq_lem_9940
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine matrix_linear_eq_lem_9228 L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', h_eq_hyp_7932⟩ := (hmem z).1 (h_mem_hyp_2398 z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← h_eq_hyp_7932, hsab]; ring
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
    exact L'.lattice.add_mem (matrix_linear_mem_lem_1434 L' u (h_mem_hyp_3192 z hz)) (matrix_linear_mem_lem_1434 L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine matrix_linear_eq_lem_9228 L L'' w'' h_step_hyp_24320 b polynomial_rings_eq_lem_496 fun z hz => ?_
    have log_height_finrank_log_le_lem_8 : s * z ∈ L''.lattice := (hmem _).2 ⟨z, h_mem_hyp_3192 z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (matrix_linear_mem_lem_1434 L'' v (h_mem_hyp_2398 z hz)) (matrix_linear_mem_lem_1434 L'' u log_height_finrank_log_le_lem_8)
  have h_mem_hyp_286 : w'' ∈ L''.lattice := (h_step_hyp_24320 w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := (hmem _).1 h_mem_hyp_286
  have h_mem_hyp_3144 : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← h_eq_hyp_7932, h, one_mul]; exact hz'
    · rw [← h_eq_hyp_7932, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 h_mem_hyp_3144
  have hfix : PolynomialRingsNs360.G.artinGaloisDef_396 σ l hs P = PolynomialRingsNs360.G.artinGaloisDef_824 L l w'' := by
    show cast _ (PolynomialRingsNs360.G.artinGaloisDef_778 σ l P) = _
    rw [← hw'']
    exact matrix_linear_eq_lem_628 L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨matrix_linear_le_lem_250, -, -⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L h_step_hyp_7434
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) ((k : ℂ) * w + (w'' - k * w))
  rw [matrix_linear_le_lem_250, (det_exists_lem_30 _).2 hk, add_zero]
  exact (matrix_linear_eq_lem_304 l L h_step_hyp_7434 k w).symm

end

end PolynomialRingsNs360.G.AbelianHeightsNs202

namespace PolynomialRingsNs360.G

theorem matrix_linear_eq_lem_13940 (h : CoreArithmeticNs3954) : IsArtinGaloisExistsPred294 := AbelianHeightsNs202.matrix_linear_eq_lem_11074 h.1

end PolynomialRingsNs360.G
