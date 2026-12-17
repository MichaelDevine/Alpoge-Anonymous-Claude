module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2
public import Proofs.PowerSeries.PowerSeriesMatrixComplexEq
public import Proofs.Weierstrass.WeierstrassPowerSeriesLinIndep
public import Proofs.Weierstrass.WeierstrassLinIndepZmodIff
public import Proofs.Weierstrass.WeierstrassLinIndepZmodEq

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve Filter Topology Complex

private lemma weierstrass_zmod_ne_zero_of_prime_lem (hA : weierstrassComplexDef_6) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : weierstrassComplexDef_10 W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (aux_sym_8280 L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, aux_sym_5181, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (aux_sym_5181 _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with h_step_6211
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - aux_sym_8280 L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [h_step_6211, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [h_step_6211, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have h_step_51736 : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have h_step_48525 : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have h_step_13168 : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have h_step_44587 : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [aux_sym_8280, h_step_51736, h_step_48525, h_step_13168, h_step_44587, hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [h_step_6211] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [h_step_6211] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have h_step_45742 : z ∈ L.lattice := by
      rw [hz]; exact (complex_iff_lem_14 L hp.pos m n).2 ⟨hm, hn⟩
    have h_step_51736 : φ z = 0 := (aux_sym_5181 z).2 h_step_45742
    rw [h_step_51736, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := aux_sym_8157 L hka
  have h_step_49685 : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ h_step_49685]
  congr 1
  have hper := L.weierstrassP_add_coe (aux_sym_8280 L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma eq_of_zmod_prime_lem_9 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    zmodPrimeDef_11 (-a) = zmodPrimeDef_11 a := by
  unfold zmodPrimeDef_11
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma ne_zero_of_complex_lem_15 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma eq_of_weierstrass_complex_lem_8 {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : auxDef_8123 W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : aux_sym_7319 τ = aux_sym_4971 W := by
  obtain ⟨hμ, h4, aux_sym_10106⟩ := h
  have hD := ne_zero_of_complex_lem_15 τ
  have hc := W.c_relation
  rw [h4, aux_sym_10106] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold aux_sym_7319 aux_sym_4971
  rw [hΔ, h4]
  field_simp

private lemma aux_eq_lem_9156 (p i : ℕ) : auxDef_5563 p i * auxDef_3985 p i = p := by
  unfold auxDef_5563 auxDef_3985
  split_ifs <;> ring

private lemma lt_of_prime_lem_13 {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < auxDef_5563 p i ∧ 0 < auxDef_3985 p i := by
  have := hp.pos
  unfold auxDef_5563 auxDef_3985
  split_ifs <;> constructor <;> omega

private lemma lt_of_prime_complex_lem_2 {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (aux_sym_3585 (auxDef_5563 p i) (auxDef_7194 p i) 0 (auxDef_3985 p i) z).im := by
  obtain ⟨hA, hD⟩ := lt_of_prime_lem_13 hp i
  have hA' : (0 : ℝ) < auxDef_5563 p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < auxDef_3985 p i := by exact_mod_cast hD
  have e : aux_sym_3585 (auxDef_5563 p i) (auxDef_7194 p i) 0 (auxDef_3985 p i) z =
      ((auxDef_5563 p i : ℝ) / auxDef_3985 p i : ℝ) * z +
        ((auxDef_7194 p i : ℝ) / auxDef_3985 p i : ℝ) := by
    unfold aux_sym_3585
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma complex_ne_zero_lem_60 {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have aux_sym_6739 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at aux_sym_6739
  rcases mul_eq_zero.1 aux_sym_6739 with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma of_complex_lem_848 (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    aux_sym_3585 a b c d (aux_sym_3585 a' b' 0 d' z) =
      aux_sym_3585 (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold aux_sym_3585
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma aux_eq_lem_15672 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    aux_sym_4971 (aux_sym_4300 j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [aux_sym_4971, aux_sym_4300, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma aux_sym_9540 (j₀ : ℤ) (t : ℂ) : (aux_sym_4300 j₀ t).b₂ = 0 := by
  unfold aux_sym_4300; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma aux_ne_zero_lem_727 {p k : ℕ} (aux_sym_6142 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd aux_sym_6142 h) (by omega)

private lemma zmod_ne_zero_of_prime_complex_lem {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : auxDef_806 p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have aux_sym_7039 : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow aux_sym_7039 two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow aux_sym_7039 two_ne_zero) aux_sym_7039)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem aux_lem_21372 : auxDef_11582 := by
  intro hA hML h_step_36402 h_step_8360 j₀ p S f a b l θ hj hp h5 hab hf hS h_step_1233
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, h_step_1968, h_step_21050, h_step_31128, aux_sym_3024⟩ := complex_analytic_lt_lem j₀ hj
  have h_step_31233 : 0 < (τ 0).im := aux_sym_3024.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := aux_sym_3024.self_of_nhds.2.1
  have h_step_5337 : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := eq_of_complex_lem_707 h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := eq_of_complex_lem_707 (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose aux_sym_10258 h_step_34942 using h_step_5337
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (aux_sym_10258 t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (aux_sym_10258 t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [aux_sym_3024] with t ht using h_step_34942 t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), weierstrassComplexDef_10 (aux_sym_4300 j₀ t) (aux_sym_10258 t) := by
    filter_upwards [aux_sym_3024, hL] with t ht hl
    obtain ⟨hμt, h4, aux_sym_10106⟩ := ht.2
    have h_step_54331 : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (aux_sym_10258 t) hμt (by rw [hl.1, h_step_54331]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, aux_sym_10106]⟩
  have aux_sym_2075 : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (aux_sym_10258 t).weierstrassP (aux_sym_8280 (aux_sym_10258 t) p (k • a)) := by
    filter_upwards [hPL, hS] with t aux_sym_7039 hs
    obtain ⟨a, ha, hx⟩ := weierstrass_zmod_ne_zero_of_prime_lem hA _ _ aux_sym_7039 p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, aux_sym_9540]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := aux_sym_2075.self_of_nhds
  have h_step_46913 : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos h_step_46913).continuousAt
  have hg0 : f 1 0 = (aux_sym_10258 0).weierstrassP (aux_sym_8280 (aux_sym_10258 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos h_step_46913]
    simpa using hx₀ 1 (by simp)
  have hconst := weierstrass_zmod_ne_zero_of_prime_lem_2 h_step_8360 aux_sym_10258 h_step_1968.continuousAt h_step_21050.continuousAt h_step_31233 hμ0 hL hf1
    ha₀ hg0
  have h_step_8882 : (aux_sym_10258 0).weierstrassP (aux_sym_8280 (aux_sym_10258 0) p (l • a₀)) =
      aux_sym_6330 j₀ θ ((aux_sym_10258 0).weierstrassP (aux_sym_8280 (aux_sym_10258 0) p a₀)) := by
    have e1 := hx₀ l (zmod_ne_zero_of_prime_complex_lem hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, h_step_1233]
  obtain ⟨a', b', c', d', aux_sym_6395, hfix⟩ := eq_of_weierstrass_zmod_lem_10 j₀ hj p a b l θ hab (aux_sym_10258 0)
    (by rw [hL.self_of_nhds.1, h_step_31128]) hL.self_of_nhds.2 ha₀ h_step_8882
  set i := zmodPrimeDef_11 a₀ with hi
  set A := auxDef_5563 p i
  set B := auxDef_7194 p i
  set D := auxDef_3985 p i
  have h_step_31870 : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (lt_of_prime_lem_13 hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at aux_sym_6395
    simp at aux_sym_6395
  have hden : ∀ z : ℂ, 0 < (aux_sym_3585 A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := complex_ne_zero_lem_60 hcd hz
    simpa [aux_sym_3585] using this
  have hAD := aux_eq_lem_9156 p i
  have h_step_17434 : 0 < (aux_sym_3585 A B 0 D (τ 0)).im := lt_of_prime_complex_lem_2 hp i h_step_31233
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, h_step_31233, ?_,
    h_step_1968.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [h_step_31128, complexExpDef_10]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * aux_sym_6395 + hAD
  · rw [eq_of_weierstrass_complex_lem_8 aux_sym_3024.self_of_nhds.2, aux_eq_lem_15672 j₀ hj]
  · rw [← of_complex_lem_848 _ _ _ _ _ _ _ h_step_31870 (hden _ h_step_17434), h_step_31128, hfix]
  · filter_upwards [aux_sym_3024, hL, aux_sym_2075, hS, hconst] with t hm hl hd hs hc
    obtain ⟨aux_sym_6784, hat, hxt⟩ := hd
    have hg : f 1 t = (aux_sym_10258 t).weierstrassP (aux_sym_8280 (aux_sym_10258 t) p aux_sym_6784) := by
      rw [← hs.2 1 one_pos h_step_46913]
      simpa using hxt 1 (by simp)
    have h_step_39849 : zmodPrimeDef_11 aux_sym_6784 = i := by
      rcases hc aux_sym_6784 hat hg with h | h
      · rw [h]
      · rw [h, eq_of_zmod_prime_lem_9]
    have hq := eq_of_weierstrass_zmod_lem_4 hML h_step_36402 (aux_sym_4300 j₀ t) p h5 (aux_sym_9540 j₀ t) hm.1 hm.2
      (aux_sym_10258 t) hl.1 hl.2 aux_sym_6784 hat (S t) fun k hk ↦ by
        rw [hxt k (aux_ne_zero_lem_727 (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), aux_sym_9540]
        ring
    rw [h_step_39849] at hq
    refine ⟨eq_of_weierstrass_complex_lem_8 hm.2, ?_⟩
    have h_step_54142 := lt_of_prime_complex_lem_2 hp i hm.1
    rw [← of_complex_lem_848 _ _ _ _ _ _ _ h_step_31870 (hden _ h_step_54142), eq_of_complex_lem_311 aux_sym_6395 h_step_54142,
      hq]

end AuxNs3019
