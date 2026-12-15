module

public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.CoreArithmetic.CorollariesDiscrCardLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

private theorem artin_galois_eq_of_norm_lem_10 {z : ℂ} {r s : ℚ} (hr : ‖z‖ = r) (hs : ‖z - 1‖ = s) :
    z.re = (((r ^ 2 - s ^ 2 + 1) / 2 : ℚ) : ℝ) := by
  have hn := Complex.sq_norm z
  have hn1 := Complex.sq_norm (z - 1)
  rw [Complex.normSq_apply] at hn hn1
  rw [hr] at hn
  rw [hs] at hn1
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hn1
  push_cast
  linear_combination (hn1 - hn) / 2

private theorem artin_galois_eq_lem_7024 {g b : ℕ} (hb : 2 ≤ b) (hg : g ≤ b) {z : ℂ}
    (h0 : AbelianHeightsFieldNs g z 0) (h1 : AbelianHeightsFieldNs g z 1) :
    ∃ a c : ℚ, AbelianHeightsFieldNs6 (b ^ 19) a ∧ AbelianHeightsFieldNs6 (b ^ 19) c ∧ (a : ℝ) = z.re ∧
      (c : ℝ) = z.im ^ 2 := by
  obtain ⟨r, hr, hr0⟩ := h0
  obtain ⟨s, hs, hs1⟩ := h1
  rw [dist_zero_right] at hr0
  rw [Complex.dist_eq] at hs1
  have core_arithmetic_eq_of_has_deriv_lem_2 := artin_galois_eq_of_norm_lem_10 hr0 hs1
  have matrix_linear_le_lem_796 : AbelianHeightsFieldNs6 b 1 := ⟨by simp; omega, by simp; omega⟩
  have htwo : AbelianHeightsFieldNs6 b 2 := ⟨by simpa using hb, by simp; omega⟩
  have ha := ((((hr.mono hg).pow 2).core_arithmetic_prop_lem_12 ((hs.mono hg).pow 2)).add matrix_linear_le_lem_796).core_arithmetic_eq_lem_300 htwo
  have hc := ((hr.mono hg).pow 2).core_arithmetic_prop_lem_12 (ha.pow 2)
  refine ⟨_, _, ha.mono ?_, hc.mono ?_, core_arithmetic_eq_of_has_deriv_lem_2.symm, ?_⟩
  · calc 2 * (2 * b ^ 2 * b ^ 2) * b * b = 2 ^ 2 * b ^ 6 := by ring
      _ ≤ b ^ 2 * b ^ 6 := by gcongr
      _ ≤ b ^ 19 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  · calc 2 * b ^ 2 * (2 * (2 * b ^ 2 * b ^ 2) * b * b) ^ 2 = 2 ^ 5 * b ^ 14 := by ring
      _ ≤ b ^ 5 * b ^ 14 := by gcongr
      _ = b ^ 19 := by ring
  · have hn := Complex.sq_norm z
    rw [Complex.normSq_apply, hr0] at hn
    push_cast at core_arithmetic_eq_of_has_deriv_lem_2 ⊢
    rw [← core_arithmetic_eq_of_has_deriv_lem_2]
    linear_combination hn

private theorem irred_deg_eq_zero_lem_2 {k : ℚ} (hk : 0 < k) :
    Irreducible (X ^ 2 + C k : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + k = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

private theorem polynomial_rings_eq_lem_2992 {k : ℚ} {f : ℚ[X]} (hf : f = X ^ 2 + C k)
    (x : AdjoinRoot f) :
    ∃ a b : ℚ, x = AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f := by
  subst hf
  have hm : (X ^ 2 + C k : ℚ[X]).Monic := monic_X_pow_add_C k two_ne_zero
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk _ p), AdjoinRoot.modByMonicHom_mk]
  have IsPolyCoeffNatDegLePred6 : (p %ₘ (X ^ 2 + C k)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm (by
      intro h; simpa using congrArg natDegree h)
    rw [natDegree_X_pow_add_C] at this
    omega
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one IsPolyCoeffNatDegLePred6
  refine ⟨a, b, ?_⟩
  rw [h, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
  exact add_comm _ _

private theorem artin_galois_mem_of_discr_finrank_lem {m : ℕ} (hm : 0 < m) {v : ℂ} (core_arithmetic_eq_lem_15176 : v ^ 2 = -m)
    (hvc : starRingEnd ℂ v = -v) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
      finrank ℚ F = 2 ∧ (discr F).natAbs ≤ 4 * m ^ 2 ∧
        (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ ∀ a c : ℚ, (a : ℂ) + c * v ∈ Set.range φ := by
  obtain ⟨f, hf⟩ : ∃ f : ℚ[X], f = X ^ 2 + C (m : ℚ) := ⟨_, rfl⟩
  have hirr := hf ▸ irred_deg_eq_zero_lem_2 (k := m) (by exact_mod_cast hm)
  have : Fact (Irreducible f) := ⟨hirr⟩
  have : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  set θ := AdjoinRoot.root f with hθ
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : θ ^ 2 = -(m : AdjoinRoot f) := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, eval₂_add, eval₂_X_pow, eval₂_C] at this
    rw [eq_neg_of_add_eq_zero_left this, map_natCast]
  have hdim : finrank ℚ (AdjoinRoot f) = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf,
      natDegree_X_pow_add_C]
  have hint : IsIntegral ℤ θ := ⟨X ^ 2 + C (m : ℤ), monic_X_pow_add_C _ two_ne_zero, by
    simp [witt_subspace_prop_of_mvpoly_poly_lem_138]⟩
  have htop : IntermediateField.adjoin ℚ ({θ} : Set (AdjoinRoot f)) = ⊤ :=
    eq_top_iff.2 fun x _ => IntermediateField.algebra_adjoin_le_adjoin ℚ _
      (AdjoinRoot.adjoinRoot_eq_top (f := f) ▸ Algebra.mem_top)
  have hnorm (ψ : AdjoinRoot f →+* ℂ) : ‖ψ θ‖ ≤ m := by
    have h2 : ‖ψ θ‖ ^ 2 = m := by
      rw [← norm_pow, ← map_pow, witt_subspace_prop_of_mvpoly_poly_lem_138, map_neg, map_natCast, norm_neg, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [norm_nonneg (ψ θ)]
  have hdisc := core_arithmetic_eq_lem_13104 _ θ m (by exact_mod_cast hm) hint htop hnorm
  have hD : (discr (AdjoinRoot f)).natAbs ≤ 4 * m ^ 2 := by
    have hpos : (0 : ℝ) < |(discr (AdjoinRoot f) : ℝ)| := by
      exact_mod_cast abs_pos.2 (discr_ne_zero (AdjoinRoot f))
    rw [hdim, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) * Real.log (2 * m) = Real.log ((2 * m) ^ 2) by
      rw [Real.log_pow]; push_cast; ring] at hdisc
    have := (Real.log_le_log_iff hpos (by positivity)).1 hdisc
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
    exact_mod_cast this.trans_eq (by ring : ((2 : ℝ) * m) ^ 2 = 4 * m ^ 2)
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-θ) (by simp [hf, θ, witt_subspace_prop_of_mvpoly_poly_lem_138])
  have hσ : σ θ = -θ := AdjoinRoot.lift_root _
  let φ : AdjoinRoot f →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) v (by simp [hf, core_arithmetic_eq_lem_15176])
  have hφ : φ θ = v := AdjoinRoot.lift_root _
  have h_step_hyp_29738 : σ.comp σ = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    obtain ⟨a, b, rfl⟩ := polynomial_rings_eq_lem_2992 hf x
    rw [← hθ]
    simp [hσ]
  let τ : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f := (RingEquiv.ofRingHom σ σ h_step_hyp_29738 h_step_hyp_29738).toRatAlgEquiv
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, τ, φ, hdim, hD, fun x => ?_,
    fun a c => ⟨AdjoinRoot.of f a + AdjoinRoot.of f c * θ, by simp [φ, hφ]⟩⟩
  have h_step_hyp_54162 (y : AdjoinRoot f) : τ y = σ y := rfl
  obtain ⟨a, b, rfl⟩ := polynomial_rings_eq_lem_2992 hf x
  rw [← hθ, h_step_hyp_54162]
  simp [hσ, hφ, hvc]

theorem artin_galois_eq_lem_2684 : IsAbelianHeightsEqPred110 := by
  intro G G' hG h_step_hyp_3308 g S w hS h0 h1 hw h_ne_zero_hyp_1316 hw0 hw1
  set b := G g with h_step_hyp_54758
  have hb : 2 ≤ b := (Nat.le_add_left 2 g).trans (hG.1.witt_subspace_le_lem_236 g)
  have hgb : g ≤ b := (Nat.le_add_right g 2).trans (hG.1.witt_subspace_le_lem_236 g)
  have hN : b ^ 78 ≤ G' g :=
    hG.le (hG.1.artin_galois_le_of_nat_deg_lem (hG.1.up (i := 1) le_rfl (by norm_num))
      ((by norm_num : 78 ≤ 1000).trans (hG.1.core_arithmetic_le_lem_2840 g))) (by norm_num)
  obtain ⟨a, k, -, hk, hka, h_le_hyp_5788⟩ := artin_galois_eq_lem_7024 hb hgb hw0 hw1
  have core_arithmetic_exists_lem_758 : 0 < k := by
    have : (0 : ℝ) < k := h_le_hyp_5788 ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h_ne_zero_hyp_1316).symm
    exact_mod_cast this
  have hnum : 0 < k.num := Rat.num_pos.2 core_arithmetic_exists_lem_758
  set m : ℕ := k.num.natAbs * k.den with h_step_hyp_22828
  have hm0 : 0 < m := Nat.mul_pos (Int.natAbs_pos.2 hnum.ne') k.den_pos
  have matrix_linear_iff_lem_194 : (m : ℚ) = k * k.den ^ 2 := by
    have hn : ((k.num.natAbs : ℤ) : ℚ) = k.num := by exact_mod_cast Int.natAbs_of_nonneg hnum.le
    rw [h_step_hyp_22828, Nat.cast_mul, ← Int.cast_natCast (R := ℚ) k.num.natAbs, hn, sq, ← mul_assoc,
      Rat.mul_den_eq_num]
  have h_abs_hyp_162 : (m : ℝ) = (k.den * w.im) ^ 2 := by
    have : ((m : ℚ) : ℝ) = ((k * k.den ^ 2 : ℚ) : ℝ) := by rw [matrix_linear_iff_lem_194]
    push_cast at this
    rw [this, h_le_hyp_5788]
    ring
  set v : ℂ := ((k.den * w.im : ℝ) : ℂ) * Complex.I with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : v ^ 2 = -m := by
    rw [h_step_hyp_52626, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ← h_abs_hyp_162]
    push_cast
    ring
  have hvc : starRingEnd ℂ v = -v := by simp [h_step_hyp_52626]
  obtain ⟨F, _, _, τ, φ, hdim, hD, hτ, hrange⟩ := artin_galois_mem_of_discr_finrank_lem hm0 core_arithmetic_eq_lem_15176 hvc
  refine ⟨F, inferInstance, inferInstance, τ, φ, ⟨?_, ?_⟩, hτ, fun z hz => ?_, fun x hx0 hx1 => ?_⟩
  · rw [hdim]
    exact (hb.trans (Nat.le_self_pow (by norm_num) _)).trans hN
  · refine hD.trans (le_trans ?_ hN)
    calc 4 * m ^ 2 ≤ b ^ 2 * (b ^ 19 * b ^ 19) ^ 2 := by
          gcongr
          · exact (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_left hb 2
          · exact Nat.mul_le_mul hk.1 hk.2
      _ = b ^ 78 := by ring
  · obtain ⟨abelianHeightsDef_526, hr0⟩ := hS z hz 0 h0
    obtain ⟨r1, hr1⟩ := hS z hz 1 h1
    obtain ⟨r2, norm_le_lem_480⟩ := hS z hz w hw
    rw [sub_zero] at hr0
    have core_arithmetic_eq_of_has_deriv_lem_2 := artin_galois_eq_of_norm_lem_10 hr0 hr1
    set A : ℚ := (abelianHeightsDef_526 ^ 2 - r1 ^ 2 + 1) / 2
    set P : ℚ := (abelianHeightsDef_526 ^ 2 + (a ^ 2 + k) - r2 ^ 2) / 2 - A * a with h_step_hyp_50862
    have hP : (P : ℝ) = z.im * w.im := by
      have hn := Complex.sq_norm z
      have hzw := Complex.sq_norm (z - w)
      rw [Complex.normSq_apply, hr0] at hn
      rw [Complex.normSq_apply, norm_le_lem_480] at hzw
      simp only [Complex.sub_re, Complex.sub_im] at hzw
      rw [h_step_hyp_50862]
      push_cast
      linear_combination (1 / 2 : ℝ) * hn - (1 / 2 : ℝ) * hzw + (1 / 2 : ℝ) * h_le_hyp_5788 +
        (((a : ℝ) + w.re) / 2 - z.re) * hka + (a : ℝ) * core_arithmetic_eq_of_has_deriv_lem_2
    obtain ⟨x, hx⟩ := hrange A (P / (k.den * k))
    refine ⟨x, hx.trans (Complex.ext ?_ ?_)⟩
    · simp [h_step_hyp_52626, core_arithmetic_eq_of_has_deriv_lem_2]
    · have hden : (k.den : ℝ) ≠ 0 := by exact_mod_cast k.den_pos.ne'
      simp only [h_step_hyp_52626, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast
      rw [hP, h_le_hyp_5788]
      field_simp
      ring
  · obtain ⟨a', c, ha', hc, h_step_hyp_42930, h_step_hyp_14640⟩ := artin_galois_eq_lem_7024 hb hgb hx0 hx1
    have hsq : (x - a') ^ 2 = -(c : F) := by
      apply φ.injective
      rw [map_pow, map_sub, map_neg, map_ratCast, map_ratCast]
      apply Complex.ext
      · simp [sq, ← h_step_hyp_42930, h_step_hyp_14640]
      · simp [sq, ← h_step_hyp_42930]
    have h1 : ht x ≤ ht (x - a') + ht (a' : F) + Real.log 2 := by
      simpa using log_le_lem_156 (x - a') (a' : F)
    have h2 : 2 * ht (x - a') = ht (c : F) := by
      rw [← log_height_le_lem_20 (c : F), ← hsq, finrank_ne_zero_lem_20]
      norm_num
    have h3 := (h_step_hyp_3308 F c _).1 hc
    have h4 := (h_step_hyp_3308 F a' _).1 ha'
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ ((b ^ 19 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have h7 : ((3 * b ^ 19 : ℕ) : ℝ) ≤ G' g := by
      refine Nat.cast_le.2 (le_trans ?_ hN)
      calc 3 * b ^ 19 ≤ b ^ 2 * b ^ 19 := by gcongr; nlinarith
        _ ≤ b ^ 78 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    push_cast at h3 h4 core_arithmetic_eq_lem_23628 h7
    linarith [Real.log_two_lt_d9]

end Corollaries.AbelianHeightsNs156
