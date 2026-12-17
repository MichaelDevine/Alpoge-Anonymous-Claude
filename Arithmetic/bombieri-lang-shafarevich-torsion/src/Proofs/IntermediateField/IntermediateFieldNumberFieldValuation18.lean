module
public import Proofs.Valuation.ValuationLinIndepAlgHom
public import Proofs.NumberField.NumberFieldValuationMvpoly6
public import Proofs.Valuation.ValuationPolyLocalRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
open NumberField IsDedekindDomain Module Polynomial
open scoped Nat


theorem aux_lem_1457 (hI : auxDef_855) (h_step_8321 : numberFieldMvpolyAlgHomDef_6) (hU : AuxNs3424) :
    intermediateFieldNumberFieldFinrankDef_33 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ g δ l w w' u π t O hl h_step_45958 h_step_55247 hfin aux_sym_8921 hcomp h_step_25307 aux_sym_5293 h_step_13317 h_step_22368
    ht hgen h_step_11989 hres hrank
  classical
  have hsq : ∀ c : L, algebraMap K K' (algebraMap L K c) = algebraMap L' K' (algebraMap L L' c) :=
    fun c => by simpa using RingHom.congr_fun hcomp.1 c
  have hpos : ∀ x : K', x ≠ 0 → 0 < O.valuation x := fun x hx => (Valuation.pos_iff _).2 hx
  have hunit : ∀ c : L', w'.valuation L' c = 1 → O.valuation (algebraMap L' K' c) = 1 := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : algebraMap L' K' c ∈ O := (hres c).2 hc.le
    have h2 : (algebraMap L' K' c)⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hres _).2 (by rw [map_inv₀, hc, inv_one])
    have h3 := (O.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at h3
    exact le_antisymm ((O.valuation_le_one_iff _).2 h1)
      ((inv_le_one₀ (hpos _ ((_root_.map_ne_zero _).2 hc0))).1 h3)
  have hw1 : ∀ z : L, w.valuation L z = 1 → w'.valuation L' (algebraMap L L' z) = 1 := by
    intro z hz
    have hlt : ¬ w'.valuation L' (algebraMap L L' z) < 1 := fun h => by
      have := (h_step_25307 z).1 h
      rw [hz] at this
      exact lt_irrefl _ this
    have hlt' : ¬ w'.valuation L' (algebraMap L L' z⁻¹) < 1 := fun h => by
      have := (h_step_25307 z⁻¹).1 h
      rw [map_inv₀, hz, inv_one] at this
      exact lt_irrefl _ this
    rw [map_inv₀, map_inv₀] at hlt'
    push_neg at hlt hlt'
    have hp : 0 < w'.valuation L' (algebraMap L L' z) := lt_of_lt_of_le zero_lt_one hlt
    exact le_antisymm ((one_le_inv₀ hp).1 hlt') hlt
  set P := algebraMap K K' (algebraMap L K π) with hP
  have hL : ∀ c : L, c ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' (algebraMap L K c)) = O.valuation P ^ m := by
    intro c hc
    obtain ⟨h_step_15856, h_step_47700⟩ := w.valuation_exists_uniformizer L
    have aux_sym_3145 : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    have h_step_33904 : w.valuation L π = WithZero.exp (-1 : ℤ) := by
      have hle : WithZero.exp (-1 : ℤ) ≤ w.valuation L π := h_step_47700 ▸ h_step_22368 h_step_15856 (h_step_47700 ▸ aux_sym_3145)
      have aux_sym_8036 : w.valuation L π ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_5293
      have hlt := h_step_13317
      rw [← WithZero.exp_log aux_sym_8036] at hle hlt ⊢
      rw [← WithZero.exp_zero] at hlt
      have h1 := WithZero.exp_le_exp.1 hle
      have h2 := WithZero.exp_lt_exp.1 hlt
      congr 1
      omega
    have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    set m := WithZero.log (w.valuation L c) with hm
    have hz : w.valuation L (c * π ^ m) = 1 := by
      rw [map_mul, map_zpow₀, h_step_33904, ← WithZero.exp_log hc0, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← hm]
      simp
    have h1 := hunit _ (hw1 _ hz)
    rw [← hsq, map_mul, map_zpow₀, map_mul, map_zpow₀, map_mul, map_zpow₀] at h1
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1⟩
  set T := algebraMap L' K' t with hT
  set τ := O.valuation T with hτ
  have h_step_37502 : T ^ δ ! = P := by rw [hT, ← map_pow, ht, hP, hsq]
  have h_step_42157 : τ ^ δ ! = O.valuation P := by rw [hτ, ← map_pow, h_step_37502]
  have hP0 : P ≠ 0 := by simpa [hP] using aux_sym_5293
  have h_step_13577 : ∀ c : L', w'.valuation L' c < 1 → O.valuation (algebraMap L' K' c) < 1 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hres c).2 hc.le)) fun h1 => ?_
    have h2 : algebraMap L' K' c⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (hres _).1 h2
    rw [map_inv₀] at h3
    exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc0, hc⟩))
  have hP1 : O.valuation P < 1 := by
    rw [hP, hsq]
    exact h_step_13577 _ ((h_step_25307 π).2 h_step_13317)
  have hN : 0 < δ ! := Nat.factorial_pos δ
  have h_step_31128 : 0 < τ := by
    refine hpos _ fun h => hP0 ?_
    rw [← h_step_37502, h, zero_pow hN.ne']
  have hτ1 : τ < 1 := by
    by_contra h
    push_neg at h
    exact absurd (h_step_42157 ▸ one_le_pow₀ h) (not_le.2 hP1)
  have hinj : Function.Injective (τ ^ · : ℤ → O.ValueGroup) := (zpow_right_strictAnti₀ h_step_31128 hτ1).injective
  have hK : ∀ y : K, y ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ m : ℤ,
      O.valuation (algebraMap K K' y) ^ k = τ ^ ((δ ! : ℤ) * m) := by
    intro y hy
    obtain ⟨k, aux_sym_6142, h_step_21612, c, hc0, h_step_54076⟩ := hI _ K K' (algebraMap K K') O δ hfin aux_sym_8921 y hy
    have aux_sym_1515 : ∀ r ∈ Algebra.adjoin L (Set.range u), r ≠ 0 →
        ∃ m : ℤ, O.valuation (algebraMap K K' r) = O.valuation P ^ m := by
      intro r hr hr0
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨Q, rfl⟩ := hr
      have h_step_17208 : Q ≠ 0 := by
        rintro rfl
        simp at hr0
      have aux_sym_5060 : algebraMap K K' (MvPolynomial.aeval u Q) =
          MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.map (algebraMap L L') Q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
        exact congrArg (fun f => MvPolynomial.eval₂ f (algebraMap K K' ∘ u) Q) hcomp.1
      have h_step_4788 : MvPolynomial.map (algebraMap L L') Q ≠ 0 := by
        simpa using (MvPolynomial.map_injective _ (algebraMap L L').injective).ne h_step_17208
      obtain ⟨d, aux_sym_6653, h_step_37899⟩ := h_step_8321 L' K' g (algebraMap K K' ∘ u) w' O h_step_11989
        (fun q aux_sym_2439 hq => (hrank q aux_sym_2439 hq).2) _ h_step_4788
      rw [MvPolynomial.coeff_map] at aux_sym_6653 h_step_37899
      rw [← hsq] at h_step_37899
      have h_step_20583 : Q.coeff d ≠ 0 := fun h => aux_sym_6653 (by rw [h, map_zero])
      obtain ⟨m, hm⟩ := hL _ h_step_20583
      refine ⟨m, ?_⟩
      change O.valuation (algebraMap K K' (MvPolynomial.aeval u Q)) = _
      rw [aux_sym_5060, h_step_37899, hm]
    have h_step_22292 := c.2
    rw [IntermediateField.mem_adjoin_iff_div] at h_step_22292
    obtain ⟨r, hr, s, hs, hrs⟩ := h_step_22292
    have h_step_39290 : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_div] at hrs
      exact h_step_39290 hrs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [div_zero] at hrs
      exact h_step_39290 hrs
    obtain ⟨m₁, hm₁⟩ := aux_sym_1515 r hr hr0
    obtain ⟨m₂, hm₂⟩ := aux_sym_1515 s hs hs0
    refine ⟨k, aux_sym_6142, h_step_21612, m₁ - m₂, ?_⟩
    rw [h_step_54076, IntermediateField.algebraMap_apply, hrs, map_div₀, map_div₀, hm₁, hm₂, ← zpow_sub₀
      (ne_of_gt (hpos _ hP0)), ← h_step_42157, ← zpow_natCast, ← zpow_mul]
  have hK' : ∀ y : K, y ≠ 0 → ∃ n : ℤ, O.valuation (algebraMap K K' y) = τ ^ n := by
    intro y hy
    obtain ⟨k, aux_sym_6142, h_step_21612, m, hm⟩ := hK y hy
    obtain ⟨j, hj⟩ := Nat.dvd_factorial aux_sym_6142 h_step_21612
    refine ⟨j * m, (pow_left_inj₀ zero_le' zero_le' aux_sym_6142.ne').1 ?_⟩
    rw [hm, ← zpow_natCast, ← zpow_mul, hj]
    congr 1
    push_cast
    ring
  have h_step_37574 : ∀ a b : ℤ, τ ^ a ≤ τ ^ b ↔ b ≤ a := fun a b => (zpow_right_strictAnti₀ h_step_31128 hτ1).le_iff_ge
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ y : K, y ≠ 0 ∧ O.valuation (algebraMap K K' y) = τ ^ (d : ℤ) :=
    ⟨δ !, hN, algebraMap L K π, (_root_.map_ne_zero _).2 aux_sym_5293, by rw [zpow_natCast, h_step_42157]⟩
  set d := Nat.find hex with hd
  obtain ⟨aux_sym_6653, ϖ, h_step_47700, hϖ⟩ := Nat.find_spec hex
  have aux_sym_2075 : ∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' y) = τ ^ ((d : ℤ) * m) := by
    intro y hy
    obtain ⟨n, hn⟩ := hK' y hy
    have h_step_20583 : (d : ℤ) ≠ 0 := by exact_mod_cast aux_sym_6653.ne'
    have hr : 0 ≤ n % d := Int.emod_nonneg _ h_step_20583
    have hr' : n % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast aux_sym_6653)
    have hnd : (d : ℤ) * (n / d) + n % d = n := by
      exact Int.mul_ediv_add_emod n d
    by_cases h0 : n % d = 0
    · refine ⟨n / d, ?_⟩
      rw [hn]
      congr 1
      linarith
    · exfalso
      have hz : O.valuation (algebraMap K K' (y / ϖ ^ (n / d))) = τ ^ (((n % d).toNat : ℕ) : ℤ) := by
        rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, hϖ, ← zpow_mul, ← zpow_sub₀ h_step_31128.ne',
          Int.toNat_of_nonneg hr]
        congr 1
        linarith
      exact Nat.find_min hex (show (n % d).toNat < d by omega)
        ⟨by omega, _, div_ne_zero hy (zpow_ne_zero _ h_step_47700), hz⟩
  obtain ⟨e, hde⟩ : d ∣ δ ! := by
    obtain ⟨m, hm⟩ := aux_sym_2075 _ ((_root_.map_ne_zero (algebraMap L K)).2 aux_sym_5293)
    rw [← h_step_42157, ← zpow_natCast] at hm
    have h1 := hinj hm
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (d : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      have : (0 : ℤ) < δ ! := by exact_mod_cast hN
      omega
    exact ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h1⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at hde; exact absurd hde hN.ne'
    · exact h
  have h_step_30757 : e ≤ δ := by
    obtain ⟨k, aux_sym_6142, h_step_21612, m, hm⟩ := hK ϖ h_step_47700
    rw [hϖ, ← zpow_natCast, ← zpow_mul] at hm
    have h1 := hinj hm
    rw [hde] at h1
    push_cast at h1
    have h2 : (k : ℤ) = e * m := by
      have h_step_20583 : (d : ℤ) ≠ 0 := by exact_mod_cast aux_sym_6653.ne'
      apply mul_left_cancel₀ h_step_20583
      linarith
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (e : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      omega
    have h3 : e ∣ k := ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h2⟩
    exact (Nat.le_of_dvd aux_sym_6142 h3).trans h_step_21612
  have h_step_48396 : algebraMap K K' ϖ ≠ 0 := (_root_.map_ne_zero _).2 h_step_47700
  set s := T ^ d / algebraMap K K' ϖ with hs
  have aux_sym_4289 : algebraMap K K' ϖ * s = T ^ d := by
    rw [hs]
    field_simp
  set ε := algebraMap L K π / ϖ ^ e with hε
  have aux_sym_7598 : s ^ e = algebraMap K K' ε := by
    rw [hs, div_pow, ← pow_mul, ← hde, h_step_37502, hε, map_div₀, map_pow]
  have aux_sym_3785 : O.valuation (algebraMap K K' ε) = 1 := by
    rw [hε, map_div₀, map_pow, map_div₀, map_pow, hϖ, zpow_natCast, ← pow_mul, ← hde, h_step_42157]
    exact div_self (ne_of_gt (hpos _ hP0))
  have h_step_15363 : (l : 𝓞 L') ∈ w'.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_step_45958
    have h2 : w'.valuation L' (l : L') < 1 := by simpa using (h_step_25307 (l : L)).2 h1
    simpa using (w'.valuation_lt_one_iff_mem (K := L') (l : 𝓞 L')).1 (by simpa using h2)
  have he1 : O.valuation (e : K') = 1 := by
    have hnot : (e : 𝓞 L') ∉ w'.asIdeal := by
      intro hmem
      have hcop : IsCoprime (e : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => absurd (Nat.le_of_dvd he0 h) (by omega)))
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 L') * e + b * l) ∈ w'.asIdeal :=
        w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left _ hmem) (w'.asIdeal.mul_mem_left _ h_step_15363)
      have h2 : ((a : 𝓞 L') * e + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L') hab
      rw [h2] at h1
      exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hw : w'.valuation L' (e : L') = 1 := by
      refine le_antisymm (by simpa using w'.valuation_le_one (K := L') (e : 𝓞 L')) ?_
      by_contra hlt
      push_neg at hlt
      exact hnot ((w'.valuation_lt_one_iff_mem (K := L') _).1 (by simpa using hlt))
    simpa using hunit _ hw
  have h_step_44170 : O.valuation (algebraMap K K' ϖ) < 1 := by
    rw [hϖ, zpow_natCast]
    exact pow_lt_one₀ zero_le' hτ1 aux_sym_6653.ne'
  have h_step_936 : ∀ c : K, O.valuation (algebraMap K K' c) < 1 →
      O.valuation (algebraMap K K' c) ≤ O.valuation (algebraMap K K' ϖ) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨m, hm⟩ := aux_sym_2075 c hc0
    rw [hm, hϖ, h_step_37574]
    rw [hm, ← zpow_zero τ, ← not_le, h_step_37574, not_le] at hc
    have aux_sym_1538 : (0 : ℤ) < d := by exact_mod_cast aux_sym_6653
    have hm1 : 1 ≤ m := by
      have := pos_of_mul_pos_right hc aux_sym_1538.le
      omega
    nlinarith
  have h_step_4221 : ∀ y : K', y ≠ 0 → ∃ n : ℕ, O.valuation (algebraMap K K' ϖ) ^ n < O.valuation y := by
    intro y hy
    have aux_sym_2439 : algebraMap L L' π ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_5293
    obtain ⟨k, hk⟩ := (hrank _ aux_sym_2439 ((h_step_25307 π).2 h_step_13317)).1 y⁻¹
    have h1 := (O.valuation_le_one_iff _).2 hk
    rw [map_mul, map_inv₀, map_pow, ← hsq, mul_inv_le_iff₀ (hpos _ hy), one_mul, map_pow] at h1
    have h2 : O.valuation (algebraMap K K' ϖ) ^ e = O.valuation P := by
      rw [hϖ, zpow_natCast, ← pow_mul, ← hde, h_step_42157]
    refine ⟨e * k + 1, ?_⟩
    rw [pow_succ, pow_mul, h2]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (hpos _ hP0) _) h_step_44170) h1
  have hUs := hU K K' O s ε ϖ e aux_sym_7598 aux_sym_3785 he1 h_step_44170 h_step_936 h_step_4221
  have hxQ : ∀ x : K', ∃ Q : K[X], aeval T Q = x := by
    intro x
    have hint : IsIntegral K T := ⟨X ^ (δ !) - C (algebraMap L K π), monic_X_pow_sub_C _ hN.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, h_step_37502]
      exact sub_self _⟩
    have hx : x ∈ IntermediateField.adjoin K {T} := hgen ▸ IntermediateField.mem_top
    have hx' : x ∈ (IntermediateField.adjoin K {T}).toSubalgebra := hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨Q, hQ⟩ := hx'
    exact ⟨Q, hQ⟩
  let H : K[X] → ℕ → K[X] := fun Q r =>
    ∑ j ∈ Q.support with j % d = r, C (Q.coeff j * ϖ ^ (j / d)) * X ^ (j / d)
  have h_step_31253 : ∀ Q : K[X], aeval T Q = ∑ r ∈ Finset.range d, T ^ r * aeval s (H Q r) := by
    intro Q
    have h_step_12338 : ∀ j, algebraMap K K' (Q.coeff j) * T ^ j =
        T ^ (j % d) * (algebraMap K K' (Q.coeff j * ϖ ^ (j / d)) * s ^ (j / d)) := by
      intro j
      have hj : T ^ j = T ^ (j % d) * (T ^ d) ^ (j / d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hj, ← aux_sym_4289, map_mul, map_pow, mul_pow]
      ring
    calc aeval T Q = ∑ j ∈ Q.support, algebraMap K K' (Q.coeff j) * T ^ j := by
          rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      _ = ∑ r ∈ Finset.range d, ∑ j ∈ Q.support with j % d = r, algebraMap K K' (Q.coeff j) * T ^ j :=
          (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (Nat.mod_lt j aux_sym_6653)) _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [H, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [h_step_12338 j, (Finset.mem_filter.1 hj).2]
          simp only [map_mul, aeval_C, map_pow, aeval_X]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := hxQ x
  rw [h_step_31253 Q] at hx0 ⊢
  have hz : ∀ r, T ^ r * aeval s (H Q r) ≠ 0 →
      ∃ m : ℤ, O.valuation (T ^ r * aeval s (H Q r)) = τ ^ ((r : ℤ) + d * m) := by
    intro r hr
    have hr' : aeval s (H Q r) ≠ 0 := fun h => hr (by rw [h, mul_zero])
    obtain ⟨c, hc⟩ := hUs _ hr'
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact hr' hc
    obtain ⟨m, hm⟩ := aux_sym_2075 c hc0
    exact ⟨m, by rw [map_mul, map_pow, hc, hm, ← zpow_natCast, ← zpow_add₀ h_step_31128.ne']⟩
  obtain ⟨aux_sym_6612, hr0, hmax⟩ := Finset.exists_max_image (Finset.range d)
    (fun r => O.valuation (T ^ r * aeval s (H Q r))) ⟨0, Finset.mem_range.2 aux_sym_6653⟩
  have h_step_18726 : T ^ aux_sym_6612 * aeval s (H Q aux_sym_6612) ≠ 0 := by
    intro h
    apply hx0
    refine Finset.sum_eq_zero fun r hr => ?_
    have := hmax r hr
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact this
  obtain ⟨m0, hm0⟩ := hz aux_sym_6612 h_step_18726
  refine ⟨t ^ ((aux_sym_6612 : ℤ) + d * m0), ?_⟩
  rw [Valuation.map_sum_eq_of_lt _ hr0, hm0, map_zpow₀, map_zpow₀]
  intro r hr
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
  rcases eq_or_ne (T ^ r * aeval s (H Q r)) 0 with h | h
  · rw [h, map_zero]
    exact hpos _ h_step_18726
  refine lt_of_le_of_ne (hmax r hr.1) fun heq => hr.2 ?_
  obtain ⟨m, hm⟩ := hz r h
  rw [hm, hm0] at heq
  have h1 := congrArg (· % (d : ℤ)) (hinj heq)
  simp only [Int.add_mul_emod_self_left] at h1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr.1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr0)] at h1
  exact_mod_cast h1

public theorem aux_lem_28753 : intermediateFieldNumberFieldFinrankDef_33 :=
  aux_lem_1457 aux_sym_2436 aux_lem_15321 aux_lem_21481

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
