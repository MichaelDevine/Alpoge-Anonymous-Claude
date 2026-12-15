import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

namespace WittSubspaceNs160

theorem matrix_linear_le_of_fin_place_lem_2 {K : Type*} [Field K] (f : AbsoluteValue K ℝ)
    (hf : IsNonarchimedean f) {x : K} (hx : IsIntegral ℤ x) : f x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra h
  push_neg at h
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hxm : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i :=
    eq_neg_of_add_eq_zero_right matrix_linear_eq_of_mvpoly_poly_lem_12
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [h0] at matrix_linear_eq_of_mvpoly_poly_lem_12
    simp at matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨b, hb, hle⟩ := hf.finset_image_add_of_nonempty (g := fun i => p.coeff i • x ^ i)
    (Finset.nonempty_range_iff.mpr hpos.ne')
  have hc : f (p.coeff b : K) ≤ 1 :=
    hf.apply_intCast_le_one (map_zero_le f 1) (map_one f) (map_neg_eq_map f)
  have h1 : f (x ^ p.natDegree) ≤ f x ^ b := by
    rw [hxm, AbsoluteValue.map_neg]
    refine hle.trans ?_
    simp only [zsmul_eq_mul, map_mul, map_pow]
    calc f (p.coeff b : K) * f x ^ b ≤ 1 * f x ^ b :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (f.nonneg x) _)
      _ = f x ^ b := one_mul _
  have h2 : f x ^ b < f x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.mp hb)
  rw [map_pow] at h1
  linarith

variable {F : Type} [Field F] [NumberField F]

def mvpolyPolyIdealDef_2 (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f) (hle : ∀ y : 𝓞 F, f y ≤ 1) :
    Ideal (𝓞 F) where
  carrier := {y | f y < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (hf _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc f c * f a ≤ 1 * f a := mul_le_mul_of_nonneg_right (hle c) (f.nonneg _)
      _ < 1 := by rw [one_mul]; exact ha

theorem prime_prop_lem_40 (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) : (mvpolyPolyIdealDef_2 f hf hle).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ f ((1 : 𝓞 F) : F) < 1
    simp
  mem_or_mem' {a b} hab := by
    show f a < 1 ∨ f b < 1
    have hab' : f a * f b < 1 := by
      have : f ((a * b : 𝓞 F) : F) < 1 := hab
      simpa using this
    by_contra h
    push_neg at h
    have : 1 ≤ f a * f b := by nlinarith
    linarith

theorem mvpolyPolyDef_6 (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {π : 𝓞 F}
    (hπ : π ∈ P.asIdeal) (h_sum_hyp_280 : π ∉ P.asIdeal ^ 2) {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ (k : ℕ) (s z : 𝓞 F), s ∉ P.asIdeal ∧ z ∉ P.asIdeal ∧ s * x = π ^ k * z := by
  classical
  have hex : ∃ n, x ∉ P.asIdeal ^ n := by
    by_contra h
    push_neg at h
    have hm : x ∈ ⨅ n : ℕ, P.asIdeal ^ n := Submodule.mem_iInf _ |>.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P.asIdeal P.isPrime.ne_top] at hm
    exact hx ((Submodule.mem_bot _).mp hm)
  have hN : x ∉ P.asIdeal ^ Nat.find hex := Nat.find_spec hex
  have val_fld_4070 : Nat.find hex ≠ 0 := by
    intro h
    apply hN
    rw [h, pow_zero]
    simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero val_fld_4070
  have hxk : x ∈ P.asIdeal ^ k := by
    by_contra h
    exact Nat.find_min hex (by omega : k < Nat.find hex) h
  rw [hk] at hN
  have hdvd : P.asIdeal ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hdvd
  have hJP : ¬ J ≤ P.asIdeal := by
    intro h
    apply h_sum_hyp_280
    have : Ideal.span {π} ≤ P.asIdeal ^ 2 := by
      rw [matrix_eq_zero_lem_168, pow_two]
      exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self π)
  have h_le_hyp_7954 : ¬ J ^ k ≤ P.asIdeal := fun h => hJP (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s, h_le_hyp_5314, hsP⟩ := Set.not_subset.mp h_le_hyp_7954
  have hsx : s * x ∈ Ideal.span {π ^ k} := by
    have : J ^ k * P.asIdeal ^ k = Ideal.span {π ^ k} := by
      rw [← mul_pow, mul_comm, ← matrix_eq_zero_lem_168, Ideal.span_singleton_pow]
    rw [← this]
    exact Ideal.mul_mem_mul h_le_hyp_5314 hxk
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hsx
  refine ⟨k, s, z, hsP, fun h_step_hyp_8818 => ?_, by rw [← hz, mul_comm]⟩
  have hmem : s * x ∈ P.asIdeal ^ (k + 1) := by
    rw [← hz, pow_succ']
    exact Ideal.mul_mem_mul h_step_hyp_8818 (Ideal.pow_mem_pow hπ k)
  rcases Ideal.IsPrime.mul_mem_pow _ hmem with h | h
  · exact hsP h
  · exact hN h

theorem value_2 (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (f : AbsoluteValue F ℝ)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) (hlt : ∀ y : 𝓞 F, f y < 1 ↔ y ∈ P.asIdeal)
    {π x s z : 𝓞 F} {k : ℕ} (hs : s ∉ P.asIdeal) (hz : z ∉ P.asIdeal)
    (h : s * x = π ^ k * z) :
    f x = f π ^ k := by
  have h1 : ∀ y : 𝓞 F, y ∉ P.asIdeal → f y = 1 := fun y hy =>
    le_antisymm (hle y) (not_lt.mp fun h' => hy ((hlt y).mp h'))
  have := congrArg (fun y : 𝓞 F => f (y : F)) h
  push_cast at this
  simp only [map_mul, map_pow] at this
  rw [h1 s hs, h1 z hz] at this
  simpa using this

end WittSubspaceNs160

theorem WittSubspaceNs160 : IsWittSubspaceEqPred878 := by
  intro F _ _ _ v core_arithmetic_eq_lem_15176 ⟨n, core_arithmetic_le_lem_1142, hn⟩
  let w : AbsoluteValue F ℝ := v.comp (algebraMap F ArtinGaloisStruct462).injective
  have hw : ∀ a : F, w a = v (up a) := fun a => rfl
  have h_step_hyp_22780 : IsNonarchimedean w := fun a b => by
    simp only [hw, map_add]
    exact core_arithmetic_eq_lem_15176 _ _
  have hle : ∀ y : 𝓞 F, w y ≤ 1 := fun y =>
    WittSubspaceNs160.matrix_linear_le_of_fin_place_lem_2 w h_step_hyp_22780 (RingOfIntegers.isIntegral_coe y)
  have hprime := WittSubspaceNs160.prime_prop_lem_40 w h_step_hyp_22780 hle
  have coeff_ne_zero_of_val_lem : WittSubspaceNs160.mvpolyPolyIdealDef_2 w h_step_hyp_22780 hle ≠ ⊥ := by
    intro h
    have hmem : (n : 𝓞 F) ∈ WittSubspaceNs160.mvpolyPolyIdealDef_2 w h_step_hyp_22780 hle := by
      show w ((n : 𝓞 F) : F) < 1
      rw [hw]
      simpa using hn
    rw [h, Submodule.mem_bot] at hmem
    exact core_arithmetic_le_lem_1142 (by exact_mod_cast hmem)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨_, hprime, coeff_ne_zero_of_val_lem⟩
  let l : FinitePlace F := FinitePlace.mk P
  have h_log_height_eq_hyp_10 : ∀ y : 𝓞 F, w y < 1 ↔ y ∈ P.asIdeal := fun y => Iff.rfl
  have hll : ∀ y : 𝓞 F, l.1 y ≤ 1 := fun y => FinitePlace.norm_le_one F P y
  have hlt : ∀ y : 𝓞 F, l.1 y < 1 ↔ y ∈ P.asIdeal := fun y =>
    FinitePlace.norm_lt_one_iff_mem F P y
  obtain ⟨π, h_step_hyp_15080, h_sum_hyp_280⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot
    P.isPrime.ne_top 1
  rw [pow_one] at h_step_hyp_15080
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    exact h_sum_hyp_280 (Submodule.zero_mem _)
  have h_mem_hyp_1174 : (π : F) ≠ 0 := by exact_mod_cast nat_deg_lt_fld_2
  have h_val_hyp_266 : 0 < w π ∧ w π < 1 := ⟨w.pos h_mem_hyp_1174, (h_log_height_eq_hyp_10 π).mpr h_step_hyp_15080⟩
  have h_step_hyp_36288 : 0 < l.1 π ∧ l.1 π < 1 := ⟨l.1.pos h_mem_hyp_1174, (hlt π).mpr h_step_hyp_15080⟩
  have key : ∀ a : F, l.1 a < 1 → w a < 1 := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have core_arithmetic_exists_lem_828 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at ha0
    obtain ⟨IsNormNormLePred, sc, zc, mvpoly_poly_supp_mem_lem_114, deriv_card_coeff_prop_lem, hc⟩ := WittSubspaceNs160.mvpolyPolyDef_6 P h_step_hyp_15080 h_sum_hyp_280 hc0
    obtain ⟨det_le_lem_16, sd, sum_prop_of_coeff_lem, artin_galois_eq_lem_3870, h_diff_hyp_86, h_diff_on_diff_hyp_6⟩ := WittSubspaceNs160.mvpolyPolyDef_6 P h_step_hyp_15080 h_sum_hyp_280 core_arithmetic_exists_lem_828
    have lc := WittSubspaceNs160.value_2 P l.1 hll hlt mvpoly_poly_supp_mem_lem_114 deriv_card_coeff_prop_lem hc
    have ld := WittSubspaceNs160.value_2 P l.1 hll hlt artin_galois_eq_lem_3870 h_diff_hyp_86 h_diff_on_diff_hyp_6
    have cont_eq_lem_72 := WittSubspaceNs160.value_2 P w hle h_log_height_eq_hyp_10 mvpoly_poly_supp_mem_lem_114 deriv_card_coeff_prop_lem hc
    have wd := WittSubspaceNs160.value_2 P w hle h_log_height_eq_hyp_10 artin_galois_eq_lem_3870 h_diff_hyp_86 h_diff_on_diff_hyp_6
    rw [map_div₀, lc, ld, div_lt_one (pow_pos h_step_hyp_36288.1 _)] at ha
    have hk : det_le_lem_16 < IsNormNormLePred := (pow_lt_pow_iff_right_of_lt_one₀ h_step_hyp_36288.1 h_step_hyp_36288.2).mp ha
    rw [map_div₀, cont_eq_lem_72, wd, div_lt_one (pow_pos h_val_hyp_266.1 _)]
    exact pow_lt_pow_right_of_lt_one₀ h_val_hyp_266.1 h_val_hyp_266.2 hk
  have hnt : l.1.IsNontrivial := ⟨π, h_mem_hyp_1174, h_step_hyp_36288.2.ne⟩
  have heq := AbsoluteValue.isEquiv_of_lt_one_imp hnt key
  obtain ⟨c, hc, h_eq_hyp_9734⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨l, core_arithmetic_eq_lem_15176, c, hc, fun a => (congrFun h_eq_hyp_9734 a).symm⟩

end Arithmetic2.Parshin.WittSubspaceNs2
