module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma complex_log_le_of_weierstrass_lem (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h_step_16249 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : auxDef_564 (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_step_34892 : (864 : ℝ) ≤ auxDef_564 (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma le_of_weierstrass_finset_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ auxDef_2138 A B) (N : ℕ)
    (hN : ∀ s : Finset (auxDef_2138 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    weierstrassCardDef W ≤ N := by
  unfold weierstrassCardDef
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma of_prime_lem_80 {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (aux_sym_6589 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr aux_sym_6142), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := aux_sym_6589 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_le_lem_401 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma aux_le_lem_5738 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma of_weierstrass_prime_lem_4 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ aux_sym_5228 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold aux_sym_5228 prodDef_40
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma complex_iff_lem_28 (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz h_step_32627 => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using h_step_32627
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, h_step_7982⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact h_step_7982)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma deriv_norm_le_lem_7 (h_step_56114 : AuxNs1978) (hCoeff : AuxNs4869)
    (h_step_38537 : weierstrassDef_51) (h_step_17552 : complexDerivNormDef_3) (h_step_4470 : weierstrassComplexNormDef_8)
    (h_step_41842 : weierstrassComplexLogDef_3) (h_step_48679 : finsetCardDef_36) (h_step_3579 : weierstrassLinIndepComplexDef) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
      complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := h_step_17552 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_step_4470 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, h_step_28926⟩ := h_step_3579 k
  obtain ⟨N₀, hN₀⟩ := h_step_48679
  obtain ⟨_, _, hSM⟩ := h_step_41842
  have h_step_20122 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_step_32226 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ h_step_6957 hG hθ P hP
  obtain ⟨hΔ, aux_sym_2099, -, hM, hf⟩ := h_step_6957
  have hE := h_step_56114 W hΔ aux_sym_2099
  have h_step_53513 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_step_38537 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ aux_sym_2099
  have hT : weierstrassCardDef (W.baseChange ℚ) ≤ N₀ := le_of_weierstrass_finset_lem _ e N₀ (hN₀ A B hdisc)
  have h_step_54887 := (hC₂ W hΔ aux_sym_2099).1
  have hR := h_step_28926 W hΔ aux_sym_2099 P hP
  have aux_sym_5417 := complex_log_le_of_weierstrass_lem W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ aux_sym_5228 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_step_7190 : (0 : ℝ) < aux_sym_5228 W := by linarith
  have hR' : c₃ ≤ aux_decl_123 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ aux_sym_5417
    nlinarith
  have h_step_44754 : c₂ ≤ (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (aux_sym_5228 W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add h_step_7190]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (aux_sym_5228 W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (aux_sym_5228 W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_54887 (rpow_nonneg h_step_7190.le _)
  have hPR : c₂ * c₃ ≤ (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) *
      integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P :=
    mul_le_mul h_step_44754 hR' hc₃.le (hc₂.le.trans h_step_44754)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h_step_35136 : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    h_step_53513.trans (mul_le_mul (le_max_left _ _) h_step_35136 (rpow_nonneg (by linarith) _) h_step_20122)
  have h2 : (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg h_step_20122 (sq_nonneg _)) h_step_32226.le
  calc ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg h_step_20122 hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ h_step_32226.ne']
        ring
    _ ≤ K * ((aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
          aux_decl_123 (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR h_step_32226.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma aux_lem_31888 (h_step_56114 : AuxNs1978) (hCoeff : AuxNs4869)
    (h_step_22239 : weierstrassPrimeDef_13) (h_step_38537 : weierstrassDef_51) (h_step_37329 : weierstrassComplexLogDef_5)
    (h_step_35719 : weierstrassPrimeComplexDef_2) (h_step_11312 : primeLogDef_2) (h_step_17552 : complexDerivNormDef_3)
    (h_step_8240 : weierstrassComplexNormDef_8) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), weierstrassComplexDef_33 W L f →
      complexDerivDef_29 (W.baseChange ℚ).LFunction G → AuxNs331 f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := h_step_37329
  obtain ⟨C₂, hC₂⟩ := h_step_11312
  obtain ⟨C₃, h_step_28926⟩ := h_step_17552 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, h_step_30400⟩ := h_step_8240 (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω h_step_54887 r hr aux_sym_4939 n aux_sym_1930 hn
  obtain ⟨hΔ, aux_sym_2099, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrassPrimeDef_23 W a := h_step_56114 W hΔ aux_sym_2099
  have hR : cardDef_11 a := hCoeff W a hE
  obtain ⟨c, hc1, h_step_43568, h_step_48520⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, aux_sym_2101, h_step_5770, h_step_25284⟩ := hC₂ M hM
  have hNM : aux_sym_5228 W ∣ M := h_step_38537 W M f a hΔ hE hf
  have h_step_54698 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_step_5770 (dvd_trans (of_weierstrass_prime_lem_4 aux_sym_2101 hΔ h) hNM)
  obtain ⟨γ, hγ, h_step_25849⟩ := h_step_35719 W M l f a G hM hE hf hG aux_sym_2101 h_step_5770 h_step_54698
  obtain ⟨h_step_12154, h_step_37723⟩ := aux_le_lem_5738 aux_sym_2101.two_le ((h_step_22239 W l aux_sym_2101).1 h_step_54698)
  set t : ℤ := (l : ℤ) + 1 - aux_sym_1277 W l with ht
  have hmem := h_step_48520 γ hγ I
  rw [← h_step_25849] at hmem
  have h_step_38824 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_step_54887 _).mp h_step_38824
  have h_step_16064 : Ω ≠ 0 := by
    rintro rfl
    apply aux_sym_4939
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply aux_sym_4939
    rw [hr]
    simp
  have h_step_53081 : (c : ℝ) * t * r = k := mul_right_cancel₀ h_step_16064 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_step_12154.le]
  have h_step_53201 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_step_39428 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_step_53201]
      exact h_step_53081
    exact_mod_cast this
  have hdvd := of_prime_lem_80 aux_sym_1930 hm0 hr0 h_step_39428 hn
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_step_39428]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr aux_sym_6142) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_49339 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_step_26016 : 0 < |Ω| := abs_pos.mpr h_step_16064
  have aux_sym_10062 : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have aux_sym_9143 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_step_53081, ← h_step_53201, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_step_44391 : |Ω| ≠ 0 := h_step_26016.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_49339, aux_sym_9143]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_7333 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have h_step_432 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_step_52271 : 0 ≤ max C₂ 0 := le_max_right _ _
  have h_step_21450 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have aux_sym_393 : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_step_37723
    have h_step_29901 : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      h_step_43568.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have h_step_45148 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      h_step_25284.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have aux_sym_446 : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul h_step_29901 h_step_45148 (Nat.cast_nonneg _) (mul_nonneg h_step_432 hX.le)
    have aux_sym_5417 := log_le_lem_401 hM1 hδ
    rw [h_step_53201]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left aux_sym_393 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have h_step_4260 : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_step_28926 M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg aux_sym_7333.le _))
  have hN1 : (1 : ℝ) ≤ aux_sym_5228 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have aux_sym_6804 : (0 : ℝ) < aux_sym_5228 W := by linarith
  have h_step_54676 : |Ω|⁻¹ ≤ (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have h_step_6662 : (Ω : ℂ) ∈ L.lattice := (h_step_54887 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_step_30400 W hΔ aux_sym_2099).2 L hL (Ω : ℂ) h_step_6662 (Complex.ofReal_ne_zero.mpr h_step_16064)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg aux_sym_6804.le]
        field_simp
  have aux_sym_5406 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add aux_sym_7333]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have h_step_16365 : (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := aux_sym_10062
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb h_step_4260 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          h_step_54676 (inv_nonneg.mpr h_step_26016.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) h_step_4260)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [aux_sym_5406]
        ring
    _ ≤ K * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_step_16365 (rpow_nonneg aux_sym_6804.le _) (hK0.trans hK)) hMp
          (rpow_nonneg aux_sym_7333.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg aux_sym_6804.le _))

theorem aux_lem_12950 : auxDef_9038 := by
  intro h_step_56114 hCoeff h_step_22239 h_step_38537 h_step_37329 h_step_35719 h_step_11312 h_step_17552 h_step_8240 h_step_41842 h_step_48679 h_step_3579 r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    deriv_norm_le_lem_7 h_step_56114 hCoeff h_step_38537 h_step_17552 h_step_8240 h_step_41842 h_step_48679 h_step_3579 r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    aux_lem_31888 h_step_56114 hCoeff h_step_22239 h_step_38537 h_step_37329 h_step_35719 h_step_11312 h_step_17552 h_step_8240 δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B h_step_6957 hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun aux_sym_4939 => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ h_step_6957 hG hθ P hP
  · obtain ⟨Ω, h_step_54887⟩ := complex_iff_lem_28 L
    refine ⟨Ω, h_step_54887, fun s hs n hn aux_sym_6589 => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ h_step_6957 hG hθ Ω h_step_54887 s hs aux_sym_4939 n hn aux_sym_6589

end AuxNs3019
