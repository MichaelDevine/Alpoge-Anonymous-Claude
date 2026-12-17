module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem complex_log_le_of_weierstrass_lem (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem le_of_weierstrass_finset_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma log_le_lem_401 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have aux_sym_6035 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma deriv_norm_le_lem_7 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (h_step_56114 : AuxNs1978)
    (hCoeff : AuxNs4869) (h_step_38537 : weierstrassDef_51) (h_step_17552 : complexDerivNormDef_10 C)
    (h_step_8240 : weierstrassComplexNormDef_7 P) (h_step_41842 : weierstrassComplexLogDef_9 s) (h_step_48679 : finsetCardDef_10 t)
    (h_step_3579 : weierstrassLinIndepComplexDef_6 R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (aux_sym_8982 C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (h_step_6957 : weierstrassComplexDef_33 W L f)
    (hG : complexDerivDef_29 (W.baseChange ℚ).LFunction G) (hθ : AuxNs331 f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, aux_sym_2099, -, hM, hf⟩ := h_step_6957
  have hE := h_step_56114 W hΔ aux_sym_2099
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have h_step_53513 := h_step_17552 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at h_step_53513
  have hdvd := h_step_38537 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := h_step_41842 W hΔ aux_sym_2099
  have hT : weierstrassCardDef (W.baseChange ℚ) ≤ t := le_of_weierstrass_finset_lem _ e t (h_step_48679 A B hdisc)
  have h_step_54887 := (h_step_8240 (2 * n + 1) W hΔ aux_sym_2099).1
  rw [hidx] at h_step_54887
  have hR := h_step_3579 k W hΔ aux_sym_2099 Q hQ
  have aux_sym_5417 := complex_log_le_of_weierstrass_lem W hΔ
  have aux_sym_6035 : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ aux_sym_5228 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_step_7190 : (0 : ℝ) < aux_sym_5228 W := by linarith
  set Ω := integralWeierstrassDef (W.map (Int.castRingHom ℝ))
  set ρ := aux_decl_123 (W.baseChange ℚ) Q
  set N := (aux_sym_5228 W : ℝ)
  have h_step_18650 : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ aux_sym_5417) hR
  have h_step_49514 : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add h_step_7190]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left h_step_54887 (rpow_nonneg h_step_7190.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    h_step_53513.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_step_49514 h_step_18650)
    _ = (aux_sym_8982 C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold aux_sym_8982
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma aux_lem_31888 {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (h_step_56114 : AuxNs1978)
    (hCoeff : AuxNs4869) (h_step_22239 : weierstrassPrimeDef_13) (h_step_38537 : weierstrassDef_51)
    (h_step_37329 : weierstrassComplexLogDef_7 m) (h_step_35719 : weierstrassPrimeComplexDef_2) (h_step_11312 : primeLogDef_7 l)
    (h_step_17552 : complexDerivNormDef_10 C) (h_step_8240 : weierstrassComplexNormDef_7 P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (aux_sym_917 m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : weierstrassComplexDef_33 W L f) (hG : complexDerivDef_29 (W.baseChange ℚ).LFunction G)
    (hθ : AuxNs331 f G θ) (Ω : ℝ) (h_step_54887 : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (aux_sym_4939 : G 1 ≠ 0) (q : ℕ) (aux_sym_2439 : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, aux_sym_2099, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : weierstrassPrimeDef_23 W a := h_step_56114 W hΔ aux_sym_2099
  have hR : cardDef_11 a := hCoeff W a hE
  obtain ⟨c, hc1, h_step_43568, h_step_48520⟩ := h_step_37329 W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, aux_sym_2101, h_step_5770, h_step_25284⟩ := h_step_11312 M hM
  have hNM : aux_sym_5228 W ∣ M := h_step_38537 W M f a hΔ hE hf
  have h_step_54698 : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    h_step_5770 (dvd_trans (of_weierstrass_prime_lem_4 aux_sym_2101 hΔ h) hNM)
  obtain ⟨γ, hγ, h_step_25849⟩ := h_step_35719 W M p₀ f a G hM hE hf hG aux_sym_2101 h_step_5770 h_step_54698
  obtain ⟨h_step_12154, h_step_37723⟩ := aux_le_lem_5738 aux_sym_2101.two_le ((h_step_22239 W p₀ aux_sym_2101).1 h_step_54698)
  set t : ℤ := (p₀ : ℤ) + 1 - aux_sym_1277 W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg h_step_12154.le]
  have h_step_1129 : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_step_39428 : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_step_1129]
      exact h_step_53081
    exact_mod_cast this
  have hdvd := of_prime_lem_80 aux_sym_2439 hu0 hr0 h_step_39428 hq
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [h_step_39428]; simp)
  have h_step_51432 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr aux_sym_6142) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_49339 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_step_26016 : 0 < |Ω| := abs_pos.mpr h_step_16064
  have h_step_18359 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← h_step_53081, ← h_step_1129, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_step_44391 : |Ω| ≠ 0 := h_step_26016.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_49339, hku]
      field_simp
    rw [heq]
    exact h_step_51432
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_7333 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have aux_sym_6035 : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have aux_sym_1520 : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have aux_sym_393 : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast h_step_37723
    have aux_sym_446 : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul h_step_43568 h_step_25284 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have aux_sym_5417 := log_le_lem_401 hM1 n hδ
    rw [h_step_1129]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left aux_sym_393 (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have h_step_4260 : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_step_17552 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ aux_sym_5228 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have aux_sym_6804 : (0 : ℝ) < aux_sym_5228 W := by linarith
  have h_step_54676 : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_step_6662 : (Ω : ℂ) ∈ L.lattice := (h_step_54887 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_step_8240 (4 * n + 3) W hΔ aux_sym_2099).2 L hL (Ω : ℂ) h_step_6662 (Complex.ofReal_ne_zero.mpr h_step_16064)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have aux_sym_3753 : 1 ≤ (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) *
          (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add aux_sym_6804]
        simp
      calc (1 : ℝ) = (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) *
            (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg aux_sym_6804.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left aux_sym_3753 (inv_nonneg.mpr h_step_26016.le)
      _ = (P (4 * n + 3) : ℝ) * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have aux_sym_5406 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add aux_sym_7333]
    congr 1
    ring
  have hK0 : 0 ≤ (aux_sym_917 m l C P n : ℝ) := Nat.cast_nonneg _
  have h_step_16365 : (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := h_step_18359
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul aux_sym_1520 h_step_4260 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) aux_sym_1520))
          h_step_54676 (inv_nonneg.mpr h_step_26016.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) aux_sym_1520) (le_trans (norm_nonneg _) h_step_4260)
    _ = (aux_sym_917 m l C P n : ℝ) * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [aux_sym_5406]
        unfold aux_sym_917
        push_cast
        ring
    _ ≤ K * (aux_sym_5228 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_step_16365 (rpow_nonneg aux_sym_6804.le _) (hK0.trans hK)) hMp
          (rpow_nonneg aux_sym_7333.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg aux_sym_6804.le _))

theorem aux_lem_25447 : auxDef_13133 := by
  intro m l C P R s t h_step_56114 hCoeff h_step_22239 h_step_38537 h_step_37329 h_step_35719 h_step_11312 h_step_17552 h_step_8240 h_step_41842 h_step_48679 h_step_3579
    r k n W L M f G θ B h_step_6957 hG hθ hB
  have hA : (aux_sym_8982 C P R t r k n : ℝ) ≤ (auxDef_12493 m l C P R t r k n : ℝ) := by
    have h : aux_sym_8982 C P R t r k n ≤ auxDef_12493 m l C P R t r k n := by
      unfold auxDef_12493
      omega
    exact_mod_cast h
  have h_step_46287 : (aux_sym_917 m l C P n : ℝ) ≤ (auxDef_12493 m l C P R t r k n : ℝ) := by
    have h : aux_sym_917 m l C P n ≤ auxDef_12493 m l C P R t r k n := by
      unfold auxDef_12493
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun aux_sym_4939 => ?_⟩
  · rw [hB]
    exact deriv_norm_le_lem_7 h_step_56114 hCoeff h_step_38537 h_step_17552 h_step_8240 h_step_41842 h_step_48679 h_step_3579 r k n rfl _ hA
      W L M f G θ h_step_6957 hG hθ Q hQ
  · obtain ⟨Ω, h_step_54887⟩ := complex_iff_lem_28 L
    refine ⟨Ω, h_step_54887, fun q hq j hj aux_sym_6589 => ?_⟩
    rw [hB]
    exact aux_lem_31888 h_step_56114 hCoeff h_step_22239 h_step_38537 h_step_37329 h_step_35719 h_step_11312 h_step_17552 h_step_8240 n rfl _ h_step_46287
      W L M f G θ h_step_6957 hG hθ Ω h_step_54887 q hq aux_sym_4939 j hj aux_sym_6589

end AuxNs3019
