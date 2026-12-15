module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart15
public import Proofs.CoreArithmetic.CorollariesCoeffNatDegPart2
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart3
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumEq

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def IsAbelianHeightsLePred74 (e H : ℕ) : ℕ :=
  e * IsAbelianHeightsLePred68 e (e * H) + e * IsAbelianHeightsLePred68 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem abelian_heights_le_lem_882 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    IsAbelianHeightsLePred74 e H ≤ IsAbelianHeightsLePred74 e' H' := by
  unfold IsAbelianHeightsLePred74
  gcongr
  all_goals first
    | exact abelian_heights_le_lem_650 he (Nat.mul_le_mul he hH)
    | exact abelian_heights_le_lem_650 he hH
    | omega

theorem abelian_heights_eq_lem_900 : Primrec₂ IsAbelianHeightsLePred74 := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => IsAbelianHeightsLePred68 q.1 (q.1 * q.2) :=
    abelian_heights_eq_lem_2348.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => IsAbelianHeightsLePred68 q.1 q.2 :=
    abelian_heights_eq_lem_2348.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma abelian_heights_le_lem_446 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ IsPrimeSpectrumIdealNormIdealLtPred4 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma abelian_heights_prop_of_prime_spectrum_ideal_lem_4 {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (h_le_hyp_4534 : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    IsPrimeSpectrumIdealNormIdealLtPred4 g (aeval x p) ≤ IsPrimeSpectrumIdealNormIdealLtPred4 G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((prime_spectrum_val_abs_lt_lem_2 x).union (prime_spectrum_val_abs_lt_lem_4 hG)).subset fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have key := prime_spectrum_ideal_norm_le_of_abs_lem
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (prime_spectrum_ideal_abs_mem_lem hn) (by
      intro v core_arithmetic_eq_lem_15176
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
      · exact absurd (hnp F x v hR hx') (not_le.mpr core_arithmetic_eq_lem_15176)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le core_arithmetic_eq_lem_15176 (h_le_hyp_4534 F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := prime_spectrum_eq_lem_4 F n hn
  unfold IsPrimeSpectrumIdealNormIdealLtPred4
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma coeff_abs_le_lem_42 {P : ℚ[X]} {e H : ℕ} (h : AbelianHeightsNs144 P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, h_mem_hyp_3410, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma val_le_of_prime_spectrum_lem_46 {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
    (v : HeightOneSpectrum (𝓞 F)) (hx : v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h : algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i : 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _

private lemma prime_spectrum_ideal_val_exists_lem {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : AbelianHeightsNs144 P e M)
    (hG : AbelianHeightsNs144 G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := coeff_abs_le_lem_42 hP
  obtain ⟨g, hg, -⟩ := coeff_abs_le_lem_42 (hG.pow N)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have core_arithmetic_mem_lem_832 : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have core_arithmetic_le_lem_1142 : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 core_arithmetic_eq_zero_lem_46)
  have matrix_eq_lem_224 : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← core_arithmetic_mem_lem_832]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ matrix_eq_lem_224.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), core_arithmetic_le_lem_1142, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast core_arithmetic_le_lem_1142.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, matrix_eq_lem_224]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (val_le_of_prime_spectrum_lem_46 Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem abelian_heights_prop_of_deriv_nat_deg_lem {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (h_le_hyp_13138 : g.comp p = derivative p * G) (h_ne_zero_hyp_1506 : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : AbelianHeightsNs144 p e H)
    (hg : AbelianHeightsNs144 g e H) (h_le_hyp_6126 : AbelianHeightsNs144 G e H) {ε MatrixLinearNs774 : ℝ} (hε0 : 0 < ε) (h_mem_hyp_1704 : 0 ≤ MatrixLinearNs774)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (h_step_hyp_45128 : IsNatDegNeZeroPred4 F g (ε / p.natDegree) (B + MatrixLinearNs774)) : IsNatDegNeZeroPred4 F G ε (B + (MatrixLinearNs774 + IsAbelianHeightsLePred74 e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have h_le_hyp_1782 : 1 ≤ H := by
    obtain ⟨z, hz, h_norm_lt_hyp_2⟩ := hp.2 p.natDegree
    have h_step_hyp_21172 : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← h_norm_lt_hyp_2]; simp))
    exact_mod_cast (Int.one_le_abs h_step_hyp_21172).trans hz
  have h_ne_zero_hyp_648 : g.comp p ≠ 0 := by rw [h_le_hyp_13138]; exact mul_ne_zero hp' h_ne_zero_hyp_1506
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, core_arithmetic_le_lem_1142, h_le_hyp_11278, hQ, h_le_hyp_4534⟩ := prime_spectrum_ideal_val_exists_lem h_ne_zero_hyp_648 (hg.comp hp) h_le_hyp_6126 hN
  rw [← hM] at h_le_hyp_11278
  have h_step_hyp_52732 : AbelianHeightsNs242 (1 : ℚ[X]) e H := AbelianHeightsNs144.coeff_nat_deg_abs_le_lem_18 ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ h_le_hyp_1782
  have hc := fun x : F => nat_deg_abs_le_of_coprime_lem_2 isCoprime_one_right (hp.coeff_nat_deg_abs_le_lem_18 h_le_hyp_1782) h_step_hyp_52732 F x
  have h_step_hyp_60686 := abelian_heights_le_lem_374 hp'
    (hp.mvpoly_poly_deriv_mem_lem.coeff_nat_deg_abs_le_lem_18 (by simpa using Nat.mul_le_mul (hp1.trans hp.1) h_le_hyp_1782)) F
  have hK : ((IsAbelianHeightsLePred74 e H : ℕ) : ℝ) =
      e * (IsAbelianHeightsLePred68 e (e * H) : ℝ) + e * (IsAbelianHeightsLePred68 e H : ℝ) + M + 1 := by
    rw [hM]; unfold IsAbelianHeightsLePred74; push_cast; ring
  have h_le_hyp_10130 : (0 : ℝ) ≤ IsAbelianHeightsLePred68 e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_step_hyp_14068 : 0 ≤ e * (IsAbelianHeightsLePred68 e H : ℝ) ∧ 0 ≤ e * (IsAbelianHeightsLePred68 e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 h_le_hyp_10130, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have diff_on_diff_exists_lem_8 : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast core_arithmetic_le_lem_1142),
      (by exact_mod_cast h_le_hyp_11278 : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := coeff_abs_le_lem_42 hp
    exact hP ▸ val_le_of_prime_spectrum_lem_46 P v hx
  have h_eq_hyp_898 : (G.natDegree : ℝ) ≤ e := by exact_mod_cast h_le_hyp_6126.1
  have h_nat_deg_le_hyp_100 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have log_height_abs_le_lem : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree h_le_hyp_13138
    rw [natDegree_comp, natDegree_mul hp' h_ne_zero_hyp_1506, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with h_step_hyp_7092
  have IsPolyCoeffNatDegLePred6 : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) log_height_abs_le_lem
    push_cast at h
    rw [h_step_hyp_7092]; field_simp; linarith
  have card_prod_le_lem_28 : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x h_ne_zero_hyp_1812
  have htx := log_height_le_lem_88 x
  have htc := abelian_heights_le_lem_446 G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (IsAbelianHeightsLePred68 e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (IsAbelianHeightsLePred68 e (e * H) : ℝ) := mul_le_mul h_eq_hyp_898 (h_step_hyp_60686    x hx) htx he0
    linarith
  rw [IsPolyCoeffNatDegLePred6]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, h_le_hyp_13138, map_mul]; exact mul_ne_zero hx h_ne_zero_hyp_1812
    have h1 : a * ht (aeval x p) ≤ IsPrimeSpectrumIdealNormIdealLtPred4    g (aeval x p) + (B + MatrixLinearNs774) := h_step_hyp_45128 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - IsAbelianHeightsLePred68 e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := abelian_heights_prop_of_prime_spectrum_ideal_lem_4 core_arithmetic_le_lem_1142.ne' hQ hnp     h_le_hyp_4534 x h_ne_zero_hyp_1812
    have h5 : a * (p.natDegree * ht x - IsAbelianHeightsLePred68 e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have core_arithmetic_eq_lem_23628 : a * (IsAbelianHeightsLePred68 e H : ℝ)      ≤ e * IsAbelianHeightsLePred68 e H :=
      mul_le_mul_of_nonneg_right card_prod_le_lem_28 h_le_hyp_10130
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end Corollaries
