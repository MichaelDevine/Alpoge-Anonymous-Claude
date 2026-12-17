module
public import Proofs.NumberField.NumberFieldPolyAlgHomLe3
public import Proofs.NumberField.NumberFieldPolyFinsetIff
public import Proofs.NumberField.NumberFieldValuationPolyLt2
public import Proofs.NumberField.NumberFieldPolyFinrank23

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_9121 (e H : ℕ) : ℕ :=
  e * auxDef_8158 e (e * H) + e * auxDef_8158 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem aux_le_lem_7988 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    auxDef_9121 e H ≤ auxDef_9121 e' H' := by
  unfold auxDef_9121
  gcongr
  all_goals first
    | exact aux_le_lem_6039 he (Nat.mul_le_mul he hH)
    | exact aux_le_lem_6039 he hH
    | omega

theorem computable_lem_232 : Primrec₂ auxDef_9121 := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => auxDef_8158 q.1 (q.1 * q.2) :=
    computable_lem_630.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => auxDef_8158 q.1 q.2 :=
    computable_lem_630.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (aux_sym_5406.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma le_of_number_field_lem_43 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ logSumDef_13 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma log_aeval_le_of_number_field_lem {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (h_step_16473 : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    logSumDef_13 g (aeval x p) ≤ logSumDef_13 G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((aux_lt_lem_1133 x).union (aux_lt_lem_1294 hG)).subset fun _ aux_sym_6589 => aux_sym_6589
  have key := ideal_log_le_lem_16
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (aux_mem_lem_1653 hn) (by
      intro v aux_sym_6589
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
      · exact absurd (hnp F x v hR hx') (not_le.mpr aux_sym_6589)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le aux_sym_6589 (h_step_16473 F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := aux_lem_15231 F n hn
  unfold logSumDef_13
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma poly_coeff_le_lem_42 {P : ℚ[X]} {e H : ℕ} (h : AuxNs1823 P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, h_step_44395, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma aeval_le_of_number_field_poly_lem_2 {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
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

private lemma number_field_poly_le_lem_2 {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : AuxNs1823 P e M)
    (hG : AuxNs1823 G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := poly_coeff_le_lem_42 hP
  obtain ⟨g, hg, -⟩ := poly_coeff_le_lem_42 (hG.pow N)
  have aux_sym_706 : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have aux_sym_7077 : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have aux_sym_1930 : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 aux_sym_706)
  have aux_sym_875 : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← aux_sym_7077]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ aux_sym_875.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), aux_sym_1930, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 aux_sym_706
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast aux_sym_1930.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, aux_sym_875]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (aeval_le_of_number_field_poly_lem_2 Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem of_number_field_poly_lem {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (h_step_47354 : g.comp p = derivative p * G) (h_step_41509 : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : AuxNs1823 p e H)
    (hg : AuxNs1823 g e H) (h_step_22058 : AuxNs1823 G e H) {ε aux_sym_2711 : ℝ} (hε0 : 0 < ε) (h_step_21196 : 0 ≤ aux_sym_2711)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (h_step_39849 : numberFieldDef_225 F g (ε / p.natDegree) (B + aux_sym_2711)) : numberFieldDef_225 F G ε (B + (aux_sym_2711 + auxDef_9121 e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have h_step_6656 : 1 ≤ H := by
    obtain ⟨z, hz, h_step_2415⟩ := hp.2 p.natDegree
    have h_step_18726 : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← h_step_2415]; simp))
    exact_mod_cast (Int.one_le_abs h_step_18726).trans hz
  have h_step_18965 : g.comp p ≠ 0 := by rw [h_step_47354]; exact mul_ne_zero hp' h_step_41509
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, aux_sym_1930, h_step_40366, hQ, h_step_16473⟩ := number_field_poly_le_lem_2 h_step_18965 (hg.comp hp) h_step_22058 hN
  rw [← hM] at h_step_40366
  have h_step_46686 : AuxNs2898 (1 : ℚ[X]) e H := AuxNs1823.of_poly_lem_202 ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ h_step_6656
  have hc := fun x : F => poly_aeval_le_of_number_field_lem_2 isCoprime_one_right (hp.of_poly_lem_202 h_step_6656) h_step_46686 F x
  have h_step_53716 := le_of_number_field_poly_lem_4 hp'
    (hp.aux_lem_224.of_poly_lem_202 (by simpa using Nat.mul_le_mul (hp1.trans hp.1) h_step_6656)) F
  have hK : ((auxDef_9121 e H : ℕ) : ℝ) =
      e * (auxDef_8158 e (e * H) : ℝ) + e * (auxDef_8158 e H : ℝ) + M + 1 := by
    rw [hM]; unfold auxDef_9121; push_cast; ring
  have h_step_36071 : (0 : ℝ) ≤ auxDef_8158 e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_step_12408 : 0 ≤ e * (auxDef_8158 e H : ℝ) ∧ 0 ≤ e * (auxDef_8158 e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 h_step_36071, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have aux_sym_5417 : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast aux_sym_1930),
      (by exact_mod_cast h_step_40366 : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := poly_coeff_le_lem_42 hp
    exact hP ▸ aeval_le_of_number_field_poly_lem_2 P v hx
  have h_step_5335 : (G.natDegree : ℝ) ≤ e := by exact_mod_cast h_step_22058.1
  have h_step_49383 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have aux_sym_1276 : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree h_step_47354
    rw [natDegree_comp, natDegree_mul hp' h_step_41509, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with h_step_6211
  have aux_sym_8921 : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) aux_sym_1276
    push_cast at h
    rw [h_step_6211]; field_simp; linarith
  have aux_sym_7119 : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x h_step_48548
  have htx := aux_sym_6339 x
  have htc := le_of_number_field_lem_43 G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (auxDef_8158 e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (auxDef_8158 e (e * H) : ℝ) := mul_le_mul h_step_5335 (h_step_53716    x hx) htx he0
    linarith
  rw [aux_sym_8921]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, h_step_47354, map_mul]; exact mul_ne_zero hx h_step_48548
    have h1 : a * ht (aeval x p) ≤ logSumDef_13    g (aeval x p) + (B + aux_sym_2711) := h_step_39849 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - auxDef_8158 e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := log_aeval_le_of_number_field_lem aux_sym_1930.ne' hQ hnp     h_step_16473 x h_step_48548
    have h5 : a * (p.natDegree * ht x - auxDef_8158 e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have aux_sym_10106 : a * (auxDef_8158 e H : ℝ)      ≤ e * auxDef_8158 e H :=
      mul_le_mul_of_nonneg_right aux_sym_7119 h_step_36071
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end AuxNs3019
