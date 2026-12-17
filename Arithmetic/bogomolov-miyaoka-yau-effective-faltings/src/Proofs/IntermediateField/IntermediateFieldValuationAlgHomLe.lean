import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical

namespace AuxNs3953

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem alg_hom_le_of_valuation_nnreal_lem {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : AuxNs1608 b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [aux_lem_474 V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem alg_hom_lem_127 [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : AuxNs1608 b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ AuxNs4727.aux_decl_53 (aux_sym_347 K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : AuxNs4727.aux_decl_53 (aux_sym_347 K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [aux_sym_347, AuxNs4727.finset_eq_lem_95 hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := alg_hom_le_of_valuation_nnreal_lem (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have aux_sym_9449 : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, aux_sym_9449, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := alg_hom_le_of_valuation_nnreal_lem          (K := K) hb aux_sym_9449 (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem le_of_nnreal_lem {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -aux_sym_6360 C + q * aux_sym_6360 T + aux_sym_6360 A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have aux_sym_4786 : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [aux_sym_6360] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem aux_lem_3385 (aux_sym_3262 : AuxStruct222) (hL : AuxNs311 L t) [IsAlgClosed K] : aux_sym_7037 L Ω (aux_sym_347 K t) := by
  refine AuxNs4727.aux_iff_lem_1130.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((aux_sym_3262.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, h_step_31128, hτ, hf⟩ := alg_hom_lem_127 (t := t) hb
  have h1 := alg_hom_le_of_valuation_nnreal_lem (K := K) hb h_step_31128 (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem aux_lem_22955 (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) (hL : AuxNs311 L t) [IsAlgClosed K] (N : AuxNs190 K) (c : aux_sym_3292 L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : AuxNs46 fun b => -aux_sym_6360 (b.1 (c b)))
    (hN : ∀ b V, AuxNs1608 b.1 V → ∀ u, AuxStruct27 N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < aux_sym_181 fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b))) : aux_sym_7037 L Ω (N - q • aux_sym_347 K t) := by
  obtain ⟨hT, hTm, -⟩ := aux_sym_3262.fld_1828 L Ω t hL
  have aux_sym_6281 := k.aux_sym_5298 hL
  have h_step_5398 : AuxNs46 fun b : aux_sym_3292 L t => (q : ℝ) * aux_sym_6360 (max 1 (b.1 t)) :=
    AuxNs46.map₂ aux_sym_6281.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : AuxNs46 fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b)) + (q : ℝ) * aux_sym_6360 (max 1 (b.1 t)) :=
    AuxNs46.map₂ aux_sym_6281.both (· + ·) (by simp) hs h_step_5398
  have hm : aux_sym_181 (fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b)) + (q : ℝ) * aux_sym_6360 (max 1 (b.1 t))) =
      (aux_sym_181 fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b))) - q := by
    have h1 : aux_sym_181 (fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b)) + (q : ℝ) * aux_sym_6360 (max 1 (b.1 t))) =
        (aux_sym_181 fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b))) + aux_sym_181 fun b : aux_sym_3292 L t => (q : ℝ) * aux_sym_6360 (max 1 (b.1 t)) :=
      aux_sym_6281.fld_1035.add _ _ hs h_step_5398
    have h2 : (aux_sym_181 fun b : aux_sym_3292 L t => (q : ℝ) * aux_sym_6360 (max 1 (b.1 t))) =
        (q : ℝ) * aux_sym_181 fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t)) :=
      aux_sym_6281.fld_1035.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := aux_sym_3262.aux_sym_4787 L Ω t hL _ hψ (by rw [hm]; linarith)
  refine AuxNs4727.aux_iff_lem_1130.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((aux_sym_3262.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • aux_sym_347 K t) + (q.num.toNat : ℚ) • aux_sym_347 K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • aux_sym_347 K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have aux_sym_2965 := congrArg (fun D => AuxNs4727.aux_decl_53 D V) hD
  simp only [AuxNs4727.aux_lem_32305, AuxNs4727.aux_eq_lem_6359] at aux_sym_2965
  obtain ⟨τ, h_step_31128, hτ, hf⟩ := alg_hom_lem_127 (t := t) hb
  obtain ⟨u, hu0, hu⟩ := AuxNs4727.aux_ne_zero_lem_979 N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ AuxNs4727.aux_decl_53 N V := by
    rw [← hu, aux_lem_474 V hu0]
    exact hN b V hb u (AuxNs4727.aux_iff_lem_112.2 hu)
  have h_step_38824 : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    le_of_nnreal_lem (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have aux_sym_6589 := alg_hom_le_of_valuation_nnreal_lem (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, h_step_31128]) (by simpa only [map_mul, map_pow, hτ] using h_step_38824)
  simp only [map_mul, map_pow, ← hf] at aux_sym_6589
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * AuxNs4727.aux_decl_53 (aux_sym_347 K t) V ^ q.num.toNat ≤
      AuxNs4727.aux_decl_53 (N - q • aux_sym_347 K t) V ^ q.den * AuxNs4727.aux_decl_53 (aux_sym_347 K t) V ^ q.num.toNat := by
    rw [aux_sym_2965]
    exact aux_sym_6589.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← AuxNs4727.aux_iff_lem_3 q.den_nz]
  have hX := pow_ne_zero q.num.toNat (AuxNs4727.aux_ne_zero_lem_924 (aux_sym_347 K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (AuxNs4727.aux_decl_53 (aux_sym_347 K t) V ^ q.num.toNat)⁻¹

end AuxNs3953

theorem aux_sym_10881 : auxDef_11309 := by
  intro k aux_sym_3262 _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (aux_sym_347 K t) := hH _ (AuxNs3953.aux_lem_3385 aux_sym_3262 hL)
  have key : ∀ q : ℚ, (q : ℝ) < (aux_sym_181 fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b))) → (q : ℝ) * B H (aux_sym_347 K t) ≤ B H N := by
    intro q hq
    have := hH _ (AuxNs3953.aux_lem_22955 k aux_sym_3262 hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (aux_sym_181 fun b : aux_sym_3292 L t => -aux_sym_6360 (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end aux_sym_5167.AuxNs6225.AuxNs18
