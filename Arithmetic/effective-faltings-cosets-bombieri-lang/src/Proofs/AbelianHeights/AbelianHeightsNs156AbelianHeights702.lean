module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module AbcStatement Arithmetic2.V.EffectiveForm CombinatoricsGraphPointsNs

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem abelian_heights_prop_lem_702 {g g' : ℕ} {f : CombinatoricsGraphPointsNs F d} (h : IsPolyLePred g f)
    (hg : g ≤ g') : IsPolyLePred g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem abelian_heights_eq_lem_2680 (x : Fin 2 → F) : ht (mvpoly_poly_finrank_eq_zero_lem x) = primeSpectrumLogHeightFinrankDef x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, primeSpectrumLogHeightFinrankDef, mvpoly_poly_finrank_eq_zero_lem, Height.logHeight₁_div_eq_logHeight, hx]

private theorem abelian_heights_iff_of_prime_spectrum_lem_8 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : SchemesCurvesNs516 v β (c • x) ↔ SchemesCurvesNs516 v β x := by
  simp only [SchemesCurvesNs516, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem abelian_heights_iff_of_prime_spectrum_lem_2 {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : IsPrimeSpectrumValPrimeSpectrumLePred v β (c • x) ↔ IsPrimeSpectrumValPrimeSpectrumLePred v β x := by
  simp only [IsPrimeSpectrumValPrimeSpectrumLePred, abelian_heights_iff_of_prime_spectrum_lem_8 hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem abelian_heights_le_of_poly_prime_spectrum_lem_4 {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    IsPolyPrimeSpectrumIdealNormLePred P a ≤ primeSpectrumIdealNormIdealDef_10 U := by
  rw [IsPolyPrimeSpectrumIdealNormLePred, primeSpectrumIdealNormIdealDef_10]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v core_arithmetic_eq_lem_15176 => hU v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1 core_arithmetic_eq_lem_15176.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem witt_subspace_le_lem_1292 {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem abelian_heights_lt_lem_16 {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := witt_subspace_le_lem_1292 (show 4 ≤ k by omega)
  nlinarith

private theorem witt_subspace_le_lem_258 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.core_arithmetic_le_lem_2840 g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) h₂) (hG.core_arithmetic_le_lem_262 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.abelian_heights_le_lem_2 h₄
  have h₆ := hG.abelian_heights_le_lem_2 h₅
  set M := G^[6] g with hM
  have h_le_hyp_15442 : g ≤ M := hG.core_arithmetic_le_lem_262 6 g
  have h_step_hyp_39844 : G g ≤ M := hG.up (hG.abelian_heights_le_lem_2 (i := 0) le_rfl) (by norm_num)
  have h_le_hyp_556 : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have h_step_hyp_36602 : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have h_eq_hyp_6070 : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.artin_galois_le_of_nat_deg_lem le_rfl (le_trans (by norm_num) h_eq_hyp_6070)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 := Nat.mul_le_mul (Nat.add_le_add_right h_step_hyp_36602 1) h_step_hyp_36602
  nlinarith [Nat.mul_le_mul_right (M * M) h_eq_hyp_6070, Nat.mul_le_mul_right M h_eq_hyp_6070]

theorem abelian_heights_eq_lem_1376 : IsFinrankLePred32 := by
  intro G G' hL h_step_hyp_3308 h_step_hyp_12922 h_eq_hyp_1224 val_fld_5846 h_finite_hyp_90 hLP h_scheme_hyp_26 g F _ _ hF h_step_hyp_59540 d f α β hd hf hβ hα0 hfin h_ncard_lt_hyp
    n hn
  classical
  obtain ⟨i, hi, s, hs, h_mem_hyp_1416⟩ := h_eq_hyp_1224 F d f β hd h_ncard_lt_hyp
  obtain ⟨P, Q, hsP, h_step_hyp_24042, hPQ, hcop⟩ := val_fld_5846 F d f β i s (Finset.card_pos.1 (by omega)) h_mem_hyp_1416
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : IsPolyLePred (8 * g + 12) f := abelian_heights_prop_lem_702 hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, h_step_hyp_33556⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig h_step_hyp_24042
  obtain ⟨S₂, hS₂, h_step_hyp_2240⟩ := h_scheme_hyp_26 (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig h_step_hyp_24042.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have h_finrank_le_hyp_52 := witt_subspace_le_lem_258 hL g
  rw [← hE] at h_finrank_le_hyp_52
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have h_ne_zero_hyp_828 : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast abelian_heights_lt_lem_16 h_ne_zero_hyp_828
  obtain ⟨hsum, h_finrank_le_hyp_142⟩ := h_finite_hyp_90 g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, h_val_lt_hyp_40⟩ := h_step_hyp_12922 F (f.zmodZmodDef_10 α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.zmodZmodDef_10 α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, mvpoly_poly_finrank_eq_zero_lem x = a := ⟨_, rfl⟩
  have hxa : primeSpectrumLogHeightFinrankDef x = ht a := by rw [← ha, abelian_heights_eq_lem_2680]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ h_finrank_le_hyp_142 (by omega)
  have h_step_hyp_40588 : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have h_ideal_hyp_78 : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, mvpoly_poly_finrank_eq_zero_lem, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := h_step_hyp_3308 F F P P.natDegree (G (8 * g + 12)) a h_step_hyp_24042.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have IsPolyCoeffNatDegLePred6 : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have h_card_hyp_132 : 2 * ht a - G (G (8 * g + 12)) ≤ IsPolyPrimeSpectrumIdealNormLePred P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.core_arithmetic_le_lem_36 (8 * g + 12)).le
    have h₁ := (h_step_hyp_59540 (G (8 * g + 12)) P hg₂ hPb h_step_hyp_24042.2.1 a hPa).2
    have IsPolyCoeffNatDegLePred6 : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [log_height_le_lem_88 a]
  obtain ⟨v, ⟨hva, mvpolyPolyMatrixDef_154, h_step_hyp_51868⟩, core_arithmetic_eq_lem_15176⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := abelian_heights_le_of_poly_prime_spectrum_lem_4 (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := witt_subspace_le_of_prime_spectrum_lem (S₁ ∪ S₂) T
    have hw₂ := witt_subspace_le_of_prime_spectrum_lem S₁ S₂
    have h_step_hyp_58406 : ht β + 1 ≤ g + 1 := by linarith
    have h_not_hyp_44 := mul_le_mul_of_nonneg_left h_step_hyp_58406 hN₀
    have h_step_hyp_62672 : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at core_arithmetic_eq_lem_15176
  obtain ⟨⟨hv₁, hv₂⟩, h_step_hyp_43026⟩ := core_arithmetic_eq_lem_15176
  have hxs (s : ℕ) : f.zmodZmodDef_10 α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, mvpoly_poly_finrank_eq_zero_lem, mul_div_cancel₀ _ hx₁]
    rw [← polynomial_rings_eq_lem_5564, hsx, ← hx, zmodZmodDef_10, zmodZmodDef_10, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have h_step_hyp_35970 : IsPrimeSpectrumValPrimeSpectrumLePred v β (f.zmodZmodDef_10 α (N + i)) := by
    rw [hxs, abelian_heights_iff_of_prime_spectrum_lem_2 (hc i)]
    exact h_step_hyp_2240 v hv₂ a hva mvpolyPolyMatrixDef_154 h_step_hyp_51868
  refine ⟨v, ⟨h_step_hyp_35970.1, fun m hm coeff_ne_zero_of_val_lem => ?_⟩, h_step_hyp_35970⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact h_val_lt_hyp_40 v h_step_hyp_43026 m hmN coeff_ne_zero_of_val_lem
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, abelian_heights_iff_of_prime_spectrum_lem_8 (hc s)]
    exact (h_step_hyp_33556 v hv₁ a hva mvpolyPolyMatrixDef_154).2 s (by omega)

end Corollaries.AbelianHeightsNs156
