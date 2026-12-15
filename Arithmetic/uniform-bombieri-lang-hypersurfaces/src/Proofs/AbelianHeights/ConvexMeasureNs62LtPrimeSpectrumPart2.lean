module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum
public import Proofs.ComplexAnalytic.ConvexMeasureNs62HelpersMatrixLinearEq
public import Proofs.AbelianHeights.ConvexMeasureNs62HelpersDetZmodEq
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsLt

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma val_lt_of_prime_spectrum_lem_30 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < valPrimeSpectrumDef_6 v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [valPrimeSpectrumDef_6, h0] at h
  unfold valPrimeSpectrumDef_6 at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma abelian_heights_lt_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < valPrimeSpectrumDef_6 v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold valPrimeSpectrumDef_6
  omega

private lemma val_iff_lem_224 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : valPrimeSpectrumDef_6 v (-x) = valPrimeSpectrumDef_6 v x := by
  simp [valPrimeSpectrumDef_6, Valuation.map_neg]

private lemma val_le_lem_128 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem abelian_heights_prop_of_galois_prime_lem_14 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = discrMatrixDef (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = absZmodDef_24 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_card_le_hyp_96 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : IsMvpolyPolyInfPlaceExistsPred4 L M W p κ ζ) (h_le_hyp_6852 : jInv W = j 0) (γ₀ : SL(2, ℤ)) (h_step_hyp_15398 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_step_hyp_998 : ∀ c : ℕ, c = 0 ∨ c = 1728 → IsPrimeSpectrumZmodMemPred κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_step_hyp_3308 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef (τ 1)) ^ e * H z)
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_lt_hyp_894 : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w'') (h₂ : IsPrimeSpectrumIdealPrimeSpectrumEqPred w'' w) (g : ℝ)
    (hw : valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ 0 ≤ valPrimeSpectrumDef_6 w (j 0) ∧ 0 < g ∧ g ≤ valPrimeSpectrumDef_6 w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < valPrimeSpectrumDef_6 w (j 0 - c) → g ≤ valPrimeSpectrumDef_6 w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((primeSpectrumIdealPrimeSpectrumDef (F := M) w' * primeSpectrumIdealPrimeSpectrumDef (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ valPrimeSpectrumDef_6 w' ρ := by
  obtain ⟨h_le_hyp_9434, h_step_hyp_45992, hg, h_ne_zero_hyp_298, matrix_linear_mem_lem_2216, S, hS, matrix_linear_mem_lem_1702, h_step_hyp_8448⟩ := hw
  subst hκ'
  subst h_card_le_hyp_96
  set K := κ'.fieldRange with h_step_hyp_26958
  obtain ⟨v', schemes_curves_eq_lem_3492, hv'⟩ := abelian_heights_ne_zero_of_prime_spectrum_lem κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have h_step_hyp_31398 : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := primeSpectrumIdealPrimeSpectrumDef (F := L) w'' with h_step_hyp_16492
  set e₁ := primeSpectrumIdealPrimeSpectrumDef (F := M) w' with h_step_hyp_62202
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * valPrimeSpectrumDef_6 w x)) := by
    intro x hx
    have h := schemes_curves_eq_lem_3492 (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [abelian_heights_eq_of_prime_spectrum_lem_44 h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have h_step_hyp_43582 : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ valPrimeSpectrumDef_6 w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ valPrimeSpectrumDef_6 w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have h_step_hyp_42870 : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < valPrimeSpectrumDef_6 w x := by exact_mod_cast abelian_heights_lt_of_prime_spectrum_val_lem hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with h_step_hyp_16728
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have prop_fld_734 : ε ≤ 1 := by
    rw [h_step_hyp_16728, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have prop_fld_236 : discrMatrixDef (τ 0) ∈ K := h_step_hyp_31398 _ _ (hτ 0).1
  have hj₁ : discrMatrixDef (τ 1) ∈ K := h_step_hyp_31398 _ _ (hτ 1).1
  have h_step_hyp_19986 : ∀ k a, absZmodDef_24 k p a (τ 0) ∈ K := fun k a => h_step_hyp_31398 _ _ ((hτ 0).2.2.2 k a)
  have h_step_hyp_42484 : ∀ k a, absZmodDef_24 k p a (τ 1) ∈ K := fun k a => h_step_hyp_31398 _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : discrMatrixDef (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h1728 : discrMatrixDef (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have h_step_hyp_10114 : ∀ k a, a ≠ 0 → v' (⟨_, h_step_hyp_42484 k (S.mulVec a)⟩ - ⟨_, h_step_hyp_19986 k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact h_step_hyp_42870 _ (h_step_hyp_8448 k a ha)
  have h_eq_hyp_3334 : v' (⟨_, hj₁⟩ - ⟨_, prop_fld_236⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply h_step_hyp_43582
    rw [← neg_sub, val_iff_lem_224]
    exact hceil _ h_ne_zero_hyp_298
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < valPrimeSpectrumDef_6 w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have prop_fld_2202 : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (jInv W - c) < 1 := by
        rw [h_le_hyp_6852]
        exact val_lt_of_prime_spectrum_lem_30 hpos
      have h_step_hyp_31538 : v' (⟨_, prop_fld_236⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact h_step_hyp_43582 _ _ (hceil _ (matrix_linear_mem_lem_2216 _ prop_fld_2202 hpos))
      have h_step_hyp_41382 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, prop_fld_236⟩) + (⟨_, prop_fld_236⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le h_eq_hyp_3334 h_step_hyp_31538
      exact abelian_heights_prop_of_prime_spectrum_galois_lem_2 hp hζ hΔ P h₂ h_le_hyp_9434 hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c hc) hR ψ S hψ hS matrix_linear_mem_lem_1702 (τ 0) (τ 1) γ₀
        h_step_hyp_15398 prop_fld_236 hj₁ h0 h1728 h_step_hyp_19986 h_step_hyp_42484 h_step_hyp_10114 ε hε prop_fld_734 h_step_hyp_31538 h_step_hyp_41382 e hle H hH.continuousAt h_step_hyp_3308 hHK
    by_cases hc0 : 0 < valPrimeSpectrumDef_6 w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < valPrimeSpectrumDef_6 w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have h_ne_hyp_282 : valPrimeSpectrumDef_6 w (j 0) = 0 := le_antisymm hc0 h_step_hyp_45992
    have hu : v' ⟨_, prop_fld_236⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, h_ne_hyp_282]
      simp
    have hu' : v' (⟨_, prop_fld_236⟩ - 1728) = 1 := by
      have coeff_ne_zero_of_val_lem : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, prop_fld_236⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast val_le_lem_128 v' 1728
      · rw [hf, hvf _ coeff_ne_zero_of_val_lem, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (valPrimeSpectrumDef_6 w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1 := by
      have core_arithmetic_eq_lem_23628 : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ core_arithmetic_eq_lem_23628, h_le_hyp_9434]
      simp
    have hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ K := by
      have hle : matrixZmodPrimeDef p ≤ K.toSubring := by
        rw [matrixZmodPrimeDef, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have deriv_coeff_nat_deg_le_lem_6 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := complex_analytic_prop_of_matrix_det_lem_2 hp K v' hcyc h_step_hyp_16442 hR ψ S hψ hS matrix_linear_mem_lem_1702 (τ 0) (τ 1)
      prop_fld_236 hj₁ h0 h1728 hu hu' h_step_hyp_19986 h_step_hyp_42484 (h_step_hyp_10114 0) ε hε prop_fld_734 h_eq_hyp_3334 e hle H hH.continuousAt h_step_hyp_3308 hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε prop_fld_734 ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have h_step_hyp_22572 : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [h_step_hyp_22572, hv' ρ h_lt_hyp_894, h_step_hyp_16728, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have h_lt_hyp_1188 : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have matrix_linear_eq_lem_5150 : -(valPrimeSpectrumDef_6 w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ h_lt_hyp_1188] at matrix_linear_eq_lem_5150
  push_cast
  nlinarith

end Corollaries.ConvexMeasureNs62
