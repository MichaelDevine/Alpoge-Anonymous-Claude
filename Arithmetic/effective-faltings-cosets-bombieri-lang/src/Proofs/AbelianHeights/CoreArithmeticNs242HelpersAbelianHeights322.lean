module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrumPart2
import Proofs.WittSubspace.CorollariesIdealEqPrime
import Proofs.ArtinGalois.CorollariesHelpersIdealNormIdeal

@[expose] public section

namespace CoreArithmeticNs242

open AbcStatement Corollaries Polynomial
open NumberField IsDedekindDomain Module

def abelianHeightsDef_322 (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def abelianHeightsDef_816 (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma abelian_heights_eq_lem_1100 (c : ℕ → ℕ) (d : ℕ) :
    abelianHeightsDef_322 c d = 37 * abelianHeightsDef_816 (abelianHeightsDef_816 (abelianHeightsDef_816 c)) d + 1 := rfl

private lemma abelian_heights_le_lem_878 {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    abelianHeightsDef_816 b n ≤ abelianHeightsDef_816 b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem abelian_heights_le_lem_660 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    abelianHeightsDef_322 c d ≤ abelianHeightsDef_322 c' d := by
  rw [abelian_heights_eq_lem_1100, abelian_heights_eq_lem_1100]
  have h3 := abelian_heights_le_lem_878 (abelian_heights_le_lem_878 (abelian_heights_le_lem_878 h)) d
  omega

private lemma computable_prop_lem_146 {b : ℕ → ℕ} (hb : Computable b) :
    Computable (abelianHeightsDef_816 b) := by
  have matrix_linear_le_lem_250 : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (matrix_linear_le_lem_250.comp hb (hb.comp h2))
    (matrix_linear_le_lem_250.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (matrix_linear_le_lem_250.comp Computable.id (Computable.const 1))))

theorem computable_prop_lem_48 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (abelianHeightsDef_322 c) := by
  have h := computable_prop_lem_146 (computable_prop_lem_146 (computable_prop_lem_146 hc))
  have e : abelianHeightsDef_322 c = fun d => 37 * abelianHeightsDef_816 (abelianHeightsDef_816 (abelianHeightsDef_816 c)) d + 1 :=
    funext (abelian_heights_eq_lem_1100 c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma val_le_of_prime_spectrum_lem_26 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma abelian_heights_prop_of_prime_spectrum_lem_26 {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : WittSubspaceNs1100 S x) (he : IsIntegral ℤ e) : WittSubspaceNs1100 S (x - e) := fun v core_arithmetic_eq_lem_15176 =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v core_arithmetic_eq_lem_15176) (val_le_of_prime_spectrum_lem_26 v he))

private lemma discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma val_le_of_prime_spectrum_lem {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma abelian_heights_prop_of_prime_spectrum_val_lem_6 {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    AbelianHeightsNs528 T 2 z₁ := by
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v core_arithmetic_eq_lem_15176
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', h_eq_hyp_9622⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 h_eq_hyp_9622]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def PrimeSpectrumDiscrFinrankStruct (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → WittSubspaceNs1100 T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + primeSpectrumIdealNormIdealDef_10 T + ∑ i, ht (k i))

private lemma abelian_heights_exists_lem_184 {c : ℕ → ℕ} (hS : IsCoreArithmeticEqPred1566 c) (n : ℕ) :
    PrimeSpectrumDiscrFinrankStruct 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have schemes_curves_mem_lem_272 : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, schemes_curves_mem_lem_272 i, one_mul]
  have h_mem_hyp_3552 : ∀ i, WittSubspaceNs1100 T (β i) := fun i =>
    WittSubspaceNs1100.abs_eq_lem_22 two_pos (by rw [hβ i]; exact abelian_heights_prop_of_prime_spectrum_lem_26 hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (h_mem_hyp_3552 0) (h_mem_hyp_3552 1) (h_mem_hyp_3552 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := discr_abs_le_lem_22 K
  have hT := prime_spectrum_log_le_lem_4 T
  have matrix_linear_eq_zero_lem_1192 : ∀ i, 0 ≤ ht (e i) := fun i => log_height_le_lem_88 _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        primeSpectrumIdealNormIdealDef_10 T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma abelian_heights_exists_lem_116 {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, PrimeSpectrumDiscrFinrankStruct j n (b n)) (n : ℕ) :
    PrimeSpectrumDiscrFinrankStruct (j + 1) n (abelianHeightsDef_816 b n) := by
  have hD := artin_galois_eq_lem_9402
  have hcast : (abelianHeightsDef_816 b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [abelianHeightsDef_816]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have h_ne_zero_hyp_1494 := discr_abs_le_lem_22 K
  have hT := prime_spectrum_log_le_lem_4 T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  by_cases core_arithmetic_eq_lem_7230 : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (core_arithmetic_eq_lem_7230 i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + primeSpectrumIdealNormIdealDef_10 T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨i₀, hi₀⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨L, _, _, _, ρ, hρ, hadj, IsPolyCoeffNatDegLePred6⟩ :=
    FinrankNatDegNatDegStruct (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at IsPolyCoeffNatDegLePred6
  have h_le_hyp_5268 : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have prop_fld_1452 : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, h_le_hyp_5268]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have h_card_le_hyp_198 : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have h_inj_hyp_128 : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : WittSubspaceNs1100 (primeSpectrumPrimeSpectrumDef_6 L T) (algebraMap K L x) := hx.abelian_heights_prop_of_prime_spectrum_lem
  have h_mem_hyp_3310 := prime_spectrum_log_le_lem_4 (primeSpectrumPrimeSpectrumDef_6 L T)
  have hDL := discr_abs_le_lem_22 L
  have h_exp_le_hyp_114 : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [witt_subspace_eq_lem_1570]
  have h_sum_hyp_134 : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, log_height_log_eq_zero_lem_2]
      exact log_height_le_lem_88 _
    · simp only [k', Function.update_of_ne hi, witt_subspace_eq_lem_1570, le_refl]
  have h_sum_le_hyp_62 : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 (primeSpectrumPrimeSpectrumDef_6 L T) + ∑ i, ht (k' i)) := by
    have h_step_hyp_30772 : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        primeSpectrumIdealNormIdealDef_10 (primeSpectrumPrimeSpectrumDef_6 L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [prop_fld_1452, hm, mul_one]) (primeSpectrumPrimeSpectrumDef_6 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe h_inj_hyp_128 hx' hk' h_card_le_hyp_198).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_30772
    · refine (h₂ L (by rw [prop_fld_1452, hm, mul_comm]) (primeSpectrumPrimeSpectrumDef_6 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe h_inj_hyp_128 hx' hk' h_card_le_hyp_198).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_30772
  have h_step_hyp_11380 : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := finrank_ne_zero_lem_20 ρ 2
    rw [h_le_hyp_5268, witt_subspace_eq_lem_1570] at h2
    have := log_height_le_lem_88 ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => log_height_le_lem_88 _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have h_lt_hyp_894 := log_height_le_lem_88 ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg core_arithmetic_le_lem_1142 h_lt_hyp_894, mul_nonneg (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142) h_lt_hyp_894]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [witt_subspace_eq_lem_1570, h_exp_le_hyp_114] at hL
  have h_eq_hyp_4854 := abelian_heights_le_of_prime_spectrum_lem_12 (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + primeSpectrumIdealNormIdealDef_10 T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have h_dvd_hyp_98 : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have h_eq_hyp_8048 : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have h_step_hyp_30772 : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 (primeSpectrumPrimeSpectrumDef_6 L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left h_step_hyp_30772 (by linarith)
    _ = _ := by ring


theorem abelian_heights_prop_lem_574 {c : ℕ → ℕ} (hc : IsCoreArithmeticEqPred1566 c) :
    IsCoreArithmeticEqPred1710 (abelianHeightsDef_322 c) := by
  intro d
  have hR := witt_subspace_eq_lem_1264
  have h_le_hyp_13352 : PrimeSpectrumDiscrFinrankStruct 3 d (abelianHeightsDef_816 (abelianHeightsDef_816 (abelianHeightsDef_816 c)) d) :=
    abelian_heights_exists_lem_116 (abelian_heights_exists_lem_116 (abelian_heights_exists_lem_116 (abelian_heights_exists_lem_184 hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ PrimeSpectrumDiscrFinrankStruct 3 d c' ∧
      ((abelianHeightsDef_322 c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, h_le_hyp_13352, by rw [abelian_heights_eq_lem_1100]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ h_le_hyp_8948 h12 h13 h23 hx hy heq
  have hD0 := discr_abs_le_lem_22 F
  have hS0 := prime_spectrum_log_le_lem_4 S
  have ha0 := log_height_le_lem_88 a
  have h_le_hyp_7030 := log_height_le_lem_88 e₁
  have h_eq_hyp_3684 := log_height_le_lem_88 e₂
  have h_eq_hyp_8236 := log_height_le_lem_88 e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S with hB
  have hB1 : 1 ≤ B := by linarith
  have h_eq_hyp_5226 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ primeSpectrumFinPlaceValDef a ∪ primeSpectrumFinPlaceValDef (e₁ - e₂) ∪ primeSpectrumFinPlaceValDef (e₁ - e₃) ∪
    primeSpectrumFinPlaceValDef (e₂ - e₃) with h_step_hyp_60652
  have hy0 : y ≠ 0 := by
    have coeff_ne_zero_of_val_lem : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact coeff_ne_zero_of_val_lem (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v core_arithmetic_eq_lem_15176
    simp only [h_step_hyp_60652, Finset.mem_union, not_or] at core_arithmetic_eq_lem_15176
    obtain ⟨⟨⟨⟨h_mem_hyp_2832, hva⟩, h_val_hyp_180⟩, h_step_hyp_52818⟩, h_step_hyp_23998⟩ := core_arithmetic_eq_lem_15176
    exact ⟨not_not.mp ((val_iff_of_prime_spectrum_lem_14 ha).not.mp hva), abelian_heights_prop_of_prime_spectrum_lem_26 hx he₁ v h_mem_hyp_2832,
      abelian_heights_prop_of_prime_spectrum_lem_26 hx he₂ v h_mem_hyp_2832, abelian_heights_prop_of_prime_spectrum_lem_26 hx h_le_hyp_8948 v h_mem_hyp_2832,
      not_not.mp ((val_iff_of_prime_spectrum_lem_14 (sub_ne_zero.mpr h12)).not.mp h_val_hyp_180),
      not_not.mp ((val_iff_of_prime_spectrum_lem_14 (sub_ne_zero.mpr h13)).not.mp h_step_hyp_52818),
      not_not.mp ((val_iff_of_prime_spectrum_lem_14 (sub_ne_zero.mpr h23)).not.mp h_step_hyp_23998)⟩
  have h_step_hyp_49032 : AbelianHeightsNs528 T 2 (x - e₁) := abelian_heights_prop_of_prime_spectrum_val_lem_6 hy0 heq fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨hva, h1, h2, h3, polynomial_rings_eq_lem_5398, h_step_hyp_6212, -⟩ := hloc v core_arithmetic_eq_lem_15176
    exact ⟨hva, h1, h2, h3, fun hl => ⟨val_le_of_prime_spectrum_lem polynomial_rings_eq_lem_5398 hl, val_le_of_prime_spectrum_lem h_step_hyp_6212 hl⟩⟩
  have h_step_hyp_47492 : AbelianHeightsNs528 T 2 (x - e₂) :=
    abelian_heights_prop_of_prime_spectrum_val_lem_6 (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v core_arithmetic_eq_lem_15176 => by
        obtain ⟨hva, h1, h2, h3, polynomial_rings_eq_lem_5398, -, h_step_hyp_27486⟩ := hloc v core_arithmetic_eq_lem_15176
        rw [Valuation.map_sub_swap] at polynomial_rings_eq_lem_5398
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨val_le_of_prime_spectrum_lem polynomial_rings_eq_lem_5398 hl, val_le_of_prime_spectrum_lem h_step_hyp_27486 hl⟩⟩
  have h_step_hyp_10480 : AbelianHeightsNs528 T 2 (x - e₃) :=
    abelian_heights_prop_of_prime_spectrum_val_lem_6 (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v core_arithmetic_eq_lem_15176 => by
        obtain ⟨hva, h1, h2, h3, -, h_step_hyp_6212, h_step_hyp_27486⟩ := hloc v core_arithmetic_eq_lem_15176
        rw [Valuation.map_sub_swap] at h_step_hyp_6212 h_step_hyp_27486
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨val_le_of_prime_spectrum_lem h_step_hyp_6212 hl, val_le_of_prime_spectrum_lem h_step_hyp_27486 hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, h_step_hyp_44122⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) h_step_hyp_49032
  obtain ⟨k₂, β₂, -, hk₂, -, h_step_hyp_33978⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) h_step_hyp_47492
  obtain ⟨k₃, β₃, -, hk₃, -, h_step_hyp_32016⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) h_step_hyp_10480
  norm_num at h_step_hyp_44122 h_step_hyp_33978 h_step_hyp_32016
  have h_step_hyp_16180 : WittSubspaceNs1100 T x := fun v core_arithmetic_eq_lem_15176 => hx v fun h => core_arithmetic_eq_lem_15176 (by simp [h_step_hyp_60652, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj h_step_hyp_16180
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : primeSpectrumIdealNormIdealDef_10 T ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := witt_subspace_le_of_prime_spectrum_lem (S ∪ primeSpectrumFinPlaceValDef a ∪ primeSpectrumFinPlaceValDef (e₁ - e₂) ∪
      primeSpectrumFinPlaceValDef (e₁ - e₃)) (primeSpectrumFinPlaceValDef (e₂ - e₃))
    have core_arithmetic_eq_lem_20322 := witt_subspace_le_of_prime_spectrum_lem (S ∪ primeSpectrumFinPlaceValDef a ∪ primeSpectrumFinPlaceValDef (e₁ - e₂))
      (primeSpectrumFinPlaceValDef (e₁ - e₃))
    have wittMvpolyPolyDef_84 := witt_subspace_le_of_prime_spectrum_lem (S ∪ primeSpectrumFinPlaceValDef a) (primeSpectrumFinPlaceValDef (e₁ - e₂))
    have u4 := witt_subspace_le_of_prime_spectrum_lem S (primeSpectrumFinPlaceValDef a)
    have p1 := abs_le_lem_1994 a
    have p2 := abs_le_lem_1994 (e₁ - e₂)
    have core_arithmetic_ne_zero_lem_70 := abs_le_lem_1994 (e₁ - e₃)
    have matrix_linear_le_lem_512 := abs_le_lem_1994 (e₂ - e₃)
    linarith
  have h_step_hyp_24906 := abelian_heights_le_lem_870 e₁ e₂
  have h_eq_hyp_7880 := abelian_heights_le_lem_870 e₁ e₃
  have h_step_hyp_47954 := abelian_heights_le_lem_870 e₂ e₃
  have h_log_eq_hyp_6 := Real.log_two_lt_d9
  have h_log_abs_hyp_14 : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have val_fld_2864 := prime_spectrum_log_le_lem_4 T
  have h_step_hyp_57196 : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left h_step_hyp_57196 hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end CoreArithmeticNs242
