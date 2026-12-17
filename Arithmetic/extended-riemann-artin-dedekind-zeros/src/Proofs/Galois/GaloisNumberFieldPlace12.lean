import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceComplex6
import Proofs.NumberField.NumberFieldPlaceIdeal16
import Proofs.NumberField.NumberFieldPlaceComplex5
import Proofs.NumberField.NumberFieldPlaceIdeal10
import Proofs.NumberField.NumberFieldPlaceIdealEq21
import Proofs.Galois.GaloisNumberFieldPlaceLt5
import Proofs.Galois.GaloisNumberFieldPlace18
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceEq36
import Proofs.Galois.GaloisNumberFieldPlace37
import Proofs.NumberField.NumberFieldPlaceFinrankLe96

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def numberFieldComplexLogDef {F : Type} [Field F] [NumberField F] (c : aux_sym_851 F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.aux_sym_184 n / (Real.log n : ℂ) else 0

private lemma complex_norm_le_lem_130 (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have aux_sym_5417 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le aux_sym_5417),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 aux_sym_5417

private lemma of_complex_norm_lem_32 {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma of_number_field_complex_lem_2 {F : Type} [Field F] [NumberField F] (c : aux_sym_851 F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (numberFieldComplexLogDef c T) s := by
  refine of_complex_norm_lem_32 (c.aux_sym_3772 hs) (Real.log 2)⁻¹ fun n => ?_
  unfold numberFieldComplexLogDef
  split_ifs
  · exact complex_norm_le_lem_130 _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma of_ideal_lem_39 {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have aux_sym_8036 : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self aux_sym_8036, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, h_step_25680⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at h_step_25680
  exact hprime.mem_of_pow_mem _ h_step_25680

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem of_number_field_ideal_lem_5 (hr : galoisNumberFieldPlaceDef) (hhk : numberFieldComplexDerivDef_4)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : aux_sym_851 K) (c' : aux_sym_851 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : numberFieldComplexDerivDef_2 c' M) : numberFieldComplexDerivDef_2 c M := by
  classical
  choose d h_step_19315 hd using fun χ : Gal(K'/K) →* ℂˣ => aux_lem_32909 c (AuxNs4586.aux_sym_857 hr χ)
  obtain ⟨R, hR⟩ := AuxNs3766.AuxNs5869.aux_lem_20938 (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have h_step_18917 : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → AuxNs3766.idealDef_114 K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp h_step_5122
    obtain ⟨ℓ, hℓ, hmem⟩ := of_ideal_lem_39 p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, h_step_5122⟩, hℓ⟩, hmem⟩
  obtain ⟨A', h_step_20348, h_step_17786, h_step_14621⟩ := complex_deriv_ne_zero_of_prime_lem c' T h_step_18917
  choose A aux_sym_1012 h_step_37854 h_step_10671 using fun χ : Gal(K'/K) →* ℂˣ => complex_deriv_ne_zero_of_prime_lem (d χ) T h_step_18917
  obtain ⟨f', -, h_step_14656⟩ := complex_deriv_lem_106 hhk c'
  choose F h_step_55963 h_step_46593 using fun χ : Gal(K'/K) →* ℂˣ => complex_deriv_lem_106 hhk (d χ)
  obtain ⟨f, E, g, -, h_step_24047, hgd, hfe, h_step_4308, hfg⟩ := h
  have hsum : numberFieldComplexLogDef c' T = ∑ χ ∈ AuxNs4586.aux_decl_572 K K', numberFieldComplexLogDef (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold numberFieldComplexLogDef
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, sum_eq_of_ideal_complex_lem hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := card_eq_of_ideal_complex_lem hr hhk hab c c' hc' d hd
  have h_step_2030 : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ AuxNs4586.aux_decl_572 K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ AuxNs4586.aux_decl_572 K K', A χ s * F χ s =
        (if (d χ).aux_sym_72 then s - 1 else 1) * exp (LSeries (numberFieldComplexLogDef (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).complexCoeffDef s = exp (LSeries (numberFieldComplexLogDef (d χ) T) s) := h_step_10671 χ s hs
      rw [h_step_46593 χ s hs, ← e]
      ring
    have e' : A' s * c'.complexCoeffDef s = exp (LSeries (numberFieldComplexLogDef c' T) s) := h_step_14621 s hs
    have hL : ∑ χ ∈ AuxNs4586.aux_decl_572 K K', LSeries (numberFieldComplexLogDef (d χ) T) s =
        LSeries (numberFieldComplexLogDef c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => of_number_field_complex_lem_2 (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      h_step_14656 s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have h_step_14645 : (1 : Gal(K'/K) →* ℂˣ) ∈ AuxNs4586.aux_decl_572 K K' := by simp [AuxNs4586.aux_decl_572]
  have h_step_43093 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have aux_sym_6589 := AuxNs4586.aux_eq_lem_5838 (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (AuxNs4586.aux_sym_857 hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from aux_sym_6589, mul_one]
  refine of_number_field_ideal_lem_7 hhk ⊤ top_ne_bot h_step_43093 ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ s) * (∏ χ ∈ (AuxNs4586.aux_decl_572 K K').erase 1, F χ s) * g s,
    h_step_55963 1, h_step_20348.mul h_step_24047, ?_, h_step_46593 1, fun s hs => mul_ne_zero (h_step_17786 s hs) (h_step_4308 s hs), ?_⟩
  · have h_step_13420 : Differentiable ℂ (∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ) :=
      Differentiable.finsetProd fun χ _ => aux_sym_1012 χ
    have h_step_50015 : Differentiable ℂ (∏ χ ∈ (AuxNs4586.aux_decl_572 K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => h_step_55963 χ
    rw [Finset.prod_fn] at h_step_13420 h_step_50015
    exact (h_step_13420.mul h_step_50015).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [h_step_14656 s hs, hfe s hs]
    have aux_sym_8200 := h_step_2030 s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) h_step_14645, hff] at aux_sym_8200
    calc F 1 s * ((∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ s) *
          (∏ χ ∈ (AuxNs4586.aux_decl_572 K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ s) *
          (F 1 s * ∏ χ ∈ (AuxNs4586.aux_decl_572 K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [aux_sym_8200]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end AuxNs288.AuxNs3937
