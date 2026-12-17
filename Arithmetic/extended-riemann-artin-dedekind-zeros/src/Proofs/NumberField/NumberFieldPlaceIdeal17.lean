import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceIdealEq24
import Proofs.NumberField.NumberFieldPlaceIdeal10
import Proofs.NumberField.NumberFieldPlaceComplex5

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem of_ideal_lem_21 (hhk : numberFieldComplexDerivDef_4) (c d : aux_sym_851 K) (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    (hc : c.aux_sym_72) : d.aux_sym_72 := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with h_step_53689
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have aux_sym_6804 : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.aux_sym_10837
  have aux_sym_1515 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v aux_sym_6589
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, aux_sym_6804⟩
      exact aux_sym_6589 _ hmem (Nat.minFac_dvd _)
    have hna : ¬ a ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_left.trans hle)
    have hnm : ¬ c.modulus ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_right.trans hle)
    have hcop : IsCoprime v.asIdeal c.modulus :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hnm (le_sup_right.trans e.ge)))
    rw [← h v.asIdeal hmax hna]
    exact hc v.asIdeal v.ne_bot hcop
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → d.aux_sym_184 n = (aux_sym_851.aux_sym_62 K).aux_sym_184 n := by
    intro n hn
    unfold aux_sym_851.aux_sym_184
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    by_cases h_step_10227 : Ideal.absNorm v.asIdeal ^ k = n
    · have aux_sym_6640 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have aux_sym_6589 : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← h_step_10227]; exact dvd_pow hdvd (by omega))
      rw [if_pos h_step_10227, if_pos h_step_10227, aux_sym_1515 v aux_sym_6589]
      rfl
    · rw [if_neg h_step_10227, if_neg h_step_10227]
  obtain ⟨aux_sym_7833, hAdd, -, aux_sym_1012⟩ := complex_deriv_ne_zero_of_prime_lem d T hT
  obtain ⟨A1, aux_sym_6234, h_step_24701, hA1⟩ := complex_deriv_ne_zero_of_prime_lem (aux_sym_851.aux_sym_62 K) T hT
  have h_step_8232 : ∀ s : ℂ, 1 < s.re → aux_sym_7833 s * d.complexCoeffDef s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [aux_sym_1012 s hs, ← aux_sym_851.aux_sym_7032 (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := complex_deriv_lem_106 hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.complexCoeffDef s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (aux_sym_7833 x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (aux_sym_7833 x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have h_step_24837 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((aux_sym_6234.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (aux_sym_7833 x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (h_step_24837.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', h_step_8232 x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (h_step_24701 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem iff_of_ideal_lem_3 (hhk : numberFieldComplexDerivDef_4) {c d : aux_sym_851 K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.aux_sym_72 ↔ d.aux_sym_72 :=
  ⟨of_ideal_lem_21 hhk c d a ha h,
    of_ideal_lem_21 hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end AuxNs288.AuxNs3937
