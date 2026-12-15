import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1890

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

lemma abelian_heights_le_of_prime_spectrum_val_lem_6 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1 := by
  have h1 : Core.primeSpectrumPrimeSpectrumDef_4 w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma abelian_heights_eq_of_prime_spectrum_lem_32 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a * b) = Core.primeSpectrumPrimeSpectrumDef_4 w a * Core.primeSpectrumPrimeSpectrumDef_4 w b := AbsoluteValue.map_mul _ _ _

lemma abelian_heights_eq_of_prime_spectrum_lem_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a ^ n) = Core.primeSpectrumPrimeSpectrumDef_4 w a ^ n := AbsoluteValue.map_pow _ _ _

lemma witt_subspace_le_of_prime_spectrum_lem_14 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 w (ξ i) ≤ 1) (P : MvpolyPolyStruct20) : Core.primeSpectrumPrimeSpectrumDef_4 w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, abelian_heights_eq_of_prime_spectrum_lem_32]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma sum_le_of_prime_spectrum_lem_6 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.primeSpectrumPrimeSpectrumDef_4 w (g i) ≤ B) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma finrank_log_le_of_fin_place_lem_6 {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (core_arithmetic_le_lem_1142 : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have h_eq_hyp_1548 : (n0 : F) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr h_eq_hyp_1548; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (AbelianHeightsNs446.G.WittSubspaceNs956.witt_subspace_le_of_fin_place_lem_72 v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have matrix_eq_lem_1888 : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport h_eq_hyp_1548).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    AbelianHeightsNs446.G.WittSubspaceNs956.prod_le_lem_178 (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) matrix_eq_lem_1888
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v core_arithmetic_eq_lem_15176 => by simp [hf, core_arithmetic_eq_lem_15176])
    · intro v core_arithmetic_eq_lem_15176
      by_contra h
      rw [Finset.mem_coe] at h
      exact core_arithmetic_eq_lem_15176 (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, AbelianHeightsNs446.G.WittSubspaceNs956.fin_place_finrank_eq_of_prod_lem_2 n0 core_arithmetic_le_lem_1142, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end AbelianHeightsNs446.X.PolynomialRingsNs1890

namespace AbelianHeightsNs446.X

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

theorem witt_subspace_ne_zero_lem_24 : PolyPrimeSpectrumFinrankStruct := by
  intro F _ _ S ξ t N n0 core_arithmetic_le_lem_1142 val_fld_4070 hS
  classical
  have h_eq_hyp_1548 : (n0 : F) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142
  have key : ∀ w ∈ S, Core.primeSpectrumPrimeSpectrumDef_4 w (n0 : F) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t := by
    intro w hw
    obtain ⟨hξ, core_arithmetic_eq_lem_1284, h_step_hyp_47464⟩ := hS w hw
    have h_step_hyp_30254 : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 w (ξ i) ≤ 1 := fun i => PolynomialRingsNs1890.abelian_heights_le_of_prime_spectrum_val_lem_6 w _ (hξ i)
    have IsPolyCoeffNatDegLePred6 : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' IsPolyCoeffNatDegLePred6, Finset.sum_range_succ'] at h_step_hyp_47464
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, val_fld_4070, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at h_step_hyp_47464
    have h_step_hyp_35234 : Core.primeSpectrumPrimeSpectrumDef_4 w R ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t := by
      apply PolynomialRingsNs1890.sum_le_of_prime_spectrum_lem_6 w _ _ _ (by positivity)
      intro i _
      rw [PolynomialRingsNs1890.abelian_heights_eq_of_prime_spectrum_lem_32, PolynomialRingsNs1890.abelian_heights_eq_of_prime_spectrum_lem_2, Polynomial.coeff_map]
      have ha : Core.primeSpectrumPrimeSpectrumDef_4 w (ev ξ (N.coeff (i + 1))) ≤ 1 := PolynomialRingsNs1890.witt_subspace_le_of_prime_spectrum_lem_14 w ξ h_step_hyp_30254 _
      have htp : Core.primeSpectrumPrimeSpectrumDef_4 w t ^ (i + 1) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t := by
        calc Core.primeSpectrumPrimeSpectrumDef_4 w t ^ (i + 1) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) core_arithmetic_eq_lem_1284.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.primeSpectrumPrimeSpectrumDef_4 w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le h_step_hyp_47464 ?_)
    rw [AbsoluteValue.map_neg]; exact h_step_hyp_35234
  have step : ∀ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w t)⁻¹ ≤ Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.primeSpectrumPrimeSpectrumDef_4 w (n0 : F) := AbsoluteValue.pos _ h_eq_hyp_1548
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := PolynomialRingsNs1890.finrank_log_le_of_fin_place_lem_6 _ n0 core_arithmetic_le_lem_1142
    _ = _ := mul_comm _ _

end AbelianHeightsNs446.X
