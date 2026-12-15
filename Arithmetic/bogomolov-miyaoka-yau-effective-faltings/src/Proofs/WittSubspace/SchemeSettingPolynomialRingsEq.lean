import Proofs.WittSubspace.SchemeSettingComplexAnalyticMem

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
namespace MatrixLinearNs1972
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def polynomial_rings_eq_lem_4394 {n : ℕ} (B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) : Fin n → K := fun i => ∑ j, B i j • s j

abbrev CoreArithmeticNs3170 (v : FinitePlace E) (L : Submodule (𝓞 E) K) {n : ℕ} (s : Fin n → K)
    (B : Matrix (Fin n) (Fin n) E) : Prop :=
  B.det ≠ 0 ∧ Submodule.span (core_arithmetic_mem_lem_4 v) (Set.range (polynomial_rings_eq_lem_4394 B s)) = Submodule.span (core_arithmetic_mem_lem_4 v) (L : Set K)

theorem matrix_linear_mem_lem_2108 {v : FinitePlace E} {S : Submodule (core_arithmetic_mem_lem_4 v) K} {x : E} (hx : x ∈ core_arithmetic_mem_lem_4 v) {y : K}
    (hy : y ∈ S) : x • y ∈ S := by
  have h2 : (⟨x, hx⟩ : core_arithmetic_mem_lem_4 v) • y = x • y := (algebraMap_smul E (⟨x, hx⟩ : core_arithmetic_mem_lem_4 v) y).symm
  exact h2 ▸ S.smul_mem _ hy

theorem fin_place_eq_lem_10 (r : 𝓞 E) (y : K) : r • y = algebraMap (𝓞 E) E r • y := (algebraMap_smul E r y).symm

theorem fin_place_mem_lem_2 {v : FinitePlace E} (o : core_arithmetic_mem_lem_4 v) (y : K) : o • y = (o : E) • y :=
  (algebraMap_smul E o y).symm

theorem fin_place_mem_lem {v : FinitePlace E} {x : E} (hx : v x = 1) : x⁻¹ ∈ core_arithmetic_mem_lem_4 v := by
  rw [WittSubspaceNs106.complex_analytic_mem_lem_6, map_inv₀, hx, inv_one]

theorem fin_place_ideal_mem_lem (v : FinitePlace E) (r : 𝓞 E) : algebraMap (𝓞 E) E r ∈ core_arithmetic_mem_lem_4 v :=
  WittSubspaceNs106.artin_galois_mem_lem_808 _ r

theorem val_eq_lem {v : FinitePlace E} {r : 𝓞 E} (hr : r ∉ v.maximalIdeal.asIdeal) :
    v (algebraMap (𝓞 E) E r) = 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact (FinitePlace.norm_eq_one_iff_notMem (K := E) (v := v.maximalIdeal) r).mpr hr

theorem prime_spectrum_fin_place_val_eq_lem_4 (P : HeightOneSpectrum (𝓞 E)) (x : E) :
    FinitePlace.mk P x = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P)
      (P.valuation E x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

theorem prime_spectrum_ideal_norm_ideal_eq_lem_8 (P : HeightOneSpectrum (𝓞 E)) :
    (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P) (WithZero.exp (-1 : ℤ)) : ℝ)
      = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have h : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))) = -1 := rfl
  rw [h]; simp

theorem val_eq_lem_114 (P : HeightOneSpectrum (𝓞 E)) : ∃ π : 𝓞 E, π ∈ P.asIdeal ∧
    FinitePlace.mk P (algebraMap (𝓞 E) E π) = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  refine ⟨π, (P.intValuation_lt_one_iff_mem π).mp ?_, ?_⟩
  · rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  · rw [prime_spectrum_fin_place_val_eq_lem_4, P.valuation_of_algebraMap (K := E) π, hπ, prime_spectrum_ideal_norm_ideal_eq_lem_8]

theorem core_arithmetic_le_lem_718 (P : HeightOneSpectrum (𝓞 E)) {x : E} (hx : FinitePlace.mk P x < 1) :
    FinitePlace.mk P x ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P
  rw [prime_spectrum_fin_place_val_eq_lem_4] at hx ⊢
  rw [← prime_spectrum_ideal_norm_ideal_eq_lem_8 P, NNReal.coe_le_coe]
  rw [NNReal.coe_lt_one, WithZeroMulInt.toNNReal_lt_one_iff he] at hx
  apply (WithZeroMulInt.toNNReal_strictMono he).monotone
  by_cases h0 : P.valuation E x = 0
  · rw [h0]; exact zero_le
  · have hl : WithZero.log (P.valuation E x) < (0 : ℤ) := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]; exact hx
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

theorem fin_place_submodule_finite_of_prime_spectrum_ideal_lem (P : HeightOneSpectrum (𝓞 E)) (M0 : Submodule (𝓞 E) K) (m : K) (hm : m ∉ M0)
    (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    m ∉ Submodule.span (core_arithmetic_mem_lem_4 (FinitePlace.mk P)) (M0 : Set K) := by
  have h_ideal_prime_eq_hyp : (1 : 𝓞 E) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have key : ∀ x ∈ Submodule.span (core_arithmetic_mem_lem_4 (FinitePlace.mk P)) (M0 : Set K),
      ∃ d : 𝓞 E, d ∉ P.asIdeal ∧ d • x ∈ M0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, h_ideal_prime_eq_hyp, by simpa using hx⟩
    | zero => exact ⟨1, h_ideal_prime_eq_hyp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d1, core_arithmetic_eq_lem_3242, h1⟩ := hx
      obtain ⟨d2, has_deriv_eq_lem_62, h2⟩ := hy
      refine ⟨d1 * d2, fun h => (P.isPrime.mem_or_mem h).elim core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62, ?_⟩
      have e : (d1 * d2) • (x + y) = d2 • (d1 • x) + d1 • (d2 • y) := by
        rw [smul_add, mul_smul, mul_smul, smul_comm d1 d2 x]
      rw [e]; exact M0.add_mem (M0.smul_mem d2 h1) (M0.smul_mem d1 h2)
    | smul o x _ hx =>
      obtain ⟨d, hd, h1⟩ := hx
      have core_arithmetic_eq_lem_15176 : P.valuation E (o : E) ≤ 1 := by
        have := o.2
        simpa only [core_arithmetic_mem_lem_4, FinitePlace.maximalIdeal_mk, Valuation.mem_valuationSubring_iff] using this
      obtain ⟨n', d', hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P (o : E) core_arithmetic_eq_lem_15176
      refine ⟨(d' : 𝓞 E) * d, fun h => (P.isPrime.mem_or_mem h).elim d'.2 hd, ?_⟩
      have e : ((d' : 𝓞 E) * d) • (o • x) = n' • (d • x) := by
        rw [fin_place_mem_lem_2, fin_place_eq_lem_10, fin_place_eq_lem_10, fin_place_eq_lem_10, smul_smul, smul_smul, map_mul, ← hnd]
        ring_nf
      rw [e]; exact M0.smul_mem n' h1
  intro h
  obtain ⟨d, hd, hdm⟩ := key m h
  obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hd
  apply hm
  have e : m = y • (d • m) + i • m := by rw [smul_smul, ← add_smul, hyi, one_smul]
  rw [e]; exact M0.add_mem (M0.smul_mem y hdm) (hP i hi)

theorem submodule_eq_of_prime_spectrum_fin_place_lem (v : FinitePlace E) (P : HeightOneSpectrum (𝓞 E)) (core_arithmetic_eq_lem_15176 : v.maximalIdeal ≠ P)
    (M0 : Submodule (𝓞 E) K) (m : K) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    Submodule.span (core_arithmetic_mem_lem_4 v) ((M0 ⊔ Submodule.span (𝓞 E) {m} : Submodule (𝓞 E) K) : Set K) =
      Submodule.span (core_arithmetic_mem_lem_4 v) (M0 : Set K) := by
  obtain ⟨a, h_supp_mem_hyp_66, hav⟩ : ∃ a ∈ P.asIdeal, a ∉ v.maximalIdeal.asIdeal := by
    by_contra h
    have hle : P.asIdeal ≤ v.maximalIdeal.asIdeal := fun a ha => by
      by_contra hn
      exact h ⟨a, ha, hn⟩
    exact core_arithmetic_eq_lem_15176 (HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle).symm)
  have h1 : v (algebraMap (𝓞 E) E a) = 1 := val_eq_lem hav
  have ha0 : algebraMap (𝓞 E) E a ≠ 0 := fun h => by simp [h] at h1
  have hm : m ∈ Submodule.span (core_arithmetic_mem_lem_4 v) (M0 : Set K) := by
    have h2 : algebraMap (𝓞 E) E a • m ∈ Submodule.span (core_arithmetic_mem_lem_4 v) (M0 : Set K) := by
      rw [← fin_place_eq_lem_10]; exact Submodule.subset_span (hP a h_supp_mem_hyp_66)
    have h3 := matrix_linear_mem_lem_2108 (fin_place_mem_lem h1) h2
    rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h3
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine add_mem (Submodule.subset_span hy) ?_
    rw [fin_place_eq_lem_10]; exact matrix_linear_mem_lem_2108 (fin_place_ideal_mem_lem v r) hm
  · exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)

end MatrixLinearNs1972
end Arithmetic2.Parshin.SchemeSetting
