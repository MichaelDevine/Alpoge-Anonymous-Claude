module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2800.NumberFieldPlaceNs5
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def aux_sym_234 (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem aux_lem_27628 (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (aux_sym_234 K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] aux_lem_27628

theorem alg_hom_lem_187 (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    aux_sym_61 q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * aux_sym_61 (aux_sym_234 K' K q) x := by
  rw [aux_sym_61, aux_sym_61, ← HeightOneSpectrum.valuation_liesOver K (aux_sym_234 K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (aux_sym_234 K' K q).asIdeal q.asIdeal (aux_sym_234 K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem aux_eq_lem_4688 (q : HeightOneSpectrum (𝓞 K)) :
    aux_sym_4393 q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * aux_sym_4393 (aux_sym_234 K' K q) := by
  rw [aux_sym_4393, aux_sym_4393, ← Ideal.absNorm_pow_inertiaDeg (aux_sym_234 K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem aux_eq_lem_11741 (p : HeightOneSpectrum (𝓞 K')) : ∃ q, aux_sym_234 K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have aux_sym_8036 : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, aux_sym_8036⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem place_finrank_le_of_finset_lem_2 (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, aux_sym_234 K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have h_step_25190 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := h_step_25190

theorem finrank_alg_hom_le_lem_4 : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), aux_sym_61 q (algebraMap K' K x) = e q * aux_sym_61 (u q) x) ∧
    (∀ q, aux_sym_4393 q = f q * aux_sym_4393 (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨aux_sym_234 K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    alg_hom_lem_187 K' K, aux_eq_lem_4688 K' K, aux_eq_lem_11741 K' K, place_finrank_le_of_finset_lem_2 K' K⟩

end AuxNs3019.AuxNs6261.AuxNs2800.NumberFieldPlaceNs5
