import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40
import Proofs.ArtinGalois.DeductionArtinGaloisGalois
import Proofs.ArtinGalois.DeductionZmodIff96

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

private lemma prod_mem_lem_16 {R ι : Type} [CommRing R] (I : Ideal R) (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i - 1 ∈ I) : (∏ i ∈ s, f i) - 1 ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : f x - 1 ∈ I := h x (Finset.mem_insert_self x s)
    have h2 : (∏ i ∈ s, f i) - 1 ∈ I := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have : f x * ∏ i ∈ s, f i - 1 = f x * ((∏ i ∈ s, f i) - 1) + (f x - 1) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ h2) h1

private lemma ideal_prod_mem_of_galois_lem (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ) {ι : Type} (s : Finset ι)
    (a : 𝓞 K) (b : ι → 𝓞 K) (ha : a ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0) :
    idealIdealDef_26 K M ψ (Ideal.span {a * ∏ i ∈ s, b i}) =
      idealIdealDef_26 K M ψ (Ideal.span {a}) * ∏ i ∈ s, idealIdealDef_26 K M ψ (Ideal.span {b i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hb' : ∀ i ∈ s, b i ≠ 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbx : b x ≠ 0 := hb x (Finset.mem_insert_self x s)
    have hP : a * ∏ i ∈ s, b i ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hb')
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a * (b x * ∏ i ∈ s, b i) = (a * ∏ i ∈ s, b i) * b x := by ring
    rw [e, ← Ideal.span_singleton_mul_span_singleton,
      artin_galois_eq_of_ideal_lem_72 (K := K) (M := M) ψ (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
        (by rwa [ne_eq, Ideal.span_singleton_eq_bot]), ih hb']
    ring

theorem artin_galois_prop_of_galois_inj_lem_2 (hH : DiffNormStruct) (h₁ : GaloisIdealFinrankStruct6) (h₂ : GaloisIdealFinrankStruct8) (K M : Type) [Field K]
    [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ)
    (hψ : Function.Injective ψ) : IsIdealProdIffPred K M ψ := by
  classical
  obtain ⟨m₁, hm₁, hs₁, hk⟩ := ideal_coprime_iff_of_galois_lem hH h₁ h₂ ψ hψ
  obtain ⟨m₂, hm₂, hs₂, hn⟩ := artin_galois_ne_zero_of_galois_ideal_lem hH h₁ h₂ ψ hψ
  have hm : m₁ * m₂ ≠ ⊥ := mul_ne_zero hm₁ hm₂
  have hle₁ : m₁ * m₂ ≤ m₁ := Ideal.mul_le_left
  have hle₂ : m₁ * m₂ ≤ m₂ := Ideal.mul_le_right
  refine ⟨m₁ * m₂, hm, ?_, ?_⟩
  · intro p hp
    rw [Ideal.IsPrime.mul_le hp.isPrime, hs₁ p hp, hs₂ p hp, or_self]
  intro a ha0 polynomial_rings_lt_lem_106
  set m := m₁ * m₂ with h_step_hyp_22828
  let E : {v : InfinitePlace K // v.IsReal} → 𝓞 K → ℝ := fun v x => embedding_of_isReal v.2 (x : K)
  have h_eventually_hyp_28 : ∀ v x y, E v (x * y) = E v x * E v y := fun v x y => by
    simp only [E]
    push_cast
    exact map_mul _ _ _
  have h_step_hyp_33612 : ∀ v (s : Finset {v : InfinitePlace K // v.IsReal}) (f : _ → 𝓞 K),
      E v (∏ i ∈ s, f i) = ∏ i ∈ s, E v (f i) := fun v s f => by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, h_eventually_hyp_28, ih]
  have Ene : ∀ v x, x ≠ 0 → E v x ≠ 0 := fun v x hx => by
    simp only [E, ne_eq, map_eq_zero, RingOfIntegers.coe_eq_zero_iff]
    exact hx
  let matrix_det_ne_zero_of_lin_indep_lem_4 : {v : InfinitePlace K // v.IsReal} → 𝓞 K := fun v =>
    if core_arithmetic_eq_lem_15176 : v ∈ IsInfPlaceIdealExistsPred K M then (hn m hm hle₂ v core_arithmetic_eq_lem_15176).choose else 1
  have hb : ∀ v ∈ IsInfPlaceIdealExistsPred K M, matrix_det_ne_zero_of_lin_indep_lem_4 v ≠ 0 ∧ matrix_det_ne_zero_of_lin_indep_lem_4 v - 1 ∈ m ∧ E v (matrix_det_ne_zero_of_lin_indep_lem_4 v) < 0 ∧
      (∀ w ∈ IsInfPlaceIdealExistsPred K M, w ≠ v → 0 < E w (matrix_det_ne_zero_of_lin_indep_lem_4 v)) ∧
      idealIdealDef_26 K M ψ (Ideal.span {matrix_det_ne_zero_of_lin_indep_lem_4 v}) = -1 := fun v core_arithmetic_eq_lem_15176 => by
    simp only [matrix_det_ne_zero_of_lin_indep_lem_4, dite_eq_left, core_arithmetic_eq_lem_15176]
    exact (hn m hm hle₂ v core_arithmetic_eq_lem_15176).choose_spec
  let N := (IsInfPlaceIdealExistsPred K M).filter fun v => ¬ 0 < E v a
  have h_step_hyp_54662 : ∀ v ∈ N, v ∈ IsInfPlaceIdealExistsPred K M := fun v core_arithmetic_eq_lem_15176 => (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).1
  let c := a * ∏ v ∈ N, matrix_det_ne_zero_of_lin_indep_lem_4 v
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun v core_arithmetic_eq_lem_15176 => (hb v (h_step_hyp_54662 v core_arithmetic_eq_lem_15176)).1)
  have hc1 : c - 1 ∈ m := by
    have hP := prod_mem_lem_16 m N matrix_det_ne_zero_of_lin_indep_lem_4 fun v core_arithmetic_eq_lem_15176 => (hb v (h_step_hyp_54662 v core_arithmetic_eq_lem_15176)).2.1
    have : c - 1 = a * ((∏ v ∈ N, matrix_det_ne_zero_of_lin_indep_lem_4 v) - 1) + (a - 1) := by simp only [c]; ring
    rw [this]
    exact m.add_mem (m.mul_mem_left _ hP) polynomial_rings_lt_lem_106
  have hcpos : ∀ w ∈ IsInfPlaceIdealExistsPred K M, 0 < E w c := by
    intro w hw
    simp only [c, h_eventually_hyp_28, h_step_hyp_33612]
    by_cases h_le_hyp_9900 : w ∈ N
    · have haw : E w a < 0 := by
        have h1 : ¬ 0 < E w a := (Finset.mem_filter.mp h_le_hyp_9900).2
        exact lt_of_le_of_ne (not_lt.mp h1) (Ene w a ha0)
      rw [← Finset.mul_prod_erase N _ h_le_hyp_9900, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg haw (hb w hw).2.2.1) (Finset.prod_pos fun v core_arithmetic_eq_lem_15176 => ?_)
      have hvw : v ≠ w := Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176
      exact (hb v (h_step_hyp_54662 v (Finset.mem_of_mem_erase core_arithmetic_eq_lem_15176))).2.2.2.1 w hw (Ne.symm hvw)
    · have haw : 0 < E w a := by
        by_contra h
        exact h_le_hyp_9900 (Finset.mem_filter.mpr ⟨hw, h⟩)
      refine mul_pos haw (Finset.prod_pos fun v core_arithmetic_eq_lem_15176 => ?_)
      have hvw : w ≠ v := fun h => h_le_hyp_9900 (h ▸ core_arithmetic_eq_lem_15176)
      exact (hb v (h_step_hyp_54662 v core_arithmetic_eq_lem_15176)).2.2.2.1 w hw hvw
  have h_step_hyp_51240 : ArtinGaloisNs2962 K M m 1 := ⟨one_ne_zero, by simp, fun v _ => by simp⟩
  have h_step_hyp_58864 : ArtinGaloisNs2962 K M m c := ⟨hc0, hc1, fun v core_arithmetic_eq_lem_15176 => hcpos v core_arithmetic_eq_lem_15176⟩
  have htop : (⊤ : Ideal (𝓞 M)) ≠ ⊥ := top_ne_bot
  have h_coprime_hyp_26 : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hrel : IsIdealCoprimeIdealExistsPred K M m (Ideal.span {c}) ⊤ := by
    refine ⟨1, c, ⊤, ⊤, h_step_hyp_51240, h_step_hyp_58864, htop, htop, h_coprime_hyp_26, h_coprime_hyp_26, ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, mul_one, mul_comm]
  have h_ideal_hyp_130 : Ideal.span {c} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hcop : IsCoprime (Ideal.span {c}) m := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = c - (c - 1) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
      (Ideal.mem_sup_right hc1)
  have matrix_linear_le_lem_796 : idealIdealDef_26 K M ψ (Ideal.span {c}) = 1 := (hk m hm hle₁ _ h_ideal_hyp_130 hcop).mpr hrel
  have hsplit : idealIdealDef_26 K M ψ (Ideal.span {c}) =
      idealIdealDef_26 K M ψ (Ideal.span {a}) * (-1) ^ N.card := by
    rw [ideal_prod_mem_of_galois_lem K M ψ N a matrix_det_ne_zero_of_lin_indep_lem_4 ha0 fun v core_arithmetic_eq_lem_15176 => (hb v (h_step_hyp_54662 v core_arithmetic_eq_lem_15176)).1,
      Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => (hb v (h_step_hyp_54662 v core_arithmetic_eq_lem_15176)).2.2.2.2, Finset.prod_const]
  have hrhs : ∏ v ∈ IsInfPlaceIdealExistsPred K M, IsZetaLseriesLtPred (embedding_of_isReal v.2 (a : K)) = (-1) ^ N.card := by
    simp only [IsZetaLseriesLtPred]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hss : ((-1 : ℂ) ^ N.card) * (-1) ^ N.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hrhs]
  calc idealIdealDef_26 K M ψ (Ideal.span {a})
      = idealIdealDef_26 K M ψ (Ideal.span {a}) * ((-1) ^ N.card * (-1) ^ N.card) := by rw [hss, mul_one]
    _ = (idealIdealDef_26 K M ψ (Ideal.span {a}) * (-1) ^ N.card) * (-1) ^ N.card := by ring
    _ = (-1) ^ N.card := by rw [← hsplit, matrix_linear_le_lem_796, one_mul]

end ArtinGaloisNs1706

end Deduction
