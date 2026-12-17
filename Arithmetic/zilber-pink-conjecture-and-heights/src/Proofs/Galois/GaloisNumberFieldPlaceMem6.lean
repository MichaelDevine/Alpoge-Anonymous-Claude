import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq25
import Proofs.Galois.GaloisNumberFieldPlace11
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff5

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

private lemma prod_mem_of_finset_lem_3 {R ι : Type} [CommRing R] (I : Ideal R) (s : Finset ι) (f : ι → R)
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
    idealComplexProdDef_2 K M ψ (Ideal.span {a * ∏ i ∈ s, b i}) =
      idealComplexProdDef_2 K M ψ (Ideal.span {a}) * ∏ i ∈ s, idealComplexProdDef_2 K M ψ (Ideal.span {b i}) := by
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
      eq_of_ideal_complex_lem_7 (K := K) (M := M) ψ (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
        (by rwa [ne_eq, Ideal.span_singleton_eq_bot]), ih hb']
    ring

theorem of_galois_number_field_lem_16 (hH : numberFieldComplexDerivDef_4) (h₁ : galoisNumberFieldFinrankDef_13) (h₂ : galoisNumberFieldFinrankDef_19) (K M : Type) [Field K]
    [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ)
    (hψ : Function.Injective ψ) : idealComplexProdDef K M ψ := by
  classical
  obtain ⟨m₁, hm₁, hs₁, hk⟩ := ideal_iff_of_galois_number_field_lem hH h₁ h₂ ψ hψ
  obtain ⟨m₂, hm₂, hs₂, hn⟩ := ideal_iff_of_galois_number_field_lem_2 hH h₁ h₂ ψ hψ
  have hm : m₁ * m₂ ≠ ⊥ := mul_ne_zero hm₁ hm₂
  have hle₁ : m₁ * m₂ ≤ m₁ := Ideal.mul_le_left
  have hle₂ : m₁ * m₂ ≤ m₂ := Ideal.mul_le_right
  refine ⟨m₁ * m₂, hm, ?_, ?_⟩
  · intro p hp
    rw [Ideal.IsPrime.mul_le hp.isPrime, hs₁ p hp, hs₂ p hp, or_self]
  intro a ha0 aux_sym_4153
  set m := m₁ * m₂ with h_step_20199
  let E : {v : InfinitePlace K // v.IsReal} → 𝓞 K → ℝ := fun v x => embedding_of_isReal v.2 (x : K)
  have h_step_6284 : ∀ v x y, E v (x * y) = E v x * E v y := fun v x y => by
    simp only [E]
    push_cast
    exact map_mul _ _ _
  have h_step_29602 : ∀ v (s : Finset {v : InfinitePlace K // v.IsReal}) (f : _ → 𝓞 K),
      E v (∏ i ∈ s, f i) = ∏ i ∈ s, E v (f i) := fun v s f => by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, h_step_6284, ih]
  have Ene : ∀ v x, x ≠ 0 → E v x ≠ 0 := fun v x hx => by
    simp only [E, ne_eq, map_eq_zero, RingOfIntegers.coe_eq_zero_iff]
    exact hx
  let aux_sym_1749 : {v : InfinitePlace K // v.IsReal} → 𝓞 K := fun v =>
    if aux_sym_6589 : v ∈ placeAlgHomFinsetDef K M then (hn m hm hle₂ v aux_sym_6589).choose else 1
  have hb : ∀ v ∈ placeAlgHomFinsetDef K M, aux_sym_1749 v ≠ 0 ∧ aux_sym_1749 v - 1 ∈ m ∧ E v (aux_sym_1749 v) < 0 ∧
      (∀ w ∈ placeAlgHomFinsetDef K M, w ≠ v → 0 < E w (aux_sym_1749 v)) ∧
      idealComplexProdDef_2 K M ψ (Ideal.span {aux_sym_1749 v}) = -1 := fun v aux_sym_6589 => by
    simp only [aux_sym_1749, dite_eq_left, aux_sym_6589]
    exact (hn m hm hle₂ v aux_sym_6589).choose_spec
  let N := (placeAlgHomFinsetDef K M).filter fun v => ¬ 0 < E v a
  have h_step_48412 : ∀ v ∈ N, v ∈ placeAlgHomFinsetDef K M := fun v aux_sym_6589 => (Finset.mem_filter.mp aux_sym_6589).1
  let c := a * ∏ v ∈ N, aux_sym_1749 v
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun v aux_sym_6589 => (hb v (h_step_48412 v aux_sym_6589)).1)
  have hc1 : c - 1 ∈ m := by
    have hP := prod_mem_of_finset_lem_3 m N aux_sym_1749 fun v aux_sym_6589 => (hb v (h_step_48412 v aux_sym_6589)).2.1
    have : c - 1 = a * ((∏ v ∈ N, aux_sym_1749 v) - 1) + (a - 1) := by simp only [c]; ring
    rw [this]
    exact m.add_mem (m.mul_mem_left _ hP) aux_sym_4153
  have hcpos : ∀ w ∈ placeAlgHomFinsetDef K M, 0 < E w c := by
    intro w hw
    simp only [c, h_step_6284, h_step_29602]
    by_cases h_step_35341 : w ∈ N
    · have haw : E w a < 0 := by
        have h1 : ¬ 0 < E w a := (Finset.mem_filter.mp h_step_35341).2
        exact lt_of_le_of_ne (not_lt.mp h1) (Ene w a ha0)
      rw [← Finset.mul_prod_erase N _ h_step_35341, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg haw (hb w hw).2.2.1) (Finset.prod_pos fun v aux_sym_6589 => ?_)
      have hvw : v ≠ w := Finset.ne_of_mem_erase aux_sym_6589
      exact (hb v (h_step_48412 v (Finset.mem_of_mem_erase aux_sym_6589))).2.2.2.1 w hw (Ne.symm hvw)
    · have haw : 0 < E w a := by
        by_contra h
        exact h_step_35341 (Finset.mem_filter.mpr ⟨hw, h⟩)
      refine mul_pos haw (Finset.prod_pos fun v aux_sym_6589 => ?_)
      have hvw : w ≠ v := fun h => h_step_35341 (h ▸ aux_sym_6589)
      exact (hb v (h_step_48412 v aux_sym_6589)).2.2.2.1 w hw hvw
  have h_step_45371 : AuxNs6473 K M m 1 := ⟨one_ne_zero, by simp, fun v _ => by simp⟩
  have h_step_52108 : AuxNs6473 K M m c := ⟨hc0, hc1, fun v aux_sym_6589 => hcpos v aux_sym_6589⟩
  have htop : (⊤ : Ideal (𝓞 M)) ≠ ⊥ := top_ne_bot
  have h_step_37470 : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hrel : idealAlgHomDef K M m (Ideal.span {c}) ⊤ := by
    refine ⟨1, c, ⊤, ⊤, h_step_45371, h_step_52108, htop, htop, h_step_37470, h_step_37470, ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, mul_one, mul_comm]
  have h_step_49701 : Ideal.span {c} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hcop : IsCoprime (Ideal.span {c}) m := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = c - (c - 1) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
      (Ideal.mem_sup_right hc1)
  have aux_sym_3753 : idealComplexProdDef_2 K M ψ (Ideal.span {c}) = 1 := (hk m hm hle₁ _ h_step_49701 hcop).mpr hrel
  have hsplit : idealComplexProdDef_2 K M ψ (Ideal.span {c}) =
      idealComplexProdDef_2 K M ψ (Ideal.span {a}) * (-1) ^ N.card := by
    rw [ideal_prod_mem_of_galois_lem K M ψ N a aux_sym_1749 ha0 fun v aux_sym_6589 => (hb v (h_step_48412 v aux_sym_6589)).1,
      Finset.prod_congr rfl fun v aux_sym_6589 => (hb v (h_step_48412 v aux_sym_6589)).2.2.2.2, Finset.prod_const]
  have hrhs : ∏ v ∈ placeAlgHomFinsetDef K M, complexDef_348 (embedding_of_isReal v.2 (a : K)) = (-1) ^ N.card := by
    simp only [complexDef_348]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hss : ((-1 : ℂ) ^ N.card) * (-1) ^ N.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hrhs]
  calc idealComplexProdDef_2 K M ψ (Ideal.span {a})
      = idealComplexProdDef_2 K M ψ (Ideal.span {a}) * ((-1) ^ N.card * (-1) ^ N.card) := by rw [hss, mul_one]
    _ = (idealComplexProdDef_2 K M ψ (Ideal.span {a}) * (-1) ^ N.card) * (-1) ^ N.card := by ring
    _ = (-1) ^ N.card := by rw [← hsplit, aux_sym_3753, one_mul]

end AuxNs3766

end AuxNs288
