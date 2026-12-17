import Proofs.Measure.MeasurableMeasureIntegral42
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.NumberField.NumberFieldIdealAlgHomExists
import Proofs.PowerSeries.PowerSeriesLaurentSubmoduleEq3

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5246
open AuxNs3968 AuxNs3968.BaseChange PowerSeriesLaurentNs

variable {F : Type} [Field F]

private theorem laurent_alg_hom_eq_lem_18 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem of_laurent_coeff_lem_4 {K : Type} [Field K] {f : K⸨X⸩} {n : ℤ} (hn : f.coeff n ≠ 0)
    (hlt : ∀ m < n, f.coeff m = 0) : f.order = n ∧ f.leadingCoeff = f.coeff n := by
  have hf : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have ho : f.order = n :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ((HahnSeries.le_order_iff_forall hf).2 hlt)
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho]⟩

private theorem eq_of_laurent_lem_20 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := of_laurent_coeff_lem_4 (f := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem of_laurent_subalgebra_lem_2 (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : AuxNs923 g A) : AuxNs923 g (aux_sym_383 A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ aux_sym_383 A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := aux_lem_30628 E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, alg_hom_mem_of_laurent_subalgebra_lem_2 E ha, (eq_of_laurent_lem_20 (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := aux_lem_30628 E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have h_step_10179 : {k : ℕ | ∀ f ∈ aux_sym_383 A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
      ext k
      have := key k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.2 ⟨f, hf, hk⟩
        exact h f' hf' hk'
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.1 ⟨f, hf, hk⟩
        exact h f' hf' hk'
    rw [h_step_10179]
    exact hA.2

private theorem sum_eq_of_laurent_finset_lem_4 {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have aux_sym_8976 : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk aux_sym_8036
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) aux_sym_8036
      rw [HahnSeries.coeff_smul, aux_sym_8976 k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have aux_sym_8036 : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := of_laurent_coeff_lem_4 (htop ▸ aux_sym_8036) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, aux_sym_8976 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem of_laurent_lem_9 {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (hy : AuxNs2916 k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  obtain ⟨h1, h2⟩ := of_laurent_coeff_lem_4 (hy.1 ▸ one_ne_zero) hy.2
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero (hy.1 ▸ one_ne_zero), h1, h2.trans hy.1⟩

private theorem laurent_alg_hom_exists_of_subalgebra_lem {g : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : AuxNs2932 g v ι μ) :
    ∃ ι' : aux_sym_383 A E →ₐ[E] L⸨X⸩, AuxNs2932 g w ι' (algebraMap E' L μ) := by
  classical
  let ρ := aux_sym_367 (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, laurent_alg_hom_eq_lem_18, laurent_alg_hom_eq_lem_18, eq_of_laurent_ring_hom_lem_2, HahnSeries.map_C, ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := laurent_alg_hom_eq_of_subalgebra_lem_5 hA (E := E) κ
  obtain ⟨P, e, he, h_step_26873⟩ := aux_lem_4888 E hA
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases aux_sym_706 : f = 0
    · subst aux_sym_706
      simp
    obtain ⟨l, h_step_26212, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (h_step_26873 f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => h_step_26212 hk
    have h_step_17229 : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply aux_sym_706
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' h_step_17229
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem h_step_17229
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho, hlc⟩ := of_laurent_lem_9 (he k (hsupp k hk)).2
      obtain ⟨h_step_35943, h_step_10146⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, eq_of_laurent_ring_hom_lem_2]
      obtain ⟨hm1, aux_sym_3668⟩ := eq_of_laurent_lem_20 (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have h_step_48970 : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, aux_sym_3668, h_step_10146]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, h_step_35943]; exact ho, h_step_48970⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, h_step_48970]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      obtain ⟨h0, ho, hlc⟩ := of_laurent_lem_9 (he k (hsupp k hk)).2
      obtain ⟨hm1, aux_sym_3668⟩ := eq_of_laurent_lem_20 (algebraMap F E) (e k)
      refine ⟨?_, hm1.trans ho, by rw [aux_sym_3668, hlc, map_one]⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, aux_sym_3668, hlc, map_one]
      exact one_ne_zero
    have h_step_36914 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ aux_sym_383 A E := fun k hk =>
      alg_hom_mem_of_laurent_subalgebra_lem_2 E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (aux_sym_383 A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [h_step_36914, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, laurent_alg_hom_eq_lem_11, Algebra.algebraMap_self,
        RingHom.id_apply]
    have h_step_358 : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, laurent_alg_hom_eq_lem_11, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have h_step_27666 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    obtain ⟨h_step_6791, h_step_14055⟩ := sum_eq_of_laurent_finset_lem_4 l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) h_step_27666 hk₀ hmax
    obtain ⟨h_step_38745, h_step_41809⟩ := sum_eq_of_laurent_finset_lem_4 l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (h_step_27666 k hk)) hk₀ hmax
    rw [h_step_358, h_step_36914]
    refine ⟨h_step_38745.trans h_step_6791.symm, ?_⟩
    rw [h_step_41809, h_step_14055, h_step_6791, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨aux_sym_1305, aux_sym_706, ho, hlc, aux_sym_6589⟩ := hι.2.2 k hk
    obtain ⟨hm1, aux_sym_3668⟩ := eq_of_laurent_lem_20 (algebraMap E' L) aux_sym_1305
    refine ⟨aux_sym_1305.map (algebraMap E' L), Submodule.span_mono ?_ (aux_mem_lem_1580 (algebraMap E' L) aux_sym_706),
      hm1.trans ho, by rw [aux_sym_3668, hlc, map_one], fun n => ?_⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨a.1.map (algebraMap F E), alg_hom_mem_of_laurent_subalgebra_lem_2 E a.2⟩, hι' a⟩
    · rw [HahnSeries.map_coeff]
      exact (hvw _).2 (aux_sym_6589 n)

private theorem finrank_of_number_field_laurent_lem (aux_sym_7738 : AuxNs2209) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hle : auxDef_7252 g A h) :
    auxDef_7252 g (aux_sym_383 A E) (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := AuxNs3093.of_number_field_lem_71 F E E'
  obtain ⟨hinf, r, hr, h_step_36914⟩ := aux_sym_7738 E' L
  obtain ⟨h_step_30417, aux_sym_4074⟩ := h_step_36914 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, h_step_30417, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact laurent_alg_hom_exists_of_subalgebra_lem hA (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact laurent_alg_hom_exists_of_subalgebra_lem hA (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, aux_sym_4074]
    linear_combination hd + h * hrank

theorem aux_lem_2557 : auxDef_2608 := by
  intro _ aux_sym_7738 F E _ _ _ _ _ g A h hA
  exact ⟨of_laurent_subalgebra_lem_2 E hA, finrank_of_number_field_laurent_lem aux_sym_7738 hA.1⟩

end aux_sym_5167.aux_sym_7962.AuxNs5246
