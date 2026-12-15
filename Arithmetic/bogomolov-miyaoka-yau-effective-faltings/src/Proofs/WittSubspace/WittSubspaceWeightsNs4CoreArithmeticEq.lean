import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.CoreArithmetic.CoreArithmeticNs1800ArtinGalois2378
import Proofs.MatrixLinear.MatrixLinearNs128MatrixLinearEq

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
open Genus Genus.BaseChange MatrixLinearNs128

variable {F : Type} [Field F]

private theorem core_arithmetic_eq_lem_13650 {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem matrix_linear_eq_of_coeff_lem_12 {K : Type} [Field K] {f : K⸨X⸩} {n : ℤ} (hn : f.coeff n ≠ 0)
    (hlt : ∀ m < n, f.coeff m = 0) : f.order = n ∧ f.leadingCoeff = f.coeff n := by
  have hf : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have ho : f.order = n :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ((HahnSeries.le_order_iff_forall hf).2 hlt)
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho]⟩

private theorem witt_subspace_eq_lem_2570 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := matrix_linear_eq_of_coeff_lem_12 (f := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem witt_subspace_prop_lem_124 (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : CoreArithmeticEchelonNs g A) : CoreArithmeticEchelonNs g (extend_2 A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ extend_2 A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := matrix_linear_exists_lem_1418 E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, matrix_linear_mem_lem_2444 E ha, (witt_subspace_eq_lem_2570 (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := matrix_linear_exists_lem_1418 E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have h_closed_hyp_32 : {k : ℕ | ∀ f ∈ extend_2 A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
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
    rw [h_closed_hyp_32]
    exact hA.2

private theorem sum_mem_of_coeff_lem_6 {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk coeff_ne_zero_of_val_lem
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) coeff_ne_zero_of_val_lem
      rw [HahnSeries.coeff_smul, polynomial_rings_le_of_mvpoly_poly_lem_152 k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have coeff_ne_zero_of_val_lem : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := matrix_linear_eq_of_coeff_lem_12 (htop ▸ coeff_ne_zero_of_val_lem) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, polynomial_rings_le_of_mvpoly_poly_lem_152 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem witt_subspace_ne_zero_lem_76 {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  obtain ⟨h1, h2⟩ := matrix_linear_eq_of_coeff_lem_12 (hy.1 ▸ one_ne_zero) hy.2
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero (hy.1 ▸ one_ne_zero), h1, h2.trans hy.1⟩

private theorem witt_subspace_prop_lem_550 {g : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : IsDisc g v ι μ) :
    ∃ ι' : extend_2 A E →ₐ[E] L⸨X⸩, IsDisc g w ι' (algebraMap E' L μ) := by
  classical
  let ρ := matrixLinearDef_54 (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, core_arithmetic_eq_lem_13650, core_arithmetic_eq_lem_13650, matrix_linear_eq_lem_210, HahnSeries.map_C, ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := matrix_linear_eq_lem_9196 hA (E := E) κ
  obtain ⟨P, e, he, h_mem_hyp_2074⟩ := submodule_exists_lem_8 E hA
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · subst core_arithmetic_eq_zero_lem_46
      simp
    obtain ⟨l, h_le_hyp_7330, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (h_mem_hyp_2074 f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => h_le_hyp_7330 hk
    have h_ne_zero_hyp_608 : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply core_arithmetic_eq_zero_lem_46
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' h_ne_zero_hyp_608
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem h_ne_zero_hyp_608
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho, hlc⟩ := witt_subspace_ne_zero_lem_76 (he k (hsupp k hk)).2
      obtain ⟨h_le_hyp_10096, h_step_hyp_11552⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, matrix_linear_eq_lem_210]
      obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := witt_subspace_eq_lem_2570 (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have h_ne_zero_hyp_1846 : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, matrix_linear_eq_zero_lem_508, h_step_hyp_11552]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, h_le_hyp_10096]; exact ho, h_ne_zero_hyp_1846⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, h_ne_zero_hyp_1846]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      obtain ⟨h0, ho, hlc⟩ := witt_subspace_ne_zero_lem_76 (he k (hsupp k hk)).2
      obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := witt_subspace_eq_lem_2570 (algebraMap F E) (e k)
      refine ⟨?_, hm1.trans ho, by rw [matrix_linear_eq_zero_lem_508, hlc, map_one]⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, matrix_linear_eq_zero_lem_508, hlc, map_one]
      exact one_ne_zero
    have h_step_hyp_41832 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ extend_2 A E := fun k hk =>
      matrix_linear_mem_lem_2444 E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (extend_2 A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [h_step_hyp_41832, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, matrix_linear_eq_lem_4662, Algebra.algebraMap_self,
        RingHom.id_apply]
    have h_coeff_hyp : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, matrix_linear_eq_lem_4662, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have h_step_hyp_31366 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    obtain ⟨h_le_hyp_1830, h_step_hyp_15938⟩ := sum_mem_of_coeff_lem_6 l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) h_step_hyp_31366 hk₀ hmax
    obtain ⟨h_step_hyp_43854, h_mem_hyp_3234⟩ := sum_mem_of_coeff_lem_6 l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (h_step_hyp_31366 k hk)) hk₀ hmax
    rw [h_coeff_hyp, h_step_hyp_41832]
    refine ⟨h_step_hyp_43854.trans h_le_hyp_1830.symm, ?_⟩
    rw [h_mem_hyp_3234, h_step_hyp_15938, h_le_hyp_1830, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, ho, hlc, core_arithmetic_eq_lem_15176⟩ := hι.2.2 k hk
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := witt_subspace_eq_lem_2570 (algebraMap E' L) linear_recurrence_eq_lem_96
    refine ⟨linear_recurrence_eq_lem_96.map (algebraMap E' L), Submodule.span_mono ?_ (ideal_mem_of_mvpoly_poly_lem_50 (algebraMap E' L) core_arithmetic_eq_zero_lem_46),
      hm1.trans ho, by rw [matrix_linear_eq_zero_lem_508, hlc, map_one], fun n => ?_⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨a.1.map (algebraMap F E), matrix_linear_mem_lem_2444 E a.2⟩, hι' a⟩
    · rw [HahnSeries.map_coeff]
      exact (hvw _).2 (core_arithmetic_eq_lem_15176 n)

private theorem finrank_prop_lem_2 (card_le_lem_860 : WittSubspaceNs360) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hle : HeightLe g A h) :
    HeightLe g (extend_2 A E) (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := CoreArithmeticNs1800.artin_galois_prop_lem_2378 F E E'
  obtain ⟨hinf, r, hr, h_step_hyp_41832⟩ := card_le_lem_860 E' L
  obtain ⟨h_prod_hyp_16, det_eq_lem_132⟩ := h_step_hyp_41832 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, h_prod_hyp_16, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact witt_subspace_prop_lem_550 hA (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact witt_subspace_prop_lem_550 hA (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, det_eq_lem_132]
    linear_combination hd + h * hrank

theorem witt_subspace_eq_lem_246 : IsWittSubspaceEqPred294 := by
  intro _ card_le_lem_860 F E _ _ _ _ _ g A h hA
  exact ⟨witt_subspace_prop_lem_124 E hA, finrank_prop_lem_2 card_le_lem_860 hA.1⟩

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
