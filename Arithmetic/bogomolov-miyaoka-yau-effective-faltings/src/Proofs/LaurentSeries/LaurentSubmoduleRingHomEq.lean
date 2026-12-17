import Proofs.Galois.GaloisNumberFieldPlace3

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84.LaurentSubmoduleNs3

open aux_sym_5167.aux_sym_7962 aux_sym_5167.aux_sym_7962.AuxNs3968

private theorem sum_eq_of_laurent_finset_lem_4 {K : Type} [Field K] (e : ℕ → K⸨X⸩) (lam : ℕ → K) (s : Finset ℕ) (c : ℕ → K)
    (he : ∀ l ∈ s, (∀ n < -(l : ℤ), (e l).coeff n = 0) ∧ (e l).coeff (-(l : ℤ)) = lam l ∧ lam l ≠ 0)
    (hs : s.Nonempty) (hc : ∀ l ∈ s, c l ≠ 0) :
    (∑ l ∈ s, c l • e l).order = -((s.max' hs : ℕ) : ℤ) ∧
      (∑ l ∈ s, c l • e l).leadingCoeff = c (s.max' hs) * lam (s.max' hs) := by
  set m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  have aux_sym_8976 : ∀ n < -(m : ℤ), (∑ l ∈ s, c l • e l).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hlm : l ≤ m := s.le_max' l hl
    rw [HahnSeries.coeff_smul, (he l hl).1 n (by omega), smul_zero]
  have htop : (∑ l ∈ s, c l • e l).coeff (-(m : ℤ)) = c m * lam m := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (he m hm).2.1, smul_eq_mul]
    · intro l hl hlm
      have hle : l ≤ m := s.le_max' l hl
      rw [HahnSeries.coeff_smul, (he l hl).1 _ (by omega), smul_zero]
    · intro h
      exact absurd hm h
  have aux_sym_8036 : (∑ l ∈ s, c l • e l).coeff (-(m : ℤ)) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (hc m hm) (he m hm).2.2
  have h_step_10306 : (∑ l ∈ s, c l • e l) ≠ 0 := fun h => aux_sym_8036 (by rw [h, HahnSeries.coeff_zero])
  have h_step_26621 : (∑ l ∈ s, c l • e l).order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036) ?_
    by_contra h
    exact h_step_10306 (HahnSeries.coeff_order_eq_zero.1 (aux_sym_8976 _ (lt_of_not_ge h)))
  exact ⟨h_step_26621, by rw [HahnSeries.leadingCoeff_eq, h_step_26621, htop]⟩


private theorem coeff_eq_zero_lem {F : Type} [Field F] {g : ℕ} {C : AuxStruct209 F g} (hC : C.AuxNs91) (hCe : C.AuxNs124) {l : ℕ}
    (hl : l ∉ C.aux_sym_7455) : (∀ n < -(l : ℤ), (C.f l).coeff n = 0) ∧ (C.f l).coeff (-(l : ℤ)) = 1 := by
  refine ⟨fun n hn => ?_, by simpa using hC.aux_sym_8234 l hl l hl⟩
  have h := hCe l (n + l) (by omega)
  simpa [AuxStruct209.c] using h

private theorem eq_of_laurent_lem_19 {K : Type} [Field K] {y : K⸨X⸩} {l : ℕ} (hy : (∀ n < -(l : ℤ), y.coeff n = 0) ∧
    y.coeff (-(l : ℤ)) = 1) : y.order = -(l : ℤ) ∧ y.leadingCoeff = 1 := by
  have aux_sym_8036 : y.coeff (-(l : ℤ)) ≠ 0 := by rw [hy.2]; exact one_ne_zero
  have h_step_10306 : y ≠ 0 := fun h => aux_sym_8036 (by rw [h, HahnSeries.coeff_zero])
  have h_step_26621 : y.order = -(l : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036) ?_
    by_contra h
    exact h_step_10306 (HahnSeries.coeff_order_eq_zero.1 (hy.1 _ (lt_of_not_ge h)))
  exact ⟨h_step_26621, by rw [HahnSeries.leadingCoeff_eq, h_step_26621, hy.2]⟩

theorem alg_hom_eq_of_laurent_ring_hom_lem {F L : Type} [Field F] [Field L] [Algebra F L] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    {A' : Subalgebra L L⸨X⸩} {j : A →+* A'} {C : AuxStruct209 F g} (hC : C.AuxNs91) (hCe : C.AuxNs124) (hCA : C.ring = A)
    (aux_sym_9134 : AuxNs4260) (hj : AuxNs5990 j) {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    (h_step_15427 : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F F f.1.leadingCoeff)
    {ι' : A' →ₐ[L] L⸨X⸩} (hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L)) :
    ∀ f : A', (ι' f).order = f.1.order ∧
      (ι' f).leadingCoeff = algebraMap F L μ ^ f.1.order * algebraMap L L f.1.leadingCoeff := by
  have h_step_11608 : ∀ l, C.f l ∈ A := fun l => hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  let a : ℕ → A := fun l => ⟨C.f l, h_step_11608 l⟩
  have aux_sym_3898 : 2 * g + 1 ∉ C.aux_sym_7455 := fun h => by have := (hC.range _ h).2; omega
  have hμ : μ ≠ 0 := by
    intro h0
    obtain ⟨ho, hl⟩ := eq_of_laurent_lem_19 (coeff_eq_zero_lem hC hCe aux_sym_3898)
    obtain ⟨h_step_42617, h_step_26821⟩ := h_step_15427 (a (2 * g + 1))
    change _ = (C.f (2 * g + 1)).order at h_step_42617
    change _ = μ ^ (C.f (2 * g + 1)).order * _ at h_step_26821
    rw [ho, h0, zero_zpow _ (by omega), zero_mul, HahnSeries.leadingCoeff_eq_zero] at h_step_26821
    rw [h_step_26821, HahnSeries.order_zero, ho] at h_step_42617
    omega
  have h_step_23635 : ∀ l ∉ C.aux_sym_7455, (∀ n < -(l : ℤ), ((ι (a l)).map (algebraMap F L)).coeff n = 0) ∧
      ((ι (a l)).map (algebraMap F L)).coeff (-(l : ℤ)) = algebraMap F L (μ ^ (-(l : ℤ))) ∧
      algebraMap F L (μ ^ (-(l : ℤ))) ≠ 0 := by
    intro l hl
    obtain ⟨ho, hlc⟩ := eq_of_laurent_lem_19 (coeff_eq_zero_lem hC hCe hl)
    obtain ⟨h_step_42617, h_step_26821⟩ := h_step_15427 (a l)
    change _ = (C.f l).order at h_step_42617
    change _ = μ ^ (C.f l).order * algebraMap F F (C.f l).leadingCoeff at h_step_26821
    rw [ho] at h_step_42617 h_step_26821
    rw [hlc, map_one, mul_one] at h_step_26821
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (h_step_42617 ▸ hn), map_zero]
    · rw [HahnSeries.map_coeff, ← h_step_42617, ← HahnSeries.leadingCoeff_eq, h_step_26821, h_step_42617]
    · exact (map_ne_zero _).2 (zpow_ne_zero _ hμ)
  have h_step_43722 : ∀ l ∉ C.aux_sym_7455, (∀ n < -(l : ℤ), ((C.f l).map (algebraMap F L)).coeff n = 0) ∧
      ((C.f l).map (algebraMap F L)).coeff (-(l : ℤ)) = 1 ∧ (1 : L) ≠ 0 := by
    intro l hl
    obtain ⟨h1, h2⟩ := coeff_eq_zero_lem hC hCe hl
    refine ⟨fun n hn => by rw [HahnSeries.map_coeff, h1 n hn, map_zero], by rw [HahnSeries.map_coeff, h2, map_one],
      one_ne_zero⟩
  have h_step_31253 : ∀ f : A', ∃ (s : Finset ℕ) (c : ℕ → L), (∀ l ∈ s, l ∉ C.aux_sym_7455 ∧ c l ≠ 0) ∧
      f = ∑ l ∈ s, c l • j (a l) := by
    intro f
    have hA : ∀ x : A, x.1 ∈ Submodule.span F (Set.range C.f) := by
      intro x
      have hx : x.1 ∈ C.ring := hCA ▸ x.2
      rw [((aux_sym_9134 F g C hC).1 x.1).1 hx]
      exact finsum_induction (· ∈ Submodule.span F (Set.range C.f)) (Submodule.zero_mem _)
        (fun _ _ => Submodule.add_mem _) (fun l => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    have hjs : ∀ (d : F) (x : A), j (d • x) = algebraMap F L d • j x := by
      intro d x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      apply Subtype.ext
      rw [hj.1, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, laurent_alg_hom_eq_lem_28, laurent_alg_hom_eq_lem_28]
      ext n
      by_cases hn : n = 0 <;> simp [hn]
    have h_step_30343 : ∀ x : A, j x ∈ Submodule.span L (Set.range (fun l => j (a l))) := by
      intro x
      obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hA x)
      have hx : x = d.sum fun l t => t • a l := by
        apply Subtype.ext
        rw [← hd, Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def (d l) (a l), Subalgebra.coe_mul, Subalgebra.coe_algebraMap, laurent_alg_hom_eq_lem_5]
      rw [hx, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun l _ => by
        rw [hjs]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hf : f ∈ Submodule.span L (Set.range (fun l => j (a l))) := by
      have h1 : Submodule.span L (Set.range j) ≤ Submodule.span L (Set.range (fun l => j (a l))) :=
        Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact h_step_30343 x)
      exact h1 (hj.2 ▸ Submodule.mem_top)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
    refine ⟨c.support.filter (· ∉ C.aux_sym_7455), c, fun l hl => ?_, ?_⟩
    · rw [Finset.mem_filter, Finsupp.mem_support_iff] at hl
      exact ⟨hl.2, hl.1⟩
    · rw [← hc, Finsupp.sum, Finset.sum_filter_of_ne]
      intro l _ aux_sym_8036 aux_sym_3898
      apply aux_sym_8036
      have h0 : a l = 0 := Subtype.ext (hC.zero l aux_sym_3898)
      rw [h0, map_zero, smul_zero]
  intro f
  obtain ⟨s, c, hs, rfl⟩ := h_step_31253 f
  have aux_sym_1515 : ((∑ l ∈ s, c l • j (a l) : A') : L⸨X⸩) = ∑ l ∈ s, c l • (C.f l).map (algebraMap F L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hj.1, laurent_alg_hom_eq_lem_5]
  have h_step_41301 : ι' (∑ l ∈ s, c l • j (a l)) = ∑ l ∈ s, c l • (ι (a l)).map (algebraMap F L) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ι' (c l • j (a l)) = c l • ι' (j (a l)) from by
      first
        | exact ι'.toLinearMap.map_smul (c l) (j (a l))
        | exact AlgHom.map_smul_of_tower ι' (c l) (j (a l))
        | (rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurent_alg_hom_eq_lem_5]), hι']
  rw [aux_sym_1515, h_step_41301]
  rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
  · simp
  · obtain ⟨h1, h2⟩ := sum_eq_of_laurent_finset_lem_4 _ _ s c (fun l hl => h_step_23635 l (hs l hl).1) aux_sym_8036 (fun l hl => (hs l hl).2)
    obtain ⟨h3, h4⟩ := sum_eq_of_laurent_finset_lem_4 _ _ s c (fun l hl => h_step_43722 l (hs l hl).1) aux_sym_8036 (fun l hl => (hs l hl).2)
    rw [h1, h2, h3, h4, map_zpow₀, Algebra.algebraMap_self, RingHom.id_apply]
    exact ⟨rfl, by ring⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84.LaurentSubmoduleNs3
