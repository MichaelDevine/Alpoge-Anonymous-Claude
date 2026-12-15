import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8.MatrixLinearNs704

open Arithmetic2.MilnorWood Arithmetic2.MilnorWood.Genus

private theorem sum_mem_of_coeff_lem_6 {K : Type} [Field K] (e : ℕ → K⸨X⸩) (lam : ℕ → K) (s : Finset ℕ) (c : ℕ → K)
    (he : ∀ l ∈ s, (∀ n < -(l : ℤ), (e l).coeff n = 0) ∧ (e l).coeff (-(l : ℤ)) = lam l ∧ lam l ≠ 0)
    (hs : s.Nonempty) (hc : ∀ l ∈ s, c l ≠ 0) :
    (∑ l ∈ s, c l • e l).order = -((s.max' hs : ℕ) : ℤ) ∧
      (∑ l ∈ s, c l • e l).leadingCoeff = c (s.max' hs) * lam (s.max' hs) := by
  set m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -(m : ℤ), (∑ l ∈ s, c l • e l).coeff n = 0 := by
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
  have coeff_ne_zero_of_val_lem : (∑ l ∈ s, c l • e l).coeff (-(m : ℤ)) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (hc m hm) (he m hm).2.2
  have h_step_hyp_11710 : (∑ l ∈ s, c l • e l) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h, HahnSeries.coeff_zero])
  have h_step_hyp_30152 : (∑ l ∈ s, c l • e l).order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem) ?_
    by_contra h
    exact h_step_hyp_11710 (HahnSeries.coeff_order_eq_zero.1 (polynomial_rings_le_of_mvpoly_poly_lem_152 _ (lt_of_not_ge h)))
  exact ⟨h_step_hyp_30152, by rw [HahnSeries.leadingCoeff_eq, h_step_hyp_30152, htop]⟩


private theorem coeff_eq_zero_lem_6 {F : Type} [Field F] {g : ℕ} {C : CoreArithmeticNs2430 F g} (hC : C.CoreArithmeticModelNs) (hCe : C.PolynomialRingsNs34) {l : ℕ}
    (hl : l ∉ C.card_le_of_prime_lem_16) : (∀ n < -(l : ℤ), (C.f l).coeff n = 0) ∧ (C.f l).coeff (-(l : ℤ)) = 1 := by
  refine ⟨fun n hn => ?_, by simpa using hC.mvpoly_poly_submodule_exists_lem_28 l hl l hl⟩
  have h := hCe l (n + l) (by omega)
  simpa [CoreArithmeticNs2430.c] using h

private theorem matrix_linear_eq_of_coeff_lem_16 {K : Type} [Field K] {y : K⸨X⸩} {l : ℕ} (hy : (∀ n < -(l : ℤ), y.coeff n = 0) ∧
    y.coeff (-(l : ℤ)) = 1) : y.order = -(l : ℤ) ∧ y.leadingCoeff = 1 := by
  have coeff_ne_zero_of_val_lem : y.coeff (-(l : ℤ)) ≠ 0 := by rw [hy.2]; exact one_ne_zero
  have h_step_hyp_11710 : y ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h, HahnSeries.coeff_zero])
  have h_step_hyp_30152 : y.order = -(l : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem) ?_
    by_contra h
    exact h_step_hyp_11710 (HahnSeries.coeff_order_eq_zero.1 (hy.1 _ (lt_of_not_ge h)))
  exact ⟨h_step_hyp_30152, by rw [HahnSeries.leadingCoeff_eq, h_step_hyp_30152, hy.2]⟩

theorem matrix_linear_eq_lem_4406 {F L : Type} [Field F] [Field L] [Algebra F L] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    {A' : Subalgebra L L⸨X⸩} {j : A →+* A'} {C : CoreArithmeticNs2430 F g} (hC : C.CoreArithmeticModelNs) (hCe : C.PolynomialRingsNs34) (hCA : C.ring = A)
    (val_fld_5560 : MatrixLinearNs1716) (hj : MatrixLinearNs2546 j) {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    (h_step_hyp_17486 : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F F f.1.leadingCoeff)
    {ι' : A' →ₐ[L] L⸨X⸩} (hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L)) :
    ∀ f : A', (ι' f).order = f.1.order ∧
      (ι' f).leadingCoeff = algebraMap F L μ ^ f.1.order * algebraMap L L f.1.leadingCoeff := by
  have h_iff_hyp_24 : ∀ l, C.f l ∈ A := fun l => hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  let a : ℕ → A := fun l => ⟨C.f l, h_iff_hyp_24 l⟩
  have val_fld_2332 : 2 * g + 1 ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range _ h).2; omega
  have hμ : μ ≠ 0 := by
    intro h0
    obtain ⟨ho, hl⟩ := matrix_linear_eq_of_coeff_lem_16 (coeff_eq_zero_lem_6 hC hCe val_fld_2332)
    obtain ⟨h_step_hyp_48162, h_step_hyp_30388⟩ := h_step_hyp_17486 (a (2 * g + 1))
    change _ = (C.f (2 * g + 1)).order at h_step_hyp_48162
    change _ = μ ^ (C.f (2 * g + 1)).order * _ at h_step_hyp_30388
    rw [ho, h0, zero_zpow _ (by omega), zero_mul, HahnSeries.leadingCoeff_eq_zero] at h_step_hyp_30388
    rw [h_step_hyp_30388, HahnSeries.order_zero, ho] at h_step_hyp_48162
    omega
  have h_le_hyp_6602 : ∀ l ∉ C.card_le_of_prime_lem_16, (∀ n < -(l : ℤ), ((ι (a l)).map (algebraMap F L)).coeff n = 0) ∧
      ((ι (a l)).map (algebraMap F L)).coeff (-(l : ℤ)) = algebraMap F L (μ ^ (-(l : ℤ))) ∧
      algebraMap F L (μ ^ (-(l : ℤ))) ≠ 0 := by
    intro l hl
    obtain ⟨ho, hlc⟩ := matrix_linear_eq_of_coeff_lem_16 (coeff_eq_zero_lem_6 hC hCe hl)
    obtain ⟨h_step_hyp_48162, h_step_hyp_30388⟩ := h_step_hyp_17486 (a l)
    change _ = (C.f l).order at h_step_hyp_48162
    change _ = μ ^ (C.f l).order * algebraMap F F (C.f l).leadingCoeff at h_step_hyp_30388
    rw [ho] at h_step_hyp_48162 h_step_hyp_30388
    rw [hlc, map_one, mul_one] at h_step_hyp_30388
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (h_step_hyp_48162 ▸ hn), map_zero]
    · rw [HahnSeries.map_coeff, ← h_step_hyp_48162, ← HahnSeries.leadingCoeff_eq, h_step_hyp_30388, h_step_hyp_48162]
    · exact (map_ne_zero _).2 (zpow_ne_zero _ hμ)
  have h_mem_hyp_3354 : ∀ l ∉ C.card_le_of_prime_lem_16, (∀ n < -(l : ℤ), ((C.f l).map (algebraMap F L)).coeff n = 0) ∧
      ((C.f l).map (algebraMap F L)).coeff (-(l : ℤ)) = 1 ∧ (1 : L) ≠ 0 := by
    intro l hl
    obtain ⟨h1, h2⟩ := coeff_eq_zero_lem_6 hC hCe hl
    refine ⟨fun n hn => by rw [HahnSeries.map_coeff, h1 n hn, map_zero], by rw [HahnSeries.map_coeff, h2, map_one],
      one_ne_zero⟩
  have h_exists_hyp_268 : ∀ f : A', ∃ (s : Finset ℕ) (c : ℕ → L), (∀ l ∈ s, l ∉ C.card_le_of_prime_lem_16 ∧ c l ≠ 0) ∧
      f = ∑ l ∈ s, c l • j (a l) := by
    intro f
    have hA : ∀ x : A, x.1 ∈ Submodule.span F (Set.range C.f) := by
      intro x
      have hx : x.1 ∈ C.ring := hCA ▸ x.2
      rw [((val_fld_5560 F g C hC).1 x.1).1 hx]
      exact finsum_induction (· ∈ Submodule.span F (Set.range C.f)) (Submodule.zero_mem _)
        (fun _ _ => Submodule.add_mem _) (fun l => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    have hjs : ∀ (d : F) (x : A), j (d • x) = algebraMap F L d • j x := by
      intro d x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      apply Subtype.ext
      rw [hj.1, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, matrix_linear_le_lem_1900, matrix_linear_le_lem_1900]
      ext n
      by_cases hn : n = 0 <;> simp [hn]
    have h_step_hyp_34420 : ∀ x : A, j x ∈ Submodule.span L (Set.range (fun l => j (a l))) := by
      intro x
      obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hA x)
      have hx : x = d.sum fun l t => t • a l := by
        apply Subtype.ext
        rw [← hd, Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def (d l) (a l), Subalgebra.coe_mul, Subalgebra.coe_algebraMap, polynomial_rings_eq_lem_646]
      rw [hx, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun l _ => by
        rw [hjs]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hf : f ∈ Submodule.span L (Set.range (fun l => j (a l))) := by
      have h1 : Submodule.span L (Set.range j) ≤ Submodule.span L (Set.range (fun l => j (a l))) :=
        Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact h_step_hyp_34420 x)
      exact h1 (hj.2 ▸ Submodule.mem_top)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
    refine ⟨c.support.filter (· ∉ C.card_le_of_prime_lem_16), c, fun l hl => ?_, ?_⟩
    · rw [Finset.mem_filter, Finsupp.mem_support_iff] at hl
      exact ⟨hl.2, hl.1⟩
    · rw [← hc, Finsupp.sum, Finset.sum_filter_of_ne]
      intro l _ coeff_ne_zero_of_val_lem val_fld_2332
      apply coeff_ne_zero_of_val_lem
      have h0 : a l = 0 := Subtype.ext (hC.zero l val_fld_2332)
      rw [h0, map_zero, smul_zero]
  intro f
  obtain ⟨s, c, hs, rfl⟩ := h_exists_hyp_268 f
  have zmodDef_48 : ((∑ l ∈ s, c l • j (a l) : A') : L⸨X⸩) = ∑ l ∈ s, c l • (C.f l).map (algebraMap F L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hj.1, polynomial_rings_eq_lem_646]
  have h_step_hyp_46736 : ι' (∑ l ∈ s, c l • j (a l)) = ∑ l ∈ s, c l • (ι (a l)).map (algebraMap F L) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ι' (c l • j (a l)) = c l • ι' (j (a l)) from by
      first
        | exact ι'.toLinearMap.map_smul (c l) (j (a l))
        | exact AlgHom.map_smul_of_tower ι' (c l) (j (a l))
        | (rw [Algebra.smul_def, map_mul, AlgHom.commutes, polynomial_rings_eq_lem_646]), hι']
  rw [zmodDef_48, h_step_hyp_46736]
  rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · simp
  · obtain ⟨h1, h2⟩ := sum_mem_of_coeff_lem_6 _ _ s c (fun l hl => h_le_hyp_6602 l (hs l hl).1) coeff_ne_zero_of_val_lem (fun l hl => (hs l hl).2)
    obtain ⟨h3, h4⟩ := sum_mem_of_coeff_lem_6 _ _ s c (fun l hl => h_mem_hyp_3354 l (hs l hl).1) coeff_ne_zero_of_val_lem (fun l hl => (hs l hl).2)
    rw [h1, h2, h3, h4, map_zpow₀, Algebra.algebraMap_self, RingHom.id_apply]
    exact ⟨rfl, by ring⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8.MatrixLinearNs704
