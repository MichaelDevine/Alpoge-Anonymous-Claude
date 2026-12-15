import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs1868
open Genus
open HahnSeries (single)

private theorem core_arithmetic_exists_lem_358 (hS : PolynomialRingsNs50.WittSubspaceNs56) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : O)) {E : CoreArithmeticNs2430 K g} (hE : E.CoreArithmeticModelNs)
    {z : ℕ → K⸨X⸩} (hz : CoreArithmeticNs114 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsCoeffLePred16 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), ConvexMeasureNs78 ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have h_step_hyp_60234 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_hyp_47216.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_step_hyp_60234 hE).1 z hz hzw
  by_cases val_fld_2332 : h ∈ E.card_le_of_prime_lem_16
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h val_fld_2332, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have polynomial_rings_eq_lem_496 : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), polynomial_rings_eq_lem_496, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (core_arithmetic_mem_lem_1086 _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.card_le_of_prime_lem_16 := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.mvpoly_poly_submodule_exists_lem_28 h val_fld_2332 m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl


private theorem core_arithmetic_eq_lem_20822 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    value_2 p (single (-(k : ℤ)) 1) = p k := by
  unfold value_2
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

private theorem core_arithmetic_eq_lem_634 {R : Type} [CommRing R] {g : ℕ} {C C' C'' : CoreArithmeticNs2430 R g} {μ : Rˣ}
    (h' : C.CoreArithmeticNs2712 μ C') (h'' : C.CoreArithmeticNs2712 μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at a b
  rw [a, b]


theorem core_arithmetic_prop_lem_2382 (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) (val_fld_2944 : PolynomialRingsNs2298)
    (val_fld_2018 : WittSubspaceStruct34) (val_fld_3792 : WittSubspaceStruct136)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : O)) {M : SchemesCurvesNs12 K g n}
    {M' : ι → SchemesCurvesNs12 K g n} (hM : M.CoreArithmeticModelNs) (polynomial_rings_eq_lem_5442 : M.IsPolynomialRingsExistsPred114 M') {E : SchemesCurvesNs12 K g n} (hE : E.CoreArithmeticModelNs) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.MatrixLinearNs62 E ν Φ) {z : ℕ → K⸨X⸩} (hz : CoreArithmeticNs114 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsCoeffLePred16 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (zmodDef_48 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : SchemesCurvesNs12 O g n), D.CoreArithmeticModelNs ∧ (M' a).CoreArithmeticNs2712 ν (D.map (algebraMap O K)) := by
  classical
  have hS := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  have h_step_hyp_60234 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_hyp_47216.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.toCoreArithmeticNs2430 hg h_step_hyp_60234 hE.1).1 z hz hzw
  obtain ⟨D₀, h_eq_hyp_3386, h_eq_hyp_6194, -⟩ := core_arithmetic_eq_lem_11594.cells.model O K g E.toCoreArithmeticNs2430 hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => core_arithmetic_exists_lem_358 hS hg h_step_hyp_47216 hE.1 hz hzw h hh)
  have h_eq_hyp_9452 : (D₀.map (algebraMap O K)).CoreArithmeticModelNs :=
    ((hS.val_fld_5560 O g D₀ h_eq_hyp_3386).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.toCoreArithmeticNs2430.MatrixLinearNs62 (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.val_fld_4804 K).1, ?_⟩
    rw [h_eq_hyp_6194]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have matrix_linear_exists_lem_288 : ∀ i, ∃ p₀ : ℕ → O, IsWittSubspacePropPred52 D₀ p₀ ∧
      ∀ j, E.val i j = value_2 (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (core_arithmetic_eq_lem_4442 K g E.toCoreArithmeticNs2430 hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', h_step_hyp_1518⟩, -⟩, h_step_hyp_30842⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl h_eq_hyp_9452 hiso
    have h_step_hyp_50736 : p' (2 * g) = E.val i (2 * g) := by
      have h := h_step_hyp_30842 p' hp' h_step_hyp_1518 (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = value_2 p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [core_arithmetic_eq_lem_20822, core_arithmetic_eq_lem_20822] at h
      exact h.symm
    have hmonic : CoreArithmeticEchelonNs2 (2 * g) (D₀.f (2 * g)) := (hS.val_fld_5560 O g D₀ h_eq_hyp_3386).2.1 (2 * g) le_rfl
    have h_step_hyp_864 : value_2 p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((core_arithmetic_eq_lem_4442 K g _ h_eq_hyp_9452).2 p' hp').2.1 (2 * g)
      change value_2 p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, h_step_hyp_50736]
      exact zmodDef_48 i
    obtain ⟨p₀, hp₀, h_step_hyp_2662⟩ := val_fld_2944 O K g (2 * g) D₀ p' (D₀.f (2 * g)) h_eq_hyp_3386 hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic h_step_hyp_864
    exact ⟨p₀, hp₀, fun j => by rw [h_step_hyp_2662]; exact h_step_hyp_1518 j⟩
  choose P hP hPe using matrix_linear_exists_lem_288
  let D : SchemesCurvesNs12 O g n := ⟨D₀, P⟩
  have h_step_hyp_43102 : D.CoreArithmeticModelNs := ⟨h_eq_hyp_3386, hP⟩
  have h_eq_hyp_8532 : (D.map (algebraMap O K)).CoreArithmeticModelNs := ((val_fld_2018 O g n D hg h_step_hyp_43102).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_le_hyp_2940 : E.MatrixLinearNs62 (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have h_step_hyp_43588 := ((val_fld_2018 K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl h_eq_hyp_8532 h_le_hyp_2940
  rw [mul_one] at h_step_hyp_43588
  obtain ⟨a, D', -, hD', hs, -⟩ := val_fld_3792 O K ι g n M M' D ν _ hg h_step_hyp_47216 hM polynomial_rings_eq_lem_5442 h_step_hyp_43102 h_step_hyp_43588
  exact ⟨a, D', hD', hs⟩

theorem core_arithmetic_exists_lem_1160 (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) (val_fld_2944 : PolynomialRingsNs2298)
    (val_fld_2018 : WittSubspaceStruct34) (val_fld_3792 : WittSubspaceStruct136)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : O)) {M : SchemesCurvesNs12 K g n}
    {M' : ι → SchemesCurvesNs12 K g n} {μ : Kˣ} (hM : M.CoreArithmeticModelNs) (polynomial_rings_eq_lem_5442 : M.IsPolynomialRingsExistsPred114 M') (a₀ : ι)
    (ha₀ : ∀ p ∈ matrixLinearDef_1268 g n, (μ : K) ^ p.mvpolyPolyIdealDef * (M' a₀).wittSubspaceDef_20 p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : SchemesCurvesNs12 O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.CoreArithmeticModelNs ∧ (M' a).CoreArithmeticNs2712 μ (D.map (algebraMap O K)) ∧
      M.MatrixLinearNs62 (D.map (algebraMap O K)) μ Φ := by
  have hS := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  obtain ⟨b, ⟨hcs, core_arithmetic_eq_lem_15176, Φ₁, hΦ₁, -⟩⟩ := polynomial_rings_eq_lem_5442.1 a₀
  obtain ⟨E, Φ₂, h_step_hyp_61088, h_step_hyp_53932, h_lt_hyp_2190, -⟩ := (val_fld_2018 K g n (M' a₀) hg core_arithmetic_eq_lem_15176).2.1 μ
  obtain ⟨E', -, -, h_mem_hyp_1804, -, -, -, h_step_hyp_8434, -⟩ := (hS.val_fld_5560 K g (M' a₀).toCoreArithmeticNs2430 core_arithmetic_eq_lem_15176.1).2.2.2.2.1 μ
  have h_closed_hyp_24 : (M' a₀).toCoreArithmeticNs2430.CoreArithmeticNs2712 μ E.toCoreArithmeticNs2430 := ⟨h_step_hyp_53932.1, fun j w => h_step_hyp_53932.2 (Sum.inl (j, w))⟩
  have h_le_hyp_8370 : E.toCoreArithmeticNs2430.PolynomialRingsNs74 := by
    rw [core_arithmetic_eq_lem_634 h_closed_hyp_24 h_mem_hyp_1804]
    exact h_step_hyp_8434 hcs.2.1
  have h_eq_hyp_3718 := hS.val_fld_5560 K g E.toCoreArithmeticNs2430 h_step_hyp_61088.1
  have hchain : CoreArithmeticNs114 g E.ring E.f :=
    ⟨h_le_hyp_8370.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_eq_hyp_3718.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      IsCoeffLePred16 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (h_eq_hyp_3718.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : WittSubspaceNs16 n) ∈ matrixLinearDef_1268 g n := by
        rw [matrixLinearDef_1268, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := h_step_hyp_53932.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have h_step_hyp_30842 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : WittSubspaceNs16 n) ∈ matrixLinearDef_1268 g n := by
      rw [matrixLinearDef_1268, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := h_step_hyp_53932.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have h_le_hyp_9524 := ((val_fld_2018 K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ core_arithmetic_eq_lem_15176 hΦ₁).2.2.2 E μ Φ₂ h_step_hyp_61088 h_lt_hyp_2190
  rw [one_mul] at h_le_hyp_9524
  obtain ⟨a, D, hD, hDs⟩ := core_arithmetic_prop_lem_2382 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2944 val_fld_2018 val_fld_3792 hg h_step_hyp_47216
    hM polynomial_rings_eq_lem_5442 h_step_hyp_61088 h_le_hyp_9524 hchain hzw h_step_hyp_30842
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := polynomial_rings_eq_lem_5442.1 a
  obtain ⟨M'', h_step_hyp_51292, h_step_hyp_32210, h_le_hyp_1842, h_le_hyp_7962, -⟩ := (val_fld_2018 K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (val_fld_2018 K g n (M' a) hg hv').2.2.1 μ _ _ h_le_hyp_1842 hDs
  subst heq
  have h_step_hyp_43588 := ((val_fld_2018 K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ h_step_hyp_51292 h_step_hyp_32210 h_le_hyp_7962
  rw [one_mul] at h_step_hyp_43588
  exact ⟨a, D, _, hD, hDs, h_step_hyp_43588⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs1868
