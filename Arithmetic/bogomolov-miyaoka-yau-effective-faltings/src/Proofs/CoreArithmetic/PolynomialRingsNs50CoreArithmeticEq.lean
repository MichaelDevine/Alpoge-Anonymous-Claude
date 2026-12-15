import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open HahnSeries (single)

private theorem core_arithmetic_eq_lem_25308 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : CoreArithmeticNs2430 R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem core_arithmetic_prop_lem_64 (hL : IdealCoeffStruct) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : CoreArithmeticNs2430 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.MatrixLinearNs62 C' μ Φ) (h₂ : C'.MatrixLinearNs62 C'' ν Ψ) : C.MatrixLinearNs62 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem core_arithmetic_exists_lem_2 (hS : WittSubspaceNs56) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) (h : C.MatrixLinearNs62 C' μ Φ) :
    ∃ Φ', (C.map ρ).MatrixLinearNs62 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((hS.val_fld_4804 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.val_fld_5560 R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h_step_hyp_48670 hcomm⟩

private theorem core_arithmetic_eq_lem_18302 (hS : WittSubspaceNs56) (val_fld_5846 : WittSubspaceStruct264) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : K)) {C : CoreArithmeticNs2430 K g} {C' : ι → CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    (h : C.IsPolynomialRingsExistsPred114 C') : (C.map ρ).IsPolynomialRingsExistsPred114 (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, h_exists_hyp_20⟩ := h.1 a
    have core_arithmetic_eq_lem_15176 : (C' a).CoreArithmeticModelNs := h_exists_hyp_20.1.2.1
    have hm := (hS.val_fld_5560 K g (C' a) core_arithmetic_eq_lem_15176).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((val_fld_5846 K g C hg h_step_hyp_47216 hC).1 _ _ _ h_exists_hyp_20.1).2.2 K' ρ, hm.2.2.1 h_exists_hyp_20.2.1, ?_⟩
    rw [hm.2.1]
    exact h_exists_hyp_20.2.2.map ρ
  · rw [core_arithmetic_eq_lem_25308] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, core_arithmetic_eq_lem_25308]⟩

private theorem core_arithmetic_exists_lem_358 (hS : WittSubspaceNs56) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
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

private theorem core_arithmetic_prop_lem_2382 (hS : WittSubspaceNs56) (h_step_hyp_54146 : ArtinGaloisNs80) (h_step_hyp_7180 : CoreArithmeticNs2390) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_step_hyp_47216 : IsUnit (small g : O)) {C : CoreArithmeticNs2430 K g} {C' : ι → CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) (polynomial_rings_eq_lem_5442 : C.IsPolynomialRingsExistsPred114 C')
    {E : CoreArithmeticNs2430 K g} (hE : E.CoreArithmeticModelNs) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.MatrixLinearNs62 E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : CoreArithmeticNs114 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsCoeffLePred16 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : CoreArithmeticNs2430 O g), D.CoreArithmeticModelNs ∧ (C' a).CoreArithmeticNs2712 ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).PolynomialRingsNs34 := by
  have h_step_hyp_60234 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_hyp_47216.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_step_hyp_60234 hE).1 z hz hzw
  obtain ⟨D₀, h_eq_hyp_3386, h_eq_hyp_6194, -⟩ := h_step_hyp_54146 O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => core_arithmetic_exists_lem_358 hS hg h_step_hyp_47216 hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    h_step_hyp_7180 O K ι g C C' D₀ ν Φ hg h_step_hyp_47216 hC polynomial_rings_eq_lem_5442 h_eq_hyp_3386 ⟨hΦ.1, hΦ.2.trans h_eq_hyp_6194.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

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

private theorem core_arithmetic_exists_lem_1268 (hS : WittSubspaceNs56) {R : Type} [CommRing R] {g : ℕ} {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ}
    (hC : C.CoreArithmeticModelNs) (h : C.CoreArithmeticNs2712 μ C') : ∃ Φ, C.MatrixLinearNs62 C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.val_fld_5560 R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, core_arithmetic_eq_lem_634 hs h ▸ hi⟩

private theorem core_arithmetic_exists_lem_1160 (hS : WittSubspaceNs56) (h_step_hyp_54146 : ArtinGaloisNs80) (h_step_hyp_7180 : CoreArithmeticNs2390) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_step_hyp_47216 : IsUnit (small g : O)) {C : CoreArithmeticNs2430 K g} {C' : ι → CoreArithmeticNs2430 K g} {μ : Kˣ} (hC : C.CoreArithmeticModelNs)
    (polynomial_rings_eq_lem_5442 : C.IsPolynomialRingsExistsPred114 C') (a₀ : ι) (ha₀ : ∀ p ∈ matrixLinearDef_1268 g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : CoreArithmeticNs2430 O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.CoreArithmeticModelNs ∧ (C' a).CoreArithmeticNs2712 μ (D.map (algebraMap O K)) ∧
      C.MatrixLinearNs62 (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, core_arithmetic_eq_lem_15176, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := polynomial_rings_eq_lem_5442.1 a₀
  obtain ⟨E, Φ₂, h_step_hyp_61088, h_step_hyp_53932, h_lt_hyp_2190, -, -, h_le_hyp_8370, -⟩ := (hS.val_fld_5560 K g (C' a₀) core_arithmetic_eq_lem_15176).2.2.2.2.1 μ
  have h_eq_hyp_3718 := hS.val_fld_5560 K g E h_step_hyp_61088
  have hchain : CoreArithmeticNs114 g E.ring E.f := by
    refine ⟨(h_le_hyp_8370 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_eq_hyp_3718.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      IsCoeffLePred16 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (h_eq_hyp_3718.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := h_step_hyp_53932.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ matrixLinearDef_1268 g := by
        simp only [matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := core_arithmetic_prop_lem_2382 hS h_step_hyp_54146 h_step_hyp_7180 hg h_step_hyp_47216 hC polynomial_rings_eq_lem_5442 h_step_hyp_61088
    (by simpa using core_arithmetic_prop_lem_64 hS.val_fld_4804 hΦ₁ h_lt_hyp_2190) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := polynomial_rings_eq_lem_5442.1 a
  obtain ⟨h_step_hyp_51292, h_step_hyp_33626⟩ := core_arithmetic_exists_lem_1268 hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using core_arithmetic_prop_lem_64 hS.val_fld_4804 hΦ₃ h_step_hyp_33626⟩

private theorem core_arithmetic_eq_of_inj_lem_96 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ h_step_hyp_55150 : K →+* FractionRing O', ∀ o, h_step_hyp_55150 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem ideal_mem_lem_250 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (h_step_hyp_55150 : K →+* K') (hcomm : ∀ o, h_step_hyp_55150 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : h_step_hyp_55150 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu

private theorem core_arithmetic_prop_of_ideal_lem_6 (hS : WittSubspaceNs56) (h_step_hyp_33954 : WittSubspaceStruct18) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : CoreArithmeticNs2430 O g} (hD : D.CoreArithmeticModelNs)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : IsCoeffEqZeroPred6 1 Ψ)
    (hy : CoreArithmeticNs114 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (h_step_hyp_56996 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : CoreArithmeticNs2430 (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.CoreArithmeticModelNs ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).MatrixLinearNs62 E ν Θ ∧ ∃ z, CoreArithmeticNs114 g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          IsCoeffLePred16 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_irred_hyp_68⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_mem_hyp_1878 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_irred_hyp_68
  have nat_deg_lt_fld_2 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_irred_hyp_68.ne_zero
  set ν : K'ˣ := (Units.mk0 _ nat_deg_lt_fld_2)⁻¹ with hν
  have h_step_hyp_18752 : algebraMap O' K' π * ν = 1 := by simp [hν, nat_deg_lt_fld_2]
  have hL := hS.val_fld_4804
  obtain ⟨h_step_hyp_19362, h_le_hyp_12496, h_step_hyp_44784⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at h_le_hyp_12496
  obtain ⟨Θ, hΘ, h_eq_hyp_7168⟩ := ((hL K').2 ν).1
  have hT : IsCoeffEqZeroPred6 ν (h_step_hyp_19362.trans Θ) := by
    simpa using (((hL K').2 1).2 h_step_hyp_19362 h_le_hyp_12496).2.1 ν Θ hΘ
  have hX := (hS.val_fld_5560 O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_step_hyp_33954 K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_eq_hyp_7168, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, h_step_hyp_19362.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_irred_hyp_68.not_isUnit, h_step_hyp_18752, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine core_arithmetic_mem_lem_1086 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_step_hyp_44784]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := h_step_hyp_56996 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_mem_hyp_1878]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have deriv_coeff_nat_deg_le_lem_6 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [deriv_coeff_nat_deg_le_lem_6, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_step_hyp_18752, one_pow, mul_one]
        _ = _ := by ring

private theorem core_arithmetic_eq_lem_19632 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem core_arithmetic_eq_lem_22668 : IsMatrixLinearEqPred74 := by
  intro hS val_fld_5846 h_step_hyp_33954 h_step_hyp_15928 h_step_hyp_54146 h_step_hyp_7180 h_step_hyp_38564 O K ι _ _ _ _ _ _ g C C' μ hg h_step_hyp_47216 hC polynomial_rings_eq_lem_5442 hint h_eq_hyp_6070
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, h_step_hyp_36908⟩ := core_arithmetic_exists_lem_1160 hS h_step_hyp_54146 h_step_hyp_7180 hg h_step_hyp_47216 hC polynomial_rings_eq_lem_5442 a₀ ha₀
  by_contra hno
  have h_step_hyp_23802 : (D.map (residue O)).ArtinGaloisNs2700 := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, h_step_hyp_56996⟩ := h_step_hyp_38564 O g D hg h_step_hyp_47216 hD h_step_hyp_23802
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (h_step_hyp_15928 O).2 ((4 * g + 2) ^ 2)
  obtain ⟨h_step_hyp_55150, hcomm⟩ := core_arithmetic_eq_of_inj_lem_96 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_step_hyp_18752, hE, hDE, z, hz, hzw⟩ := core_arithmetic_prop_of_ideal_lem_6 hS h_step_hyp_33954 hD ρ hle hΨ hy h_step_hyp_56996
  have h_le_hyp_6196 : IsUnit (small g : O') := by simpa using h_step_hyp_47216.map ρ
  have h_step_hyp_37578 : IsUnit (small g : K) := by simpa using h_step_hyp_47216.map (algebraMap O K)
  have h_step_hyp_43102 : (D.map (algebraMap O K)).CoreArithmeticModelNs := ((hS.val_fld_5560 O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have h_step_hyp_35444 : (C.map h_step_hyp_55150).CoreArithmeticModelNs := ((hS.val_fld_5560 K g C hC).2.2.2.2.2.1 _ h_step_hyp_55150).1
  obtain ⟨Φ', h_step_hyp_48670⟩ := core_arithmetic_exists_lem_2 hS h_step_hyp_55150 hC h_step_hyp_43102 h_step_hyp_36908
  have mvpoly_poly_coeff_eq_lem_106 : (D.map (algebraMap O K)).map h_step_hyp_55150 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [core_arithmetic_eq_lem_25308]
    congr 1
    exact RingHom.ext hcomm
  rw [mvpoly_poly_coeff_eq_lem_106] at h_step_hyp_48670
  have hCE := core_arithmetic_prop_lem_64 hS.val_fld_4804 h_step_hyp_48670 hDE
  obtain ⟨a', D₃, -, h_step_hyp_448, -⟩ := core_arithmetic_prop_lem_2382 hS h_step_hyp_54146 h_step_hyp_7180 hg h_le_hyp_6196 h_step_hyp_35444
    (core_arithmetic_eq_lem_18302 hS val_fld_5846 h_step_hyp_55150 hg h_step_hyp_37578 hC polynomial_rings_eq_lem_5442) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := h_eq_hyp_6070 a'
  apply hpn
  apply ideal_mem_lem_250 ρ h_step_hyp_55150 hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := h_step_hyp_448.2 p.1 p.2
  rw [core_arithmetic_eq_lem_19632, core_arithmetic_eq_lem_19632, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((h_step_hyp_55150 μ) ^ n * (ν : FractionRing O') ^ n * h_step_hyp_55150 ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((h_step_hyp_55150 μ) ^ n * h_step_hyp_55150 ((C' a').c p.1 n)) := by ring
    _ = (h_step_hyp_55150 μ) ^ n * h_step_hyp_55150 ((C' a').c p.1 n) := by rw [h_step_hyp_18752, one_pow, one_mul]

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
