import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem artin_galois_eq_lem_10350 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem core_arithmetic_eq_lem_25308 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem polynomial_rings_eq_lem_7082 {C₁ C₂ : CoreArithmeticNs2430 R g} (hg : C₁.card_le_of_prime_lem_16 = C₂.card_le_of_prime_lem_16) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [CoreArithmeticNs2430.c] using h

private theorem coeff_sum_lt_lem_8 (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem coeff_sum_mem_lem_14 (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem coeff_sum_eq_zero_lem_20 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem coeff_sum_mem_lem_50 (hS : WittSubspaceNs56) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.val_fld_5560 R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem core_arithmetic_mem_of_inj_lem_6 (hS : WittSubspaceNs56) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := coeff_sum_eq_zero_lem_20 z
  have h_step_hyp_57552 := ((hS.val_fld_5560 R g C hC).2.2.2.2.2.1 R' φ).1
  have h_step_hyp_57312 := coeff_sum_mem_lem_50 hS h_step_hyp_57552 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => core_arithmetic_mem_lem_1086 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) h_step_hyp_57312
  simp only [map_coeff, coeff_sum_mem_lem_14] at h ⊢
  rw [h, map_sum]
  simp [CoreArithmeticNs2430.map]

private theorem core_arithmetic_le_lem_1600 (hS : WittSubspaceNs56) {C₁ C₂ : CoreArithmeticNs2430 R g} (h₂ : C₂.CoreArithmeticModelNs) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.val_fld_5560 R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem core_arithmetic_prop_lem_64 (hS : WittSubspaceNs56) {C₁ C₂ C₂' C₃ : CoreArithmeticNs2430 R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.MatrixLinearNs62 C₂ μ Φ) (h₂ : C₂'.MatrixLinearNs62 C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.MatrixLinearNs62 C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.val_fld_4804 R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem matrix_linear_prop_lem_1214 (hS : WittSubspaceNs56) {C₁ C₂ : CoreArithmeticNs2430 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.MatrixLinearNs62 C₂ μ Φ) : C₂.MatrixLinearNs62 C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.val_fld_4804 R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem core_arithmetic_exists_lem_2 (hS : WittSubspaceNs56) {C₁ C₂ : CoreArithmeticNs2430 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.CoreArithmeticModelNs) (h₂ : C₂.CoreArithmeticModelNs) (h : C₁.MatrixLinearNs62 C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).MatrixLinearNs62 (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h_step_hyp_48670, hy⟩ := (((hS.val_fld_4804 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.val_fld_5560 R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h h_step_hyp_48670 hy, hy⟩

private theorem coeff_eq_zero_lem_222 (hS : WittSubspaceNs56) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (he : C.PolynomialRingsNs34) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.card_le_of_prime_lem_16) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega)
  rw [coeff_sum_mem_lem_50 hS hC hy hN, coeff_sum_mem_lem_14]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [CoreArithmeticNs2430.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem matrix_linear_prop_lem_336 {k : Type} [Field k] (hS : WittSubspaceNs56) {C₁ C₂ : CoreArithmeticNs2430 k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.CoreArithmeticModelNs) (h₂ : C₂.CoreArithmeticModelNs) (he : C₁.PolynomialRingsNs34) (h_step_hyp_30238 : C₂.card_le_of_prime_lem_16 = C₁.card_le_of_prime_lem_16)
    (h : C₁.MatrixLinearNs62 C₂ μ Φ) : C₂.PolynomialRingsNs34 := by
  intro j w hw
  by_contra coeff_ne_zero_of_val_lem
  have hy0 : C₂.f j ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [CoreArithmeticNs2430.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.card_le_of_prime_lem_16
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have h_step_hyp_21172 : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 h_step_hyp_21172))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have IsSumExistsPred28 : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 h_step_hyp_21172) ?_
    rw [hzi]
    exact coeff_eq_zero_lem_222 hS h₁ he hz (h_step_hyp_30238 ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.card_le_of_prime_lem_16 := fun h_mem_hyp_4124 => hy0 (h₂.zero j h_mem_hyp_4124)
    have h0 := h₂.mvpoly_poly_submodule_exists_lem_28 j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem witt_subspace_exists_of_supp_lem {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem core_arithmetic_mem_of_ideal_inj_lem {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsLocalRing O'] [Field L]
    (ρ : O →+* O') (hρ : (maximalIdeal O).map ρ ≤ maximalIdeal O') (σ : O' →+* L) (hσ : Function.Injective σ)
    (τ : K →+* L) (hτ : ∀ x, τ (algebraMap O K x) = σ (ρ x)) {x : K} {y : O'} (hxy : τ x = σ y) :
    x ∈ (algebraMap O K).range := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hu : IsUnit t
  · refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : x⁻¹ * algebraMap O K ↑hu.unit⁻¹ = 1 := by
      rw [← ht, ← map_mul, IsUnit.mul_val_inv, map_one]
    apply mul_left_cancel₀ (inv_ne_zero hx)
    rw [h1, inv_mul_cancel₀ hx]
  · exfalso
    have h_eq_hyp_5982 : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 h_eq_hyp_5982 (IsUnit.of_mul_eq_one _ (hσ h1))

theorem core_arithmetic_eq_lem_2452 : IsCoreArithmeticEqPred628 := by
  intro hS val_fld_5846 h_step_hyp_33954 hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg h_step_hyp_47216 h_step_hyp_35444 polynomial_rings_eq_lem_5442 h_step_hyp_43102 hiso
  classical
  have h_step_hyp_30772 := hS.val_fld_5560
  have val_fld_4704 := hS.val_fld_4804
  set φ := algebraMap O K with h_step_hyp_7710
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have h_ne_zero_hyp_1494 := (h_step_hyp_30772 O g D h_step_hyp_43102).2.2.2.2.2.1 K φ
  have h_eq_hyp_5910 := h_ne_zero_hyp_1494.1
  obtain ⟨D₀, h_step_hyp_49940, h_step_hyp_33256, h_step_hyp_23170⟩ := hM O K g (D.map φ) hg h_eq_hyp_5910
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (h_step_hyp_30772 K g _ h_eq_hyp_5910).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have h_eq_hyp_3332 := ((h_step_hyp_30772 O g D₀ h_step_hyp_49940).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, h_integrable_hyp_104, h_le_hyp_9262, -⟩ := (hE O).1
  have h_ideal_mem_hyp_26 : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    h_le_hyp_9262 ▸ Ideal.mem_map_of_mem ρ hx
  have h_ideal_mem_hyp_46 : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have h_step_hyp_10302 := (h_step_hyp_30772 O g D₀ h_step_hyp_49940).2.2.2.2.2.1 O' ρ
  have h_le_hyp_6196 : IsUnit (small g : O') := by simpa using h_step_hyp_47216.map ρ
  have h_eq_hyp_8514 : ((D₀.map ρ).map (residue O')).PolynomialRingsNs34 := by
    intro j w hw
    have h0 := h_step_hyp_23170 j w hw
    rw [artin_galois_eq_lem_10350, residue_eq_zero_iff] at h0 ⊢
    exact h_ideal_mem_hyp_26 _ h0
  obtain ⟨b, E, ⟨⟨-, h_step_hyp_61088, h_le_hyp_1616, Φ₁, hΦ₁, -⟩, h_le_hyp_8370, h_coeff_hyp_8⟩⟩ := hH O' g (D₀.map ρ) hg h_le_hyp_6196 h_step_hyp_10302.1 h_eq_hyp_8514
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have h_lt_hyp_702 : Function.Injective (σ.comp ρ) := hσ.comp h_integrable_hyp_104
  let τ : K →+* L := IsFractionRing.lift h_lt_hyp_702
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap h_lt_hyp_702
  have h_step_hyp_2684 : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have h_step_hyp_9502 : IsUnit (small g : L) := by simpa using h_le_hyp_6196.map σ
  have h_eq_hyp_8508 := (h_step_hyp_30772 K g C h_step_hyp_35444).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := core_arithmetic_exists_lem_2 hS h_step_hyp_35444 h_eq_hyp_5910 hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [core_arithmetic_eq_lem_25308 D₀ ρ σ, ← h_step_hyp_2684, ← core_arithmetic_eq_lem_25308]
    exact le_antisymm (core_arithmetic_le_lem_1600 hS h_eq_hyp_3332 h_step_hyp_33256.ge τ) (core_arithmetic_le_lem_1600 hS h_eq_hyp_5910 h_step_hyp_33256.le τ)
  obtain ⟨Φ₃, hΦ₃, h_step_hyp_28684⟩ := core_arithmetic_exists_lem_2 hS h_step_hyp_10302.1 h_step_hyp_61088 hΦ₁ σ
  have h_finrank_le_hyp_168 := (h_step_hyp_30772 O' g E h_step_hyp_61088).2.2.2.2.2.1 L σ
  obtain ⟨G, h_step_hyp_59700, h_step_hyp_25874, h_le_hyp_6126, h_step_hyp_33140, -, h_sum_le_hyp_66, h_log_le_hyp_542, -⟩ :=
    (h_step_hyp_30772 L g (E.map σ) h_finrank_le_hyp_168.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have h_step_hyp_55322 : (C.map τ).MatrixLinearNs62 G 1 ((Φ₂.trans Φ₃).trans h_step_hyp_59700) :=
    core_arithmetic_prop_lem_64 hS (core_arithmetic_prop_lem_64 hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) h_step_hyp_33140 rfl (by simp)
  have h_step_hyp_14326 : G.PolynomialRingsNs74 := h_log_le_hyp_542 (h_finrank_le_hyp_168.2.2.1 h_le_hyp_8370)
  obtain ⟨b', hb', -⟩ := (val_fld_5846 L g (C.map τ) hg h_step_hyp_9502 h_eq_hyp_8508.1).2 G _ h_step_hyp_25874 h_step_hyp_55322 h_step_hyp_14326.1
  have h_step_hyp_7156 : IsUnit G.matrix_linear_eq_lem_128 := by rw [h_sum_le_hyp_66, h_finrank_le_hyp_168.2.1]; exact h_coeff_hyp_8.map σ
  obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_5442.2 L τ G.card_le_of_prime_lem_16 b' G ⟨hb', h_step_hyp_14326, h_step_hyp_7156⟩
  obtain ⟨b₀, ⟨⟨-, h_eq_hyp_4094, -, h_step_hyp_51292, h_step_hyp_33626, -⟩, -, -⟩⟩ := polynomial_rings_eq_lem_5442.1 a
  obtain ⟨H, h_step_hyp_10988, h_step_hyp_55882, hHs, h_step_hyp_4396, -⟩ := (h_step_hyp_30772 K g (C' a) h_eq_hyp_4094).2.2.2.2.1 μ
  have h_step_hyp_4864 : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← artin_galois_eq_lem_10350, ← ha, h_le_hyp_6126.2 j w, artin_galois_eq_lem_10350, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', h_mem_hyp_2736, h_step_hyp_15030, -⟩ := (h_step_hyp_30772 K g H h_step_hyp_55882).2.2.2.2.2.2 O φ hφ fun j w =>
    core_arithmetic_mem_of_ideal_inj_lem ρ h_le_hyp_9262.le σ hσ τ hτ (h_step_hyp_4864 j w)
  have h_step_hyp_45658 : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← artin_galois_eq_lem_10350 D' φ, h_step_hyp_15030, h_step_hyp_4864]
  have h_step_hyp_24828 : D'.map ρ = E := by
    refine polynomial_rings_eq_lem_7082 ?_ fun j w => h_step_hyp_45658 j w
    change (D'.map φ).card_le_of_prime_lem_16 = (E.map σ).card_le_of_prime_lem_16
    rw [h_step_hyp_15030, hHs.1]
    change ((C' a).map τ).card_le_of_prime_lem_16 = _
    rw [← ha, h_le_hyp_6126.1]
  obtain ⟨h_step_hyp_61568, h_step_hyp_374, -⟩ := core_arithmetic_exists_lem_2 hS h_step_hyp_10302.1 h_step_hyp_61088 hΦ₁ (residue O')
  have h_exp_eq_hyp_8 : (E.map (residue O')).PolynomialRingsNs34 :=
    matrix_linear_prop_lem_336 hS ((h_step_hyp_30772 O' g _ h_step_hyp_10302.1).2.2.2.2.2.1 _ (residue O')).1
      ((h_step_hyp_30772 O' g E h_step_hyp_61088).2.2.2.2.2.1 _ (residue O')).1 h_eq_hyp_8514 h_le_hyp_1616 h_step_hyp_374
  have h_eq_hyp_8742 : (D'.map (residue O)).PolynomialRingsNs34 := by
    intro j w hw
    have h0 := h_exp_eq_hyp_8 j w hw
    rw [artin_galois_eq_lem_10350, residue_eq_zero_iff, ← h_step_hyp_45658] at h0
    rw [artin_galois_eq_lem_10350, residue_eq_zero_iff]
    exact h_ideal_mem_hyp_46 _ h0
  have h_eq_hyp_4630 := (h_step_hyp_30772 O g D' h_mem_hyp_2736).2.2.2.2.2.1 K φ
  set h_eq_hyp_602 := (Φ.symm.trans h_step_hyp_51292).trans h_step_hyp_10988 with h_step_hyp_25230
  have h_eq_hyp_7612 : (D.map φ).MatrixLinearNs62 (D'.map φ) 1 h_eq_hyp_602 := by
    rw [h_step_hyp_15030]
    exact core_arithmetic_prop_lem_64 hS (core_arithmetic_prop_lem_64 hS (matrix_linear_prop_lem_1214 hS hiso) h_step_hyp_33626 rfl (κ := μ⁻¹) (by simp)) h_step_hyp_4396 rfl (by simp)
  obtain ⟨h_step_hyp_27246, h_eq_hyp_3026, h_step_hyp_60382⟩ := core_arithmetic_exists_lem_2 hS h_eq_hyp_5910 h_eq_hyp_4630.1 h_eq_hyp_7612 τ
  have h_eq_hyp_8262 : (D'.map φ).map τ = E.map σ := by
    rw [core_arithmetic_eq_lem_25308, h_step_hyp_2684, ← core_arithmetic_eq_lem_25308, h_step_hyp_24828]
  have h_eq_hyp_7120 : ((D.map φ).map τ).MatrixLinearNs62 ((D'.map φ).map τ) 1 h_step_hyp_27246 := by simpa using h_eq_hyp_3026
  have h_eq_hyp_2664 : ((D.map φ).map τ).MatrixLinearNs62 ((D'.map φ).map τ) 1 Φ₃ := by
    rw [h_eq_hyp_8262]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have h_eq_hyp_294 : ((D.map φ).map τ).CoreArithmeticModelNs := ((h_step_hyp_30772 K g _ h_eq_hyp_5910).2.2.2.2.2.1 L τ).1
  have h_witt_hyp_18 : h_step_hyp_27246 = Φ₃ := (h_step_hyp_33954 L g _ 1 h_eq_hyp_294).1 _ h_step_hyp_27246 Φ₃ hg h_step_hyp_9502.ne_zero h_eq_hyp_7120 h_eq_hyp_2664
  have hu : ∀ n, (h_eq_hyp_602 (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine core_arithmetic_mem_of_ideal_inj_lem ρ h_le_hyp_9262.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (h_step_hyp_60382 (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (h_step_hyp_28684 (single 1 1))
    simp only [coeff_sum_lt_lem_8, map_coeff] at h1 h2
    rw [← h1, ← h2, h_witt_hyp_18]
  obtain ⟨u, hu'⟩ := witt_subspace_exists_of_supp_lem hφ _ hu
  have h_step_hyp_55768 := h_eq_hyp_7612.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (h_eq_hyp_602 (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, h_step_hyp_55768.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, h_step_hyp_55768.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, h_eventually_hyp_60⟩, -⟩ := hS.val_fld_1160 O 1 u hu1 hu0
  obtain ⟨h_mem_hyp_878, h_step_hyp_56934, h_step_hyp_34810⟩ := (((val_fld_4704 O).2 1).2 Ψ hΨ).2.2.1 K φ
  have h_step_hyp_47680 : h_mem_hyp_878 = h_eq_hyp_602 := by
    have hex := hS.val_fld_1160 K 1 (h_eq_hyp_602 (single 1 1)) (by rw [h_step_hyp_55768.2]; simp) h_step_hyp_55768.1
    refine hex.unique ⟨by simpa using h_step_hyp_56934, ?_⟩ ⟨h_eq_hyp_7612.1, rfl⟩
    rw [← coeff_sum_lt_lem_8 φ, h_step_hyp_34810, h_eventually_hyp_60, hu', coeff_sum_lt_lem_8]
  have h_step_hyp_7650 : ∀ y, (Ψ y).map φ = h_eq_hyp_602 (y.map φ) := fun y => by rw [← h_step_hyp_34810, h_step_hyp_47680]
  refine ⟨a, D', Ψ, h_mem_hyp_2736, h_step_hyp_15030 ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, h_eq_hyp_8742⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply core_arithmetic_mem_of_inj_lem_6 hS h_mem_hyp_2736 hφ
    change (Ψ z).map φ ∈ _
    rw [h_step_hyp_7650, ← h_eq_hyp_7612.2]
    exact Subalgebra.mem_map.2 ⟨_, h_ne_zero_hyp_1494.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply core_arithmetic_mem_of_inj_lem_6 hS h_step_hyp_43102 hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := h_eq_hyp_4630.2.2.2.1 y hy
      rw [← h_eq_hyp_7612.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply h_eq_hyp_602.injective
        rw [← h_step_hyp_7650, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
