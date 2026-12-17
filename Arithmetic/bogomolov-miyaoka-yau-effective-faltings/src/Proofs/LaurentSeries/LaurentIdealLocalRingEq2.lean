import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem eq_of_ring_hom_lem_450 (C : AuxStruct209 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem eq_of_ring_hom_lem_452 (C : AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem aux_eq_lem_15839 {C₁ C₂ : AuxStruct209 R g} (hg : C₁.aux_sym_7455 = C₂.aux_sym_7455) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [AuxStruct209.c] using h

private theorem eq_of_ring_hom_lem_135 (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem coeff_sum_eq_lem_7 (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem coeff_eq_zero_of_laurent_lem_13 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem finset_coeff_eq_of_laurent_lem_3 (hS : AuxNs347) {C : AuxStruct209 R g} (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.aux_sym_9134 R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem mem_of_laurent_ring_hom_lem_5 (hS : AuxNs347) {C : AuxStruct209 R g} (hC : C.AuxNs91) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_13 z
  have h_step_50932 := ((hS.aux_sym_9134 R g C hC).2.2.2.2.2.1 R' φ).1
  have h_step_50723 := finset_coeff_eq_of_laurent_lem_3 hS h_step_50932 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => mem_of_laurent_subalgebra_lem_7 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) h_step_50723
  simp only [map_coeff, coeff_sum_eq_lem_7] at h ⊢
  rw [h, map_sum]
  simp [AuxStruct209.map]

private theorem le_of_ring_hom_lem (hS : AuxNs347) {C₁ C₂ : AuxStruct209 R g} (h₂ : C₂.AuxNs91) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.aux_sym_9134 R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem of_laurent_alg_hom_lem (hS : AuxNs347) {C₁ C₂ C₂' C₃ : AuxStruct209 R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.AuxNs199 C₂ μ Φ) (h₂ : C₂'.AuxNs199 C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.AuxNs199 C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.aux_sym_7914 R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem aux_lem_16657 (hS : AuxNs347) {C₁ C₂ : AuxStruct209 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.AuxNs199 C₂ μ Φ) : C₂.AuxNs199 C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.aux_sym_7914 R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem aux_lem_110 (hS : AuxNs347) {C₁ C₂ : AuxStruct209 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.AuxNs91) (h₂ : C₂.AuxNs91) (h : C₁.AuxNs199 C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).AuxNs199 (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h_step_43071, hy⟩ := (((hS.aux_sym_7914 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.aux_sym_9134 R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h h_step_43071 hy, hy⟩

private theorem coeff_eq_zero_of_laurent_lem_14 (hS : AuxNs347) {C : AuxStruct209 R g} (hC : C.AuxNs91) (he : C.AuxNs124) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.aux_sym_7455) (aux_sym_8976 : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => aux_sym_8976 _ (by omega)
  rw [finset_coeff_eq_of_laurent_lem_3 hS hC hy hN, coeff_sum_eq_lem_7]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [AuxStruct209.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem of_laurent_alg_hom_lem_3 {k : Type} [Field k] (hS : AuxNs347) {C₁ C₂ : AuxStruct209 k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.AuxNs91) (h₂ : C₂.AuxNs91) (he : C₁.AuxNs124) (h_step_26686 : C₂.aux_sym_7455 = C₁.aux_sym_7455)
    (h : C₁.AuxNs199 C₂ μ Φ) : C₂.AuxNs124 := by
  intro j w hw
  by_contra aux_sym_8036
  have hy0 : C₂.f j ≠ 0 := fun h0 => aux_sym_8036 (by rw [AuxStruct209.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero aux_sym_8036
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero aux_sym_8036
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.aux_sym_7455
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have h_step_18726 : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 h_step_18726))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have aux_sym_1561 : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 h_step_18726) ?_
    rw [hzi]
    exact coeff_eq_zero_of_laurent_lem_14 hS h₁ he hz (h_step_26686 ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.aux_sym_7455 := fun h_step_52986 => hy0 (h₂.zero j h_step_52986)
    have h0 := h₂.aux_sym_8234 j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem aux_eq_lem_5312 {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem alg_hom_mem_of_local_ring_ring_hom_lem {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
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
    have h_step_34418 : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 h_step_34418 (IsUnit.of_mul_eq_one _ (hσ h1))

theorem aux_lem_3327 : auxDef_3006 := by
  intro hS aux_sym_9614 h_step_29923 hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg h_step_41736 h_step_31245 aux_sym_8119 h_step_38058 hiso
  classical
  have h_step_27164 := hS.aux_sym_9134
  have aux_sym_7773 := hS.aux_sym_7914
  set φ := algebraMap O K with h_step_6776
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have h_step_41128 := (h_step_27164 O g D h_step_38058).2.2.2.2.2.1 K φ
  have h_step_34034 := h_step_41128.1
  obtain ⟨D₀, h_step_44193, h_step_29301, h_step_20511⟩ := hM O K g (D.map φ) hg h_step_34034
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (h_step_27164 K g _ h_step_34034).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have h_step_18961 := ((h_step_27164 O g D₀ h_step_44193).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, h_step_31008, h_step_33031, -⟩ := (hE O).1
  have h_step_17615 : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    h_step_33031 ▸ Ideal.mem_map_of_mem ρ hx
  have h_step_39466 : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have h_step_9065 := (h_step_27164 O g D₀ h_step_44193).2.2.2.2.2.1 O' ρ
  have h_step_22265 : IsUnit (small g : O') := by simpa using h_step_41736.map ρ
  have h_step_48744 : ((D₀.map ρ).map (residue O')).AuxNs124 := by
    intro j w hw
    have h0 := h_step_20511 j w hw
    rw [eq_of_ring_hom_lem_450, residue_eq_zero_iff] at h0 ⊢
    exact h_step_17615 _ h0
  obtain ⟨b, E, ⟨⟨-, h_step_54047, h_step_6029, Φ₁, hΦ₁, -⟩, h_step_29946, h_step_4186⟩⟩ := hH O' g (D₀.map ρ) hg h_step_22265 h_step_9065.1 h_step_48744
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have h_step_18050 : Function.Injective (σ.comp ρ) := hσ.comp h_step_31008
  let τ : K →+* L := IsFractionRing.lift h_step_18050
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap h_step_18050
  have h_step_2314 : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have h_step_8349 : IsUnit (small g : L) := by simpa using h_step_22265.map σ
  have h_step_48674 := (h_step_27164 K g C h_step_31245).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := aux_lem_110 hS h_step_31245 h_step_34034 hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [eq_of_ring_hom_lem_452 D₀ ρ σ, ← h_step_2314, ← eq_of_ring_hom_lem_452]
    exact le_antisymm (le_of_ring_hom_lem hS h_step_18961 h_step_29301.ge τ) (le_of_ring_hom_lem hS h_step_34034 h_step_29301.le τ)
  obtain ⟨Φ₃, hΦ₃, h_step_25346⟩ := aux_lem_110 hS h_step_9065.1 h_step_54047 hΦ₁ σ
  have h_step_54773 := (h_step_27164 O' g E h_step_54047).2.2.2.2.2.1 L σ
  obtain ⟨G, h_step_52831, h_step_22868, h_step_22058, h_step_29202, -, h_step_26091, h_step_27925, -⟩ :=
    (h_step_27164 L g (E.map σ) h_step_54773.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have h_step_48981 : (C.map τ).AuxNs199 G 1 ((Φ₂.trans Φ₃).trans h_step_52831) :=
    of_laurent_alg_hom_lem hS (of_laurent_alg_hom_lem hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) h_step_29202 rfl (by simp)
  have h_step_12628 : G.AuxNs285 := h_step_27925 (h_step_54773.2.2.1 h_step_29946)
  obtain ⟨b', hb', -⟩ := (aux_sym_9614 L g (C.map τ) hg h_step_8349 h_step_48674.1).2 G _ h_step_22868 h_step_48981 h_step_12628.1
  have h_step_6265 : IsUnit G.aux_sym_211 := by rw [h_step_26091, h_step_54773.2.1]; exact h_step_4186.map σ
  obtain ⟨a, ha⟩ := aux_sym_8119.2 L τ G.aux_sym_7455 b' G ⟨hb', h_step_12628, h_step_6265⟩
  obtain ⟨b₀, ⟨⟨-, h_step_23189, -, h_step_45415, h_step_29617, -⟩, -, -⟩⟩ := aux_sym_8119.1 a
  obtain ⟨H, h_step_9651, h_step_49496, hHs, h_step_3852, -⟩ := (h_step_27164 K g (C' a) h_step_23189).2.2.2.2.1 μ
  have h_step_4272 : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← eq_of_ring_hom_lem_450, ← ha, h_step_22058.2 j w, eq_of_ring_hom_lem_450, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', h_step_35492, h_step_13268, -⟩ := (h_step_27164 K g H h_step_49496).2.2.2.2.2.2 O φ hφ fun j w =>
    alg_hom_mem_of_local_ring_ring_hom_lem ρ h_step_33031.le σ hσ τ hτ (h_step_4272 j w)
  have h_step_40317 : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← eq_of_ring_hom_lem_450 D' φ, h_step_13268, h_step_4272]
  have h_step_21973 : D'.map ρ = E := by
    refine aux_eq_lem_15839 ?_ fun j w => h_step_40317 j w
    change (D'.map φ).aux_sym_7455 = (E.map σ).aux_sym_7455
    rw [h_step_13268, hHs.1]
    change ((C' a).map τ).aux_sym_7455 = _
    rw [← ha, h_step_22058.1]
  obtain ⟨h_step_54479, h_step_288, -⟩ := aux_lem_110 hS h_step_9065.1 h_step_54047 hΦ₁ (residue O')
  have h_step_19626 : (E.map (residue O')).AuxNs124 :=
    of_laurent_alg_hom_lem_3 hS ((h_step_27164 O' g _ h_step_9065.1).2.2.2.2.2.1 _ (residue O')).1
      ((h_step_27164 O' g E h_step_54047).2.2.2.2.2.1 _ (residue O')).1 h_step_48744 h_step_6029 h_step_288
  have h_step_49913 : (D'.map (residue O)).AuxNs124 := by
    intro j w hw
    have h0 := h_step_19626 j w hw
    rw [eq_of_ring_hom_lem_450, residue_eq_zero_iff, ← h_step_40317] at h0
    rw [eq_of_ring_hom_lem_450, residue_eq_zero_iff]
    exact h_step_39466 _ h0
  have h_step_26867 := (h_step_27164 O g D' h_step_35492).2.2.2.2.2.1 K φ
  set h_step_3678 := (Φ.symm.trans h_step_45415).trans h_step_9651 with h_step_22328
  have h_step_43633 : (D.map φ).AuxNs199 (D'.map φ) 1 h_step_3678 := by
    rw [h_step_13268]
    exact of_laurent_alg_hom_lem hS (of_laurent_alg_hom_lem hS (aux_lem_16657 hS hiso) h_step_29617 rfl (κ := μ⁻¹) (by simp)) h_step_3852 rfl (by simp)
  obtain ⟨h_step_24093, h_step_17309, h_step_53444⟩ := aux_lem_110 hS h_step_34034 h_step_26867.1 h_step_43633 τ
  have h_step_47401 : (D'.map φ).map τ = E.map σ := by
    rw [eq_of_ring_hom_lem_452, h_step_2314, ← eq_of_ring_hom_lem_452, h_step_21973]
  have h_step_40958 : ((D.map φ).map τ).AuxNs199 ((D'.map φ).map τ) 1 h_step_24093 := by simpa using h_step_17309
  have h_step_15338 : ((D.map φ).map τ).AuxNs199 ((D'.map φ).map τ) 1 Φ₃ := by
    rw [h_step_47401]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have h_step_1864 : ((D.map φ).map τ).AuxNs91 := ((h_step_27164 K g _ h_step_34034).2.2.2.2.2.1 L τ).1
  have h_step_37797 : h_step_24093 = Φ₃ := (h_step_29923 L g _ 1 h_step_1864).1 _ h_step_24093 Φ₃ hg h_step_8349.ne_zero h_step_40958 h_step_15338
  have hu : ∀ n, (h_step_3678 (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine alg_hom_mem_of_local_ring_ring_hom_lem ρ h_step_33031.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (h_step_53444 (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (h_step_25346 (single 1 1))
    simp only [eq_of_ring_hom_lem_135, map_coeff] at h1 h2
    rw [← h1, ← h2, h_step_37797]
  obtain ⟨u, hu'⟩ := aux_eq_lem_5312 hφ _ hu
  have h_step_49391 := h_step_43633.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (h_step_3678 (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, h_step_49391.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, h_step_49391.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, h_step_11151⟩, -⟩ := hS.aux_sym_2214 O 1 u hu1 hu0
  obtain ⟨h_step_10832, h_step_50385, h_step_30680⟩ := (((aux_sym_7773 O).2 1).2 Ψ hΨ).2.2.1 K φ
  have h_step_42174 : h_step_10832 = h_step_3678 := by
    have hex := hS.aux_sym_2214 K 1 (h_step_3678 (single 1 1)) (by rw [h_step_49391.2]; simp) h_step_49391.1
    refine hex.unique ⟨by simpa using h_step_50385, ?_⟩ ⟨h_step_43633.1, rfl⟩
    rw [← eq_of_ring_hom_lem_135 φ, h_step_30680, h_step_11151, hu', eq_of_ring_hom_lem_135]
  have h_step_6723 : ∀ y, (Ψ y).map φ = h_step_3678 (y.map φ) := fun y => by rw [← h_step_30680, h_step_42174]
  refine ⟨a, D', Ψ, h_step_35492, h_step_13268 ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, h_step_49913⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply mem_of_laurent_ring_hom_lem_5 hS h_step_35492 hφ
    change (Ψ z).map φ ∈ _
    rw [h_step_6723, ← h_step_43633.2]
    exact Subalgebra.mem_map.2 ⟨_, h_step_41128.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply mem_of_laurent_ring_hom_lem_5 hS h_step_38058 hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := h_step_26867.2.2.2.1 y hy
      rw [← h_step_43633.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply h_step_3678.injective
        rw [← h_step_6723, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
