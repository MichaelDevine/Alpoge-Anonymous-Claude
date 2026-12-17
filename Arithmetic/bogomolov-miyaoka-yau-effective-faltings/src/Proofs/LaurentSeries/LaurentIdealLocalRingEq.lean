import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open HahnSeries (single)

private theorem eq_of_ring_hom_lem_452 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : AuxStruct209 R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem of_laurent_alg_hom_lem (hL : auxDef_12298) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : AuxStruct209 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.AuxNs199 C' μ Φ) (h₂ : C'.AuxNs199 C'' ν Ψ) : C.AuxNs199 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem aux_lem_110 (hS : AuxNs347) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : AuxStruct209 R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.AuxNs91) (hC' : C'.AuxNs91) (h : C.AuxNs199 C' μ Φ) :
    ∃ Φ', (C.map ρ).AuxNs199 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h_step_43071, hcomm⟩ := (((hS.aux_sym_7914 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.aux_sym_9134 R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h_step_43071 hcomm⟩

private theorem of_ring_hom_lem_157 (hS : AuxNs347) (aux_sym_9614 : ringHomDef_129) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (h_step_41736 : IsUnit (small g : K)) {C : AuxStruct209 K g} {C' : ι → AuxStruct209 K g} (hC : C.AuxNs91)
    (h : C.ringHomDef_38 C') : (C.map ρ).ringHomDef_38 (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, h_step_2799⟩ := h.1 a
    have aux_sym_6589 : (C' a).AuxNs91 := h_step_2799.1.2.1
    have hm := (hS.aux_sym_9134 K g (C' a) aux_sym_6589).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((aux_sym_9614 K g C hg h_step_41736 hC).1 _ _ _ h_step_2799.1).2.2 K' ρ, hm.2.2.1 h_step_2799.2.1, ?_⟩
    rw [hm.2.1]
    exact h_step_2799.2.2.map ρ
  · rw [eq_of_ring_hom_lem_452] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, eq_of_ring_hom_lem_452]⟩

private theorem alg_hom_ne_of_laurent_lem (hS : AuxNs347) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (h_step_41736 : IsUnit (small g : O)) {E : AuxStruct209 K g} (hE : E.AuxNs91)
    {z : ℕ → K⸨X⸩} (hz : AuxNs232 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), AuxNs381 ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have h_step_53313 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_41736.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_step_53313 hE).1 z hz hzw
  by_cases aux_sym_3898 : h ∈ E.aux_sym_7455
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h aux_sym_3898, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have aux_sym_989 : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), aux_sym_989, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (mem_of_laurent_subalgebra_lem_7 _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.aux_sym_7455 := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.aux_sym_8234 h aux_sym_3898 m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl

private theorem alg_hom_exists_of_laurent_lem (hS : AuxNs347) (h_step_47929 : AuxNs400) (h_step_6291 : AuxNs4074) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_step_41736 : IsUnit (small g : O)) {C : AuxStruct209 K g} {C' : ι → AuxStruct209 K g} (hC : C.AuxNs91) (aux_sym_8119 : C.ringHomDef_38 C')
    {E : AuxStruct209 K g} (hE : E.AuxNs91) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.AuxNs199 E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : AuxNs232 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : AuxStruct209 O g), D.AuxNs91 ∧ (C' a).AuxNs4645 ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).AuxNs124 := by
  have h_step_53313 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_41736.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_step_53313 hE).1 z hz hzw
  obtain ⟨D₀, h_step_19176, h_step_35653, -⟩ := h_step_47929 O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => alg_hom_ne_of_laurent_lem hS hg h_step_41736 hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    h_step_6291 O K ι g C C' D₀ ν Φ hg h_step_41736 hC aux_sym_8119 h_step_19176 ⟨hΦ.1, hΦ.2.trans h_step_35653.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

private theorem aux_eq_lem_504 {R : Type} [CommRing R] {g : ℕ} {C C' C'' : AuxStruct209 R g} {μ : Rˣ}
    (h' : C.AuxNs4645 μ C') (h'' : C.AuxNs4645 μ C'') : C' = C'' := by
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
  simp only [AuxStruct209.c, add_sub_cancel_right] at a b
  rw [a, b]

private theorem aux_exists_lem_535 (hS : AuxNs347) {R : Type} [CommRing R] {g : ℕ} {C C' : AuxStruct209 R g} {μ : Rˣ}
    (hC : C.AuxNs91) (h : C.AuxNs4645 μ C') : ∃ Φ, C.AuxNs199 C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.aux_sym_9134 R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, aux_eq_lem_504 hs h ▸ hi⟩

private theorem laurent_alg_hom_exists_lem_2 (hS : AuxNs347) (h_step_47929 : AuxNs400) (h_step_6291 : AuxNs4074) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_step_41736 : IsUnit (small g : O)) {C : AuxStruct209 K g} {C' : ι → AuxStruct209 K g} {μ : Kˣ} (hC : C.AuxNs91)
    (aux_sym_8119 : C.ringHomDef_38 C') (a₀ : ι) (ha₀ : ∀ p ∈ finsetDef_352 g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : AuxStruct209 O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.AuxNs91 ∧ (C' a).AuxNs4645 μ (D.map (algebraMap O K)) ∧
      C.AuxNs199 (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, aux_sym_6589, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := aux_sym_8119.1 a₀
  obtain ⟨E, Φ₂, h_step_54047, h_step_47734, h_step_53596, -, -, h_step_29946, -⟩ := (hS.aux_sym_9134 K g (C' a₀) aux_sym_6589).2.2.2.2.1 μ
  have h_step_21099 := hS.aux_sym_9134 K g E h_step_54047
  have hchain : AuxNs232 g E.ring E.f := by
    refine ⟨(h_step_29946 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_step_21099.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      laurentCoeffDef_5 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (h_step_21099.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := h_step_47734.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ finsetDef_352 g := by
        simp only [finsetDef_352, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := alg_hom_exists_of_laurent_lem hS h_step_47929 h_step_6291 hg h_step_41736 hC aux_sym_8119 h_step_54047
    (by simpa using of_laurent_alg_hom_lem hS.aux_sym_7914 hΦ₁ h_step_53596) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := aux_sym_8119.1 a
  obtain ⟨h_step_45415, h_step_29617⟩ := aux_exists_lem_535 hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using of_laurent_alg_hom_lem hS.aux_sym_7914 hΦ₃ h_step_29617⟩

private theorem localization_ring_hom_eq_lem_3 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ h_step_48819 : K →+* FractionRing O', ∀ o, h_step_48819 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem alg_hom_mem_of_ring_hom_lem_3 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (h_step_48819 : K →+* K') (hcomm : ∀ o, h_step_48819 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : h_step_48819 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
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

private theorem localization_alg_hom_eq_of_laurent_lem (hS : AuxNs347) (h_step_29923 : laurentAlgHomDef_4) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : AuxStruct209 O g} (hD : D.AuxNs91)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : auxDef_8378 1 Ψ)
    (hy : AuxNs232 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (h_step_50446 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : AuxStruct209 (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.AuxNs91 ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).AuxNs199 E ν Θ ∧ ∃ z, AuxNs232 g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          laurentCoeffDef_5 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_step_40188⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_step_23770 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_step_40188
  have aux_sym_5293 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_step_40188.ne_zero
  set ν : K'ˣ := (Units.mk0 _ aux_sym_5293)⁻¹ with hν
  have h_step_16563 : algebraMap O' K' π * ν = 1 := by simp [hν, aux_sym_5293]
  have hL := hS.aux_sym_7914
  obtain ⟨h_step_17131, h_step_44832, h_step_39535⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at h_step_44832
  obtain ⟨Θ, hΘ, h_step_41210⟩ := ((hL K').2 ν).1
  have hT : auxDef_8378 ν (h_step_17131.trans Θ) := by
    simpa using (((hL K').2 1).2 h_step_17131 h_step_44832).2.1 ν Θ hΘ
  have hX := (hS.aux_sym_9134 O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_step_29923 K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_step_41210, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, h_step_17131.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_step_40188.not_isUnit, h_step_16563, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine mem_of_laurent_subalgebra_lem_7 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_step_39535]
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
        have := h_step_50446 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_step_23770]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have aux_sym_5406 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [aux_sym_5406, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_step_16563, one_pow, mul_one]
        _ = _ := by ring

private theorem eq_of_ring_hom_lem_345 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : AuxStruct209 R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem aux_lem_29313 : auxDef_754 := by
  intro hS aux_sym_9614 h_step_29923 h_step_14043 h_step_47929 h_step_6291 h_step_34044 O K ι _ _ _ _ _ _ g C C' μ hg h_step_41736 hC aux_sym_8119 hint h_step_34892
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, h_step_32580⟩ := laurent_alg_hom_exists_lem_2 hS h_step_47929 h_step_6291 hg h_step_41736 hC aux_sym_8119 a₀ ha₀
  by_contra hno
  have h_step_21078 : (D.map (residue O)).aux_sym_9380 := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, h_step_50446⟩ := h_step_34044 O g D hg h_step_41736 hD h_step_21078
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (h_step_14043 O).2 ((4 * g + 2) ^ 2)
  obtain ⟨h_step_48819, hcomm⟩ := localization_ring_hom_eq_lem_3 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_step_16563, hE, hDE, z, hz, hzw⟩ := localization_alg_hom_eq_of_laurent_lem hS h_step_29923 hD ρ hle hΨ hy h_step_50446
  have h_step_22265 : IsUnit (small g : O') := by simpa using h_step_41736.map ρ
  have h_step_33168 : IsUnit (small g : K) := by simpa using h_step_41736.map (algebraMap O K)
  have h_step_38058 : (D.map (algebraMap O K)).AuxNs91 := ((hS.aux_sym_9134 O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have h_step_31245 : (C.map h_step_48819).AuxNs91 := ((hS.aux_sym_9134 K g C hC).2.2.2.2.2.1 _ h_step_48819).1
  obtain ⟨Φ', h_step_43071⟩ := aux_lem_110 hS h_step_48819 hC h_step_38058 h_step_32580
  have aux_sym_5060 : (D.map (algebraMap O K)).map h_step_48819 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [eq_of_ring_hom_lem_452]
    congr 1
    exact RingHom.ext hcomm
  rw [aux_sym_5060] at h_step_43071
  have hCE := of_laurent_alg_hom_lem hS.aux_sym_7914 h_step_43071 hDE
  obtain ⟨a', D₃, -, h_step_351, -⟩ := alg_hom_exists_of_laurent_lem hS h_step_47929 h_step_6291 hg h_step_22265 h_step_31245
    (of_ring_hom_lem_157 hS aux_sym_9614 h_step_48819 hg h_step_33168 hC aux_sym_8119) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := h_step_34892 a'
  apply hpn
  apply alg_hom_mem_of_ring_hom_lem_3 ρ h_step_48819 hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := h_step_351.2 p.1 p.2
  rw [eq_of_ring_hom_lem_345, eq_of_ring_hom_lem_345, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((h_step_48819 μ) ^ n * (ν : FractionRing O') ^ n * h_step_48819 ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((h_step_48819 μ) ^ n * h_step_48819 ((C' a').c p.1 n)) := by ring
    _ = (h_step_48819 μ) ^ n * h_step_48819 ((C' a').c p.1 n) := by rw [h_step_16563, one_pow, one_mul]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
