import Proofs.Measure.MeasurableMeasureIntegral42

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs1905.PowerSeriesLaurentNs7
open AuxNs3968 AuxNs3968.AuxNs204

private theorem coeff_ne_zero_of_laurent_lem_8 {E : Type} [Field E] (y : E⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Set.mem_Iic]
  by_contra h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem of_laurent_coeff_lem_4 {E : Type} [Field E] {x : E⸨X⸩} {n : ℤ} (h : x.coeff n ≠ 0)
    (hl : ∀ m < n, x.coeff m = 0) : x.order = n := by
  have hx := HahnSeries.ne_zero_of_coeff_ne_zero h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h) (not_lt.mp fun hlt => ?_)
  have h0 := hl _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h0
  exact hx (HahnSeries.leadingCoeff_eq_zero.mp h0)

private def aux_sym_113 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • u l

private theorem coeff_of_laurent_lem_7 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • u l).Finite :=
  (coeff_ne_zero_of_laurent_lem_8 y).subset fun l hl h => hl (by simp only [h, zero_smul])

private theorem aux_sym_10549 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y y' : E⸨X⸩) :
    aux_sym_113 u (y + y') = aux_sym_113 u y + aux_sym_113 u y' := by
  unfold aux_sym_113
  rw [← finsum_add_distrib (coeff_of_laurent_lem_7 u y) (coeff_of_laurent_lem_7 u y')]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_add, add_smul]

private theorem aux_sym_9718 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (c : E) (y : E⸨X⸩) :
    aux_sym_113 u (c • y) = c • aux_sym_113 u y := by
  unfold aux_sym_113
  rw [smul_finsum' c (coeff_of_laurent_lem_7 u y)]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_smul]

private theorem aux_sym_6338 {E : Type} [Field E] (u : ℕ → E⸨X⸩) : aux_sym_113 u 0 = 0 := by
  simp [aux_sym_113]

private theorem finset_sum_eq_lem_156 {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ l, N ≤ l → f l = 0) :
    ∑ᶠ l, f l = ∑ l ∈ Finset.range N, f l :=
  finsum_eq_sum_of_support_subset f fun l hl => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (hf l (not_lt.mp h))

private theorem coeff_eq_zero_of_laurent_lem_17 {E : Type} [Field E] (y : E⸨X⸩) (l : ℕ) (hl : (-y.order).toNat < l) :
    y.coeff (-(l : ℤ)) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem coeff_eq_zero_of_laurent_lem_16 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (hu : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0)
    (y : E⸨X⸩) (L : ℕ) (hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0) :
    (∀ n < -(L : ℤ), (aux_sym_113 u y).coeff n = 0) ∧
      (aux_sym_113 u y).coeff (-(L : ℤ)) = y.coeff (-(L : ℤ)) * (u L).coeff (-(L : ℤ)) := by
  have hsum : aux_sym_113 u y = ∑ l ∈ Finset.range (L + 1), y.coeff (-(l : ℤ)) • u l :=
    finset_sum_eq_lem_156 _ _ fun l hl => by rw [hL l (by omega), zero_smul]
  rw [hsum]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [HahnSeries.coeff_smul, hu l n (by omega), smul_zero]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single L]
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
    · intro l hl aux_sym_8036
      rw [Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, hu l (-(L : ℤ)) (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h

private theorem aux_eq_lem_15961 {F E : Type} [Field F] [Field E] [Algebra F E] (x y : F⸨X⸩) :
    (x * y).map (algebraMap F E) = x.map (algebraMap F E) * y.map (algebraMap F E) :=
  HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)

theorem laurent_alg_hom_eq_of_subalgebra_lem_4 (cells : AuxNs66) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (hA : AuxNs923 g A) (ι : A →ₐ[F] E⸨X⸩) (μ : Eˣ)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : E) ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    ∃ Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩, auxDef_8378 μ Φ ∧ (∀ a : A, Φ (a.1.map (algebraMap F E)) = ι a) ∧
      ∃ C : AuxStruct209 E g, C.AuxNs91 ∧ C.ring = Algebra.adjoin E (Set.range ι) := by
  classical
  obtain ⟨C, hC, h_step_44777, hCA⟩ := (cells.aux_sym_10313.aux_sym_9094 F g A).1 hA.1 hA.2
  have hbl := cells.aux_sym_10313.aux_sym_9134 F g C hC
  obtain ⟨h_step_23189, -, -, h_step_49204, -⟩ := hbl.2.2.2.2.2.1 E (algebraMap F E)
  have h_step_22171 := cells.aux_sym_10313.aux_sym_9134 E g (C.map (algebraMap F E)) h_step_23189
  have hfA : ∀ l, C.f l ∈ A := fun l => by rw [← hCA]; exact Algebra.subset_adjoin ⟨l, rfl⟩
  set ρ := algebraMap F E with hρ
  set b : ℕ → A := fun l => ⟨C.f l, hfA l⟩ with hb
  set u : ℕ → E⸨X⸩ := fun l => ι (b l) with hu
  have h_step_25055 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C.f l).coeff n = 0 := fun l n hn => by
    have := h_step_44777 l (n + l) (by omega)
    simpa [AuxStruct209.c] using this
  have hf_top : ∀ l ∉ C.aux_sym_7455, (C.f l).coeff (-(l : ℤ)) = 1 := fun l hl => by
    simpa using hC.aux_sym_8234 l hl l hl
  have h_step_33991 : ∀ l ∉ C.aux_sym_7455, (C.f l).order = -(l : ℤ) := fun l hl =>
    of_laurent_coeff_lem_4 (by rw [hf_top l hl]; exact one_ne_zero) (h_step_25055 l)
  have h_step_3374 : ∀ l ∈ C.aux_sym_7455, u l = 0 := fun l hl => by
    have : b l = 0 := Subtype.ext (hC.zero l hl)
    simp only [hu, this, map_zero]
  have h_step_8938 : ∀ l ∉ C.aux_sym_7455, (u l).order = -(l : ℤ) ∧ (u l).leadingCoeff = (μ : E) ^ (-(l : ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hι (b l)
    rw [show ((b l : A) : F⸨X⸩) = C.f l from rfl] at h1 h2
    have hlead : (C.f l).leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_step_33991 l hl, hf_top l hl]
    refine ⟨h1.trans (h_step_33991 l hl), ?_⟩
    rw [h2, h_step_33991 l hl, hlead, map_one, mul_one]
  have h_step_11446 : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0 := fun l n hn => by
    by_cases hl : l ∈ C.aux_sym_7455
    · rw [h_step_3374 l hl, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(h_step_8938 l hl).1]; exact hn)
  have h_step_53905 : ∀ l ∉ C.aux_sym_7455, (u l).coeff (-(l : ℤ)) = (μ : E) ^ (-(l : ℤ)) := fun l hl => by
    rw [← (h_step_8938 l hl).2, HahnSeries.leadingCoeff_eq, (h_step_8938 l hl).1]
  have halg : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (ρ c) := fun c => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, hρ]
  have h_step_47534 : ∀ a : A, aux_sym_113 u (a.1.map ρ) = ι a := by
    intro a
    set N := (-a.1.order).toNat + 1
    have hz : ∀ l, N ≤ l → a.1.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_eq_zero_of_laurent_lem_17 _ l (by omega)
    have hrep : a = ∑ l ∈ Finset.range N, a.1.coeff (-(l : ℤ)) • b l := by
      apply Subtype.ext
      have h := (hbl.1 a.1).1 (by rw [hCA]; exact a.2)
      rw [finset_sum_eq_lem_156 _ N fun l hl => by rw [hz l hl, zero_smul]] at h
      refine h.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
        Subalgebra.coe_mul, laurent_alg_hom_eq_lem_5]
      rfl
    conv_rhs => rw [hrep]
    rw [map_sum, aux_sym_113, finset_sum_eq_lem_156 _ N fun l hl => by simp [hz l hl]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
      map_mul, AlgHom.commutes, HahnSeries.map_coeff, laurent_alg_hom_eq_lem_5, halg]
  set C' := C.map ρ with hC'
  have h_step_36601 : ∀ l, C'.f l = (C.f l).map ρ := fun l => rfl
  have h_step_35729 : ∀ l, aux_sym_113 u (C'.f l) = u l := fun l => h_step_47534 (b l)
  have h_step_26873 : ∀ y ∈ C'.ring, y ∈ Submodule.span E (Set.range C'.f) := by
    intro y hy
    have h := (h_step_22171.1 y).1 hy
    rw [finset_sum_eq_lem_156 _ ((-y.order).toNat + 1)
      fun l hl => by rw [coeff_eq_zero_of_laurent_lem_17 y l (by omega), zero_smul]] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h_step_28673 : ∀ l m, aux_sym_113 u (C'.f l * C'.f m) = aux_sym_113 u (C'.f l) * aux_sym_113 u (C'.f m) := by
    intro l m
    rw [h_step_35729, h_step_35729, h_step_36601, h_step_36601, ← aux_eq_lem_15961]
    exact (h_step_47534 (b l * b m)).trans (map_mul ι (b l) (b m))
  have h_step_40285 : ∀ y ∈ Submodule.span E (Set.range C'.f), ∀ y' ∈ Submodule.span E (Set.range C'.f),
      aux_sym_113 u (y * y') = aux_sym_113 u y * aux_sym_113 u y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨m, rfl⟩ := hx'
        exact h_step_28673 l m
      | zero => rw [mul_zero, aux_sym_6338, mul_zero]
      | add x' y' _ _ h1 h2 => rw [mul_add, aux_sym_10549, aux_sym_10549, h1, h2, mul_add]
      | smul c x' _ h =>
        rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5, ← laurent_alg_hom_eq_lem_5, aux_sym_9718,
          aux_sym_9718, h, laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5, mul_left_comm]
    | zero => intro y' _; rw [zero_mul, aux_sym_6338, zero_mul]
    | add x x' _ _ h1 h2 =>
      intro y' hy'
      rw [add_mul, aux_sym_10549, aux_sym_10549, h1 y' hy', h2 y' hy', add_mul]
    | smul c x _ h =>
      intro y' hy'
      rw [laurent_alg_hom_eq_lem_5, mul_assoc, ← laurent_alg_hom_eq_lem_5, ← laurent_alg_hom_eq_lem_5, aux_sym_9718, aux_sym_9718,
        h y' hy', laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5, mul_assoc]
  have h_step_42424 : (1 : F⸨X⸩).map ρ = 1 := by ext n; simp [HahnSeries.coeff_one]
  have h_step_19761 : aux_sym_113 u 1 = 1 := by
    have h1 := h_step_47534 1
    rw [OneMemClass.coe_one, h_step_42424, map_one] at h1
    exact h1
  let ι' : C'.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun y => aux_sym_113 u y.1
      map_one' := h_step_19761
      map_mul' := fun y y' => h_step_40285 y.1 (h_step_26873 y.1 y.2) y'.1 (h_step_26873 y'.1 y'.2)
      map_zero' := aux_sym_6338 u
      map_add' := fun y y' => aux_sym_10549 u y.1 y'.1
      commutes' := fun c => by
        show aux_sym_113 u (algebraMap E E⸨X⸩ c) = algebraMap E E⸨X⸩ c
        rw [← mul_one (algebraMap E E⸨X⸩ c), ← laurent_alg_hom_eq_lem_5, aux_sym_9718, h_step_19761] }
  have h_step_20883 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C'.f l).coeff n = 0 := fun l n hn => by
    rw [h_step_36601, HahnSeries.map_coeff, h_step_25055 l n hn, map_zero]
  have horder : ∀ y : C'.ring, (ι' y).order = y.1.order ∧
      (ι' y).leadingCoeff = (μ : E) ^ y.1.order * y.1.leadingCoeff := by
    rintro ⟨y, hy⟩
    show (aux_sym_113 u y).order = y.order ∧ (aux_sym_113 u y).leadingCoeff = (μ : E) ^ y.order * y.leadingCoeff
    by_cases hy0 : y = 0
    · subst hy0
      simp [aux_sym_6338]
    have hrep : aux_sym_113 C'.f y = y := ((h_step_22171.1 y).1 hy).symm
    have h_step_26621 : y.order ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      apply hy0
      rw [← hrep, aux_sym_113]
      refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
    set L := (-y.order).toNat with h_step_47527
    have h_step_15150 : y.order = -(L : ℤ) := by omega
    have hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_eq_zero_of_laurent_lem_17 y l hl
    have hyL : y.coeff (-(L : ℤ)) ≠ 0 := by
      rw [← h_step_15150, ← HahnSeries.leadingCoeff_eq]
      exact mt HahnSeries.leadingCoeff_eq_zero.mp hy0
    have aux_sym_3898 : L ∉ C.aux_sym_7455 := by
      intro hg
      obtain ⟨-, hyc⟩ := coeff_eq_zero_of_laurent_lem_16 C'.f h_step_20883 y L hL
      rw [hrep, h_step_36601, hC.zero L hg, HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero, mul_zero] at hyc
      exact hyL hyc
    obtain ⟨aux_sym_8976, htop⟩ := coeff_eq_zero_of_laurent_lem_16 u h_step_11446 y L hL
    rw [h_step_53905 L aux_sym_3898] at htop
    have aux_sym_8036 : (aux_sym_113 u y).coeff (-(L : ℤ)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero hyL (zpow_ne_zero _ μ.ne_zero)
    have h_step_7433 := of_laurent_coeff_lem_4 aux_sym_8036 aux_sym_8976
    refine ⟨h_step_7433.trans h_step_15150.symm, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, h_step_7433, htop, HahnSeries.leadingCoeff_eq, h_step_15150, mul_comm]
  obtain ⟨-, h_step_46319, h_step_8795⟩ := cells.aux_sym_8896 E g C' μ h_step_23189
  obtain ⟨Φ, hΦ, h_step_37673⟩ := h_step_8795 ι' horder
  have h_step_25662 : ∀ a : A, Φ (a.1.map ρ) = ι a := by
    intro a
    have := h_step_37673 ⟨a.1.map ρ, h_step_49204 a.1 (by rw [hCA]; exact a.2)⟩
    rw [← h_step_47534 a]
    exact this.symm
  obtain ⟨C'', h_step_22421, -, hiso⟩ := h_step_46319 Φ hΦ
  refine ⟨Φ, hΦ, h_step_25662, C'', h_step_22421, ?_⟩
  rw [← hiso.2]
  apply le_antisymm
  · show (Algebra.adjoin E (Set.range C'.f)).map (Φ : E⸨X⸩ →ₐ[E] E⸨X⸩) ≤ _
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨b l, (h_step_25662 (b l)).symm⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨a.1.map ρ, h_step_49204 a.1 (by rw [hCA]; exact a.2), h_step_25662 a⟩

end aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs1905.PowerSeriesLaurentNs7
