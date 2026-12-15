import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.MatrixLinearNs760.MatrixLinearNs1102
open Genus Genus.PolynomialRingsNs50

private theorem ideal_coeff_abs_ne_zero_lem {E : Type} [Field E] (y : E⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Set.mem_Iic]
  by_contra h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem matrix_linear_eq_of_coeff_lem_12 {E : Type} [Field E] {x : E⸨X⸩} {n : ℤ} (h : x.coeff n ≠ 0)
    (hl : ∀ m < n, x.coeff m = 0) : x.order = n := by
  have hx := HahnSeries.ne_zero_of_coeff_ne_zero h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h) (not_lt.mp fun hlt => ?_)
  have h0 := hl _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h0
  exact hx (HahnSeries.leadingCoeff_eq_zero.mp h0)

private def polynomial_rings_mem_lem_2 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • u l

private theorem supp_coeff_eq_lem_24 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • u l).Finite :=
  (ideal_coeff_abs_ne_zero_lem y).subset fun l hl h => hl (by simp only [h, zero_smul])

private theorem combinatorics_graph_eq_lem_6112 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y y' : E⸨X⸩) :
    polynomial_rings_mem_lem_2 u (y + y') = polynomial_rings_mem_lem_2 u y + polynomial_rings_mem_lem_2 u y' := by
  unfold polynomial_rings_mem_lem_2
  rw [← finsum_add_distrib (supp_coeff_eq_lem_24 u y) (supp_coeff_eq_lem_24 u y')]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_add, add_smul]

private theorem convex_measure_eq_of_zmod_lem_578 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (c : E) (y : E⸨X⸩) :
    polynomial_rings_mem_lem_2 u (c • y) = c • polynomial_rings_mem_lem_2 u y := by
  unfold polynomial_rings_mem_lem_2
  rw [smul_finsum' c (supp_coeff_eq_lem_24 u y)]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_smul]

private theorem sum_eq_zero_lem_160 {E : Type} [Field E] (u : ℕ → E⸨X⸩) : polynomial_rings_mem_lem_2 u 0 = 0 := by
  simp [polynomial_rings_mem_lem_2]

private theorem sum_mem_lem_2024 {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ l, N ≤ l → f l = 0) :
    ∑ᶠ l, f l = ∑ l ∈ Finset.range N, f l :=
  finsum_eq_sum_of_support_subset f fun l hl => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (hf l (not_lt.mp h))

private theorem coeff_eq_zero_lem_236 {E : Type} [Field E] (y : E⸨X⸩) (l : ℕ) (hl : (-y.order).toNat < l) :
    y.coeff (-(l : ℤ)) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem coeff_eq_zero_lem_234 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (hu : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0)
    (y : E⸨X⸩) (L : ℕ) (hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0) :
    (∀ n < -(L : ℤ), (polynomial_rings_mem_lem_2 u y).coeff n = 0) ∧
      (polynomial_rings_mem_lem_2 u y).coeff (-(L : ℤ)) = y.coeff (-(L : ℤ)) * (u L).coeff (-(L : ℤ)) := by
  have hsum : polynomial_rings_mem_lem_2 u y = ∑ l ∈ Finset.range (L + 1), y.coeff (-(l : ℤ)) • u l :=
    sum_mem_lem_2024 _ _ fun l hl => by rw [hL l (by omega), zero_smul]
  rw [hsum]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [HahnSeries.coeff_smul, hu l n (by omega), smul_zero]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single L]
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
    · intro l hl coeff_ne_zero_of_val_lem
      rw [Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, hu l (-(L : ℤ)) (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h

private theorem core_arithmetic_eq_of_matrix_lem_852 {F E : Type} [Field F] [Field E] [Algebra F E] (x y : F⸨X⸩) :
    (x * y).map (algebraMap F E) = x.map (algebraMap F E) * y.map (algebraMap F E) :=
  HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)

theorem matrix_linear_eq_lem_8812 (cells : ConvexMeasureNs20) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (hA : CoreArithmeticEchelonNs g A) (ι : A →ₐ[F] E⸨X⸩) (μ : Eˣ)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : E) ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    ∃ Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩, IsCoeffEqZeroPred6 μ Φ ∧ (∀ a : A, Φ (a.1.map (algebraMap F E)) = ι a) ∧
      ∃ C : CoreArithmeticNs2430 E g, C.CoreArithmeticModelNs ∧ C.ring = Algebra.adjoin E (Set.range ι) := by
  classical
  obtain ⟨C, hC, h_exists_hyp_358, hCA⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5536 F g A).1 hA.1 hA.2
  have hbl := cells.core_arithmetic_eq_lem_24118.val_fld_5560 F g C hC
  obtain ⟨h_eq_hyp_4094, -, -, h_step_hyp_55578, -⟩ := hbl.2.2.2.2.2.1 E (algebraMap F E)
  have h_step_hyp_25040 := cells.core_arithmetic_eq_lem_24118.val_fld_5560 E g (C.map (algebraMap F E)) h_eq_hyp_4094
  have hfA : ∀ l, C.f l ∈ A := fun l => by rw [← hCA]; exact Algebra.subset_adjoin ⟨l, rfl⟩
  set ρ := algebraMap F E with hρ
  set b : ℕ → A := fun l => ⟨C.f l, hfA l⟩ with hb
  set u : ℕ → E⸨X⸩ := fun l => ι (b l) with hu
  have h_step_hyp_28350 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C.f l).coeff n = 0 := fun l n hn => by
    have := h_exists_hyp_358 l (n + l) (by omega)
    simpa [CoreArithmeticNs2430.c] using this
  have hf_top : ∀ l ∉ C.card_le_of_prime_lem_16, (C.f l).coeff (-(l : ℤ)) = 1 := fun l hl => by
    simpa using hC.mvpoly_poly_submodule_exists_lem_28 l hl l hl
  have h_step_hyp_38496 : ∀ l ∉ C.card_le_of_prime_lem_16, (C.f l).order = -(l : ℤ) := fun l hl =>
    matrix_linear_eq_of_coeff_lem_12 (by rw [hf_top l hl]; exact one_ne_zero) (h_step_hyp_28350 l)
  have h_mem_hyp_306 : ∀ l ∈ C.card_le_of_prime_lem_16, u l = 0 := fun l hl => by
    have : b l = 0 := Subtype.ext (hC.zero l hl)
    simp only [hu, this, map_zero]
  have h_step_hyp_10152 : ∀ l ∉ C.card_le_of_prime_lem_16, (u l).order = -(l : ℤ) ∧ (u l).leadingCoeff = (μ : E) ^ (-(l : ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hι (b l)
    rw [show ((b l : A) : F⸨X⸩) = C.f l from rfl] at h1 h2
    have hlead : (C.f l).leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_step_hyp_38496 l hl, hf_top l hl]
    refine ⟨h1.trans (h_step_hyp_38496 l hl), ?_⟩
    rw [h2, h_step_hyp_38496 l hl, hlead, map_one, mul_one]
  have h_step_hyp_12978 : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0 := fun l n hn => by
    by_cases hl : l ∈ C.card_le_of_prime_lem_16
    · rw [h_mem_hyp_306 l hl, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(h_step_hyp_10152 l hl).1]; exact hn)
  have h_step_hyp_60924 : ∀ l ∉ C.card_le_of_prime_lem_16, (u l).coeff (-(l : ℤ)) = (μ : E) ^ (-(l : ℤ)) := fun l hl => by
    rw [← (h_step_hyp_10152 l hl).2, HahnSeries.leadingCoeff_eq, (h_step_hyp_10152 l hl).1]
  have halg : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (ρ c) := fun c => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, hρ]
  have h_step_hyp_53712 : ∀ a : A, polynomial_rings_mem_lem_2 u (a.1.map ρ) = ι a := by
    intro a
    set N := (-a.1.order).toNat + 1
    have hz : ∀ l, N ≤ l → a.1.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_eq_zero_lem_236 _ l (by omega)
    have hrep : a = ∑ l ∈ Finset.range N, a.1.coeff (-(l : ℤ)) • b l := by
      apply Subtype.ext
      have h := (hbl.1 a.1).1 (by rw [hCA]; exact a.2)
      rw [sum_mem_lem_2024 _ N fun l hl => by rw [hz l hl, zero_smul]] at h
      refine h.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
        Subalgebra.coe_mul, polynomial_rings_eq_lem_646]
      rfl
    conv_rhs => rw [hrep]
    rw [map_sum, polynomial_rings_mem_lem_2, sum_mem_lem_2024 _ N fun l hl => by simp [hz l hl]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
      map_mul, AlgHom.commutes, HahnSeries.map_coeff, polynomial_rings_eq_lem_646, halg]
  set C' := C.map ρ with hC'
  have h_step_hyp_41464 : ∀ l, C'.f l = (C.f l).map ρ := fun l => rfl
  have h_step_hyp_40464 : ∀ l, polynomial_rings_mem_lem_2 u (C'.f l) = u l := fun l => h_step_hyp_53712 (b l)
  have h_mem_hyp_2074 : ∀ y ∈ C'.ring, y ∈ Submodule.span E (Set.range C'.f) := by
    intro y hy
    have h := (h_step_hyp_25040.1 y).1 hy
    rw [sum_mem_lem_2024 _ ((-y.order).toNat + 1)
      fun l hl => by rw [coeff_eq_zero_lem_236 y l (by omega), zero_smul]] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h_step_hyp_32540 : ∀ l m, polynomial_rings_mem_lem_2 u (C'.f l * C'.f m) = polynomial_rings_mem_lem_2 u (C'.f l) * polynomial_rings_mem_lem_2 u (C'.f m) := by
    intro l m
    rw [h_step_hyp_40464, h_step_hyp_40464, h_step_hyp_41464, h_step_hyp_41464, ← core_arithmetic_eq_of_matrix_lem_852]
    exact (h_step_hyp_53712 (b l * b m)).trans (map_mul ι (b l) (b m))
  have h_submodule_mem_hyp_60 : ∀ y ∈ Submodule.span E (Set.range C'.f), ∀ y' ∈ Submodule.span E (Set.range C'.f),
      polynomial_rings_mem_lem_2 u (y * y') = polynomial_rings_mem_lem_2 u y * polynomial_rings_mem_lem_2 u y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨m, rfl⟩ := hx'
        exact h_step_hyp_32540 l m
      | zero => rw [mul_zero, sum_eq_zero_lem_160, mul_zero]
      | add x' y' _ _ h1 h2 => rw [mul_add, combinatorics_graph_eq_lem_6112, combinatorics_graph_eq_lem_6112, h1, h2, mul_add]
      | smul c x' _ h =>
        rw [polynomial_rings_eq_lem_646, mul_left_comm, ← polynomial_rings_eq_lem_646, ← polynomial_rings_eq_lem_646, convex_measure_eq_of_zmod_lem_578,
          convex_measure_eq_of_zmod_lem_578, h, polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646, mul_left_comm]
    | zero => intro y' _; rw [zero_mul, sum_eq_zero_lem_160, zero_mul]
    | add x x' _ _ h1 h2 =>
      intro y' hy'
      rw [add_mul, combinatorics_graph_eq_lem_6112, combinatorics_graph_eq_lem_6112, h1 y' hy', h2 y' hy', add_mul]
    | smul c x _ h =>
      intro y' hy'
      rw [polynomial_rings_eq_lem_646, mul_assoc, ← polynomial_rings_eq_lem_646, ← polynomial_rings_eq_lem_646, convex_measure_eq_of_zmod_lem_578, convex_measure_eq_of_zmod_lem_578,
        h y' hy', polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646, mul_assoc]
  have h_coeff_eq_hyp_46 : (1 : F⸨X⸩).map ρ = 1 := by ext n; simp [HahnSeries.coeff_one]
  have h_step_hyp_22354 : polynomial_rings_mem_lem_2 u 1 = 1 := by
    have h1 := h_step_hyp_53712 1
    rw [OneMemClass.coe_one, h_coeff_eq_hyp_46, map_one] at h1
    exact h1
  let ι' : C'.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun y => polynomial_rings_mem_lem_2 u y.1
      map_one' := h_step_hyp_22354
      map_mul' := fun y y' => h_submodule_mem_hyp_60 y.1 (h_mem_hyp_2074 y.1 y.2) y'.1 (h_mem_hyp_2074 y'.1 y'.2)
      map_zero' := sum_eq_zero_lem_160 u
      map_add' := fun y y' => combinatorics_graph_eq_lem_6112 u y.1 y'.1
      commutes' := fun c => by
        show polynomial_rings_mem_lem_2 u (algebraMap E E⸨X⸩ c) = algebraMap E E⸨X⸩ c
        rw [← mul_one (algebraMap E E⸨X⸩ c), ← polynomial_rings_eq_lem_646, convex_measure_eq_of_zmod_lem_578, h_step_hyp_22354] }
  have h_step_hyp_23570 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C'.f l).coeff n = 0 := fun l n hn => by
    rw [h_step_hyp_41464, HahnSeries.map_coeff, h_step_hyp_28350 l n hn, map_zero]
  have horder : ∀ y : C'.ring, (ι' y).order = y.1.order ∧
      (ι' y).leadingCoeff = (μ : E) ^ y.1.order * y.1.leadingCoeff := by
    rintro ⟨y, hy⟩
    show (polynomial_rings_mem_lem_2 u y).order = y.order ∧ (polynomial_rings_mem_lem_2 u y).leadingCoeff = (μ : E) ^ y.order * y.leadingCoeff
    by_cases hy0 : y = 0
    · subst hy0
      simp [sum_eq_zero_lem_160]
    have hrep : polynomial_rings_mem_lem_2 C'.f y = y := ((h_step_hyp_25040.1 y).1 hy).symm
    have h_step_hyp_30152 : y.order ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      apply hy0
      rw [← hrep, polynomial_rings_mem_lem_2]
      refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
    set L := (-y.order).toNat with h_log_abs_hyp_20
    have h_lt_hyp_576 : y.order = -(L : ℤ) := by omega
    have hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_eq_zero_lem_236 y l hl
    have hyL : y.coeff (-(L : ℤ)) ≠ 0 := by
      rw [← h_lt_hyp_576, ← HahnSeries.leadingCoeff_eq]
      exact mt HahnSeries.leadingCoeff_eq_zero.mp hy0
    have val_fld_2332 : L ∉ C.card_le_of_prime_lem_16 := by
      intro hg
      obtain ⟨-, hyc⟩ := coeff_eq_zero_lem_234 C'.f h_step_hyp_23570 y L hL
      rw [hrep, h_step_hyp_41464, hC.zero L hg, HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero, mul_zero] at hyc
      exact hyL hyc
    obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, htop⟩ := coeff_eq_zero_lem_234 u h_step_hyp_12978 y L hL
    rw [h_step_hyp_60924 L val_fld_2332] at htop
    have coeff_ne_zero_of_val_lem : (polynomial_rings_mem_lem_2 u y).coeff (-(L : ℤ)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero hyL (zpow_ne_zero _ μ.ne_zero)
    have h_coeff_sum_eq_hyp := matrix_linear_eq_of_coeff_lem_12 coeff_ne_zero_of_val_lem polynomial_rings_le_of_mvpoly_poly_lem_152
    refine ⟨h_coeff_sum_eq_hyp.trans h_lt_hyp_576.symm, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, h_coeff_sum_eq_hyp, htop, HahnSeries.leadingCoeff_eq, h_lt_hyp_576, mul_comm]
  obtain ⟨-, h_step_hyp_52338, h_step_hyp_10000⟩ := cells.val_fld_5428 E g C' μ h_eq_hyp_4094
  obtain ⟨Φ, hΦ, h_step_hyp_42676⟩ := h_step_hyp_10000 ι' horder
  have h_step_hyp_29028 : ∀ a : A, Φ (a.1.map ρ) = ι a := by
    intro a
    have := h_step_hyp_42676 ⟨a.1.map ρ, h_step_hyp_55578 a.1 (by rw [hCA]; exact a.2)⟩
    rw [← h_step_hyp_53712 a]
    exact this.symm
  obtain ⟨C'', h_step_hyp_25352, -, hiso⟩ := h_step_hyp_52338 Φ hΦ
  refine ⟨Φ, hΦ, h_step_hyp_29028, C'', h_step_hyp_25352, ?_⟩
  rw [← hiso.2]
  apply le_antisymm
  · show (Algebra.adjoin E (Set.range C'.f)).map (Φ : E⸨X⸩ →ₐ[E] E⸨X⸩) ≤ _
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨b l, (h_step_hyp_29028 (b l)).symm⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨a.1.map ρ, h_step_hyp_55578 a.1 (by rw [hCA]; exact a.2), h_step_hyp_29028 a⟩

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.MatrixLinearNs760.MatrixLinearNs1102
