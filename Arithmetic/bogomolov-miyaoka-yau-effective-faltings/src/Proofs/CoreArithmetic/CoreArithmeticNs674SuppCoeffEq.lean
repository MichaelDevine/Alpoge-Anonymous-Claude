import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.CoreArithmeticNs674
open Genus Genus.PolynomialRingsNs50 Function

variable {K : Type} [Field K]

private lemma supp_coeff_eq_lem_8 (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma core_arithmetic_eq_of_coeff_lem_10 {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have IsSumExistsPred28 : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have h_step_hyp_30152 : y.order = m := le_antisymm hle IsSumExistsPred28
  exact ⟨h_step_hyp_30152, by rw [HahnSeries.leadingCoeff_eq, h_step_hyp_30152, h1]⟩

private lemma supp_coeff_eq_lem_18 (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (supp_coeff_eq_lem_8 y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def sum_exists_lem_8 (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (supp_coeff_eq_lem_18 y u) (supp_coeff_eq_lem_18 z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (supp_coeff_eq_lem_18 y u)).symm

private lemma sum_eq_lem_14 (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    sum_exists_lem_8 u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma sum_mem_of_supp_lem_6 {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma sum_eq_of_supp_lem_12 {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, sum_exists_lem_8 u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    sum_exists_lem_8 u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [sum_mem_of_supp_lem_6 ha, sum_mem_of_supp_lem_6 hb, sum_mem_of_supp_lem_6 ha, sum_mem_of_supp_lem_6 hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma sum_mem_of_coeff_lem_6 {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S card_le_of_prime_lem_16 : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (h_le_hyp_5492 : m ∈ S) (ideal_iff_lem_88 : m ∉ card_le_of_prime_lem_16) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ card_le_of_prime_lem_16 → k ≤ m)
    (hw0 : ∀ k ∈ card_le_of_prime_lem_16, w k = 0)
    (hw : ∀ k ∉ card_le_of_prime_lem_16, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine core_arithmetic_eq_of_coeff_lem_10 (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m ideal_iff_lem_88).1, smul_eq_mul, mul_comm]
    · intro k hk artin_galois_eq_lem_8704
      by_cases hak : a k = 0
      · simp [hak]
      by_cases h_lt_hyp_224 : k ∈ card_le_of_prime_lem_16
      · simp [hw0 k h_lt_hyp_224]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak h_lt_hyp_224) artin_galois_eq_lem_8704
      rw [HahnSeries.coeff_smul, (hw k h_lt_hyp_224).2 _ (by omega), smul_zero]
    · exact fun h => absurd h_le_hyp_5492 h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases h_lt_hyp_224 : k ∈ card_le_of_prime_lem_16
    · simp [hw0 k h_lt_hyp_224]
    have hle := hmax k hk hak h_lt_hyp_224
    rw [HahnSeries.coeff_smul, (hw k h_lt_hyp_224).2 _ (by omega), smul_zero]

theorem core_arithmetic_eq_lem_1772 (cells : ConvexMeasureNs20) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : CoreArithmeticNs2430 F g) (hC : C.CoreArithmeticModelNs) (hCe : C.PolynomialRingsNs34) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : IsDisc g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ IsCoeffEqZeroPred6 μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, h_step_hyp_30152, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  obtain ⟨h_step_hyp_32646, -, -, h_step_hyp_59200, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set polynomialRingsDef_178 := C.map (algebraMap F E) with hCE
  have supp_deg_mem_lem : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have matrix_linear_eq_lem_5150 : ∀ y (hy : y ∈ C.ring), sum_exists_lem_8 u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := supp_coeff_eq_lem_8 y
    have hy' : (⟨y, hy⟩ : C.ring) = ∑ k ∈ hS.toFinset, y.coeff (-(k : ℤ)) • ⟨C.f k, hmem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hb]
      rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (fun k hk => by
        simp only [Set.Finite.coe_toFinset, mem_support] at hk ⊢
        intro h0
        exact hk (by rw [h0, zero_smul]))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    rw [sum_eq_lem_14, hy', map_sum, sum_mem_of_supp_lem_6 (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [supp_deg_mem_lem]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have h_step_hyp_10546 : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have h_coeff_eq_hyp_46 : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, sum_exists_lem_8 u (polynomialRingsDef_178.f l * polynomialRingsDef_178.f m) = u l * u m := fun l m => by
    rw [hCE]
    change sum_exists_lem_8 u ((C.f l).map _ * (C.f m).map _) = _
    rw [← h_step_hyp_10546, matrix_linear_eq_lem_5150 _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have matrix_linear_le_lem_796 : sum_exists_lem_8 u 1 = 1 := by
    conv_lhs => rw [← h_coeff_eq_hyp_46]
    rw [matrix_linear_eq_lem_5150 _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : polynomialRingsDef_178.ring, sum_exists_lem_8 u (x.1 * y.1) = sum_exists_lem_8 u x.1 * sum_exists_lem_8 u y.1 := by
    intro x y
    have hx := ((basis E g polynomialRingsDef_178 h_step_hyp_32646).1 x.1).1 x.2
    have hy := ((basis E g polynomialRingsDef_178 h_step_hyp_32646).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact sum_eq_of_supp_lem_12 hgen (by rw [Set.Finite.coe_toFinset (supp_coeff_eq_lem_8 x.1)])
      (by rw [Set.Finite.coe_toFinset (supp_coeff_eq_lem_8 y.1)])
  let convexMeasureDef_470 : polynomialRingsDef_178.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => sum_exists_lem_8 u f.1
      map_one' := matrix_linear_le_lem_796
      map_mul' := hmul
      map_zero' := map_zero (sum_exists_lem_8 u)
      map_add' := fun x y => map_add (sum_exists_lem_8 u) x.1 y.1
      commutes' := fun r => by
        change sum_exists_lem_8 u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, matrix_linear_le_lem_796] }
  have h_step_hyp_9734 : ∀ f : polynomialRingsDef_178.ring, convexMeasureDef_470 f = sum_exists_lem_8 u f.1 := fun f => rfl
  have h_mem_hyp_704 : ∀ k ∈ C.card_le_of_prime_lem_16, polynomialRingsDef_178.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have h_inj_hyp_240 : ∀ k ∉ C.card_le_of_prime_lem_16, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    core_arithmetic_eq_of_coeff_lem_10 one_ne_zero (by simpa using hC.mvpoly_poly_submodule_exists_lem_28 k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [CoreArithmeticNs2430.c] using this
  have h_step_hyp_50024 : ∀ k ∉ C.card_le_of_prime_lem_16, (polynomialRingsDef_178.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (polynomialRingsDef_178.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(h_inj_hyp_240 k hk).1, (h_inj_hyp_240 k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(h_inj_hyp_240 k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.card_le_of_prime_lem_16, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.card_le_of_prime_lem_16, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := h_step_hyp_30152 ⟨C.f k, hmem k⟩
      simp only [(h_inj_hyp_240 k hk).1, (h_inj_hyp_240 k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have h_step_hyp_28838 : ∀ f : polynomialRingsDef_178.ring, (convexMeasureDef_470 f).order = f.1.order ∧
      (convexMeasureDef_470 f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [h_step_hyp_9734, Units.val_mk0]
    by_cases core_arithmetic_eq_zero_lem_46 : f.1 = 0
    · rw [core_arithmetic_eq_zero_lem_46, map_zero]
      simp
    set S := (supp_coeff_eq_lem_8 f.1).toFinset
    have h_mem_hyp_3302 : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • polynomialRingsDef_178.f k := by
      rw [← sum_mem_of_supp_lem_6 h_mem_hyp_3302]
      exact ((basis E g polynomialRingsDef_178 h_step_hyp_32646).1 f.1).1 f.2
    have h_coeff_hyp : sum_exists_lem_8 u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [sum_eq_lem_14, sum_mem_of_supp_lem_6 h_mem_hyp_3302]
    set T := S.filter fun k => k ∉ C.card_le_of_prime_lem_16
    have hT : T.Nonempty := by
      by_contra hT
      apply core_arithmetic_eq_zero_lem_46
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases h_lt_hyp_224 : k ∈ C.card_le_of_prime_lem_16
      · rw [h_mem_hyp_704 k h_lt_hyp_224, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, h_lt_hyp_224⟩⟩ hT
    have h_le_hyp_7224 := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := h_le_hyp_7224.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.card_le_of_prime_lem_16 → k ≤ T.max' hT := fun k hk _ h_lt_hyp_224 =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, h_lt_hyp_224⟩)
    obtain ⟨h1, h2⟩ := sum_mem_of_coeff_lem_6 one_ne_zero hm h_le_hyp_7224.1 h_le_hyp_7224.2 hmax h_mem_hyp_704 h_step_hyp_50024
    obtain ⟨h3, h4⟩ := sum_mem_of_coeff_lem_6 hμ hm h_le_hyp_7224.1 h_le_hyp_7224.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [h_coeff_hyp, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, h_step_hyp_29754⟩ := (cells.val_fld_5428 E g polynomialRingsDef_178 (Units.mk0 μ hμ) h_step_hyp_32646).2.2 convexMeasureDef_470 h_step_hyp_28838
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := h_step_hyp_29754 ⟨f.1.map (algebraMap F E), h_step_hyp_59200 _ f.2⟩
  rw [h_step_hyp_9734] at h
  rw [← h, matrix_linear_eq_lem_5150 _ f.2]

end Arithmetic2.MilnorWood.PolynomialRingsNs482.CoreArithmeticNs674
