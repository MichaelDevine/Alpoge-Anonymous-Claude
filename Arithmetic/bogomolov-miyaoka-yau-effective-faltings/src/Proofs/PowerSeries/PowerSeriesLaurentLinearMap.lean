import Proofs.General.AuxLemmas912

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.PowerSeriesLaurentNs3
open AuxNs3968 AuxNs3968.AuxNs204 Function

variable {K : Type} [Field K]

private lemma coeff_of_laurent_lem_3 (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma eq_of_laurent_coeff_lem_6 {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have aux_sym_1561 : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have h_step_26621 : y.order = m := le_antisymm hle aux_sym_1561
  exact ⟨h_step_26621, by rw [HahnSeries.leadingCoeff_eq, h_step_26621, h1]⟩

private lemma coeff_of_laurent_lem_5 (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (coeff_of_laurent_lem_3 y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def aux_decl_412 (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (coeff_of_laurent_lem_5 y u) (coeff_of_laurent_lem_5 z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (coeff_of_laurent_lem_5 y u)).symm

private lemma sum_eq_lem_2 (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    aux_decl_412 u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma sum_eq_of_laurent_finset_lem_3 {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma sum_eq_of_laurent_finset_lem_2 {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, aux_decl_412 u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    aux_decl_412 u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [sum_eq_of_laurent_finset_lem_3 ha, sum_eq_of_laurent_finset_lem_3 hb, sum_eq_of_laurent_finset_lem_3 ha, sum_eq_of_laurent_finset_lem_3 hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma sum_eq_of_laurent_finset_lem_4 {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S aux_sym_7455 : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (h_step_19773 : m ∈ S) (aux_sym_6613 : m ∉ aux_sym_7455) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ aux_sym_7455 → k ≤ m)
    (hw0 : ∀ k ∈ aux_sym_7455, w k = 0)
    (hw : ∀ k ∉ aux_sym_7455, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine eq_of_laurent_coeff_lem_6 (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m aux_sym_6613).1, smul_eq_mul, mul_comm]
    · intro k hk aux_sym_9143
      by_cases hak : a k = 0
      · simp [hak]
      by_cases h_step_5822 : k ∈ aux_sym_7455
      · simp [hw0 k h_step_5822]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak h_step_5822) aux_sym_9143
      rw [HahnSeries.coeff_smul, (hw k h_step_5822).2 _ (by omega), smul_zero]
    · exact fun h => absurd h_step_19773 h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases h_step_5822 : k ∈ aux_sym_7455
    · simp [hw0 k h_step_5822]
    have hle := hmax k hk hak h_step_5822
    rw [HahnSeries.coeff_smul, (hw k h_step_5822).2 _ (by omega), smul_zero]

theorem laurent_alg_hom_eq_of_subalgebra_lem (cells : AuxNs66) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : AuxStruct209 F g) (hC : C.AuxNs91) (hCe : C.AuxNs124) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : AuxNs2932 g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ auxDef_8378 μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, h_step_26621, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.aux_sym_10313.aux_sym_9134
  obtain ⟨h_step_28770, -, -, h_step_52382, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set aux_sym_1549 := C.map (algebraMap F E) with hCE
  have aux_sym_2955 : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have aux_sym_4200 : ∀ y (hy : y ∈ C.ring), aux_decl_412 u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := coeff_of_laurent_lem_3 y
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
    rw [sum_eq_lem_2, hy', map_sum, sum_eq_of_laurent_finset_lem_3 (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [aux_sym_2955]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have h_step_9266 : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have h_step_42424 : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, aux_decl_412 u (aux_sym_1549.f l * aux_sym_1549.f m) = u l * u m := fun l m => by
    rw [hCE]
    change aux_decl_412 u ((C.f l).map _ * (C.f m).map _) = _
    rw [← h_step_9266, aux_sym_4200 _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have aux_sym_3753 : aux_decl_412 u 1 = 1 := by
    conv_lhs => rw [← h_step_42424]
    rw [aux_sym_4200 _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : aux_sym_1549.ring, aux_decl_412 u (x.1 * y.1) = aux_decl_412 u x.1 * aux_decl_412 u y.1 := by
    intro x y
    have hx := ((basis E g aux_sym_1549 h_step_28770).1 x.1).1 x.2
    have hy := ((basis E g aux_sym_1549 h_step_28770).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact sum_eq_of_laurent_finset_lem_2 hgen (by rw [Set.Finite.coe_toFinset (coeff_of_laurent_lem_3 x.1)])
      (by rw [Set.Finite.coe_toFinset (coeff_of_laurent_lem_3 y.1)])
  let aux_sym_5913 : aux_sym_1549.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => aux_decl_412 u f.1
      map_one' := aux_sym_3753
      map_mul' := hmul
      map_zero' := map_zero (aux_decl_412 u)
      map_add' := fun x y => map_add (aux_decl_412 u) x.1 y.1
      commutes' := fun r => by
        change aux_decl_412 u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, aux_sym_3753] }
  have h_step_8562 : ∀ f : aux_sym_1549.ring, aux_sym_5913 f = aux_decl_412 u f.1 := fun f => rfl
  have h_step_8549 : ∀ k ∈ C.aux_sym_7455, aux_sym_1549.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have h_step_40333 : ∀ k ∉ C.aux_sym_7455, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    eq_of_laurent_coeff_lem_6 one_ne_zero (by simpa using hC.aux_sym_8234 k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [AuxStruct209.c] using this
  have h_step_44261 : ∀ k ∉ C.aux_sym_7455, (aux_sym_1549.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (aux_sym_1549.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(h_step_40333 k hk).1, (h_step_40333 k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(h_step_40333 k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.aux_sym_7455, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.aux_sym_7455, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := h_step_26621 ⟨C.f k, hmem k⟩
      simp only [(h_step_40333 k hk).1, (h_step_40333 k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have h_step_25479 : ∀ f : aux_sym_1549.ring, (aux_sym_5913 f).order = f.1.order ∧
      (aux_sym_5913 f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [h_step_8562, Units.val_mk0]
    by_cases aux_sym_706 : f.1 = 0
    · rw [aux_sym_706, map_zero]
      simp
    set S := (coeff_of_laurent_lem_3 f.1).toFinset
    have h_step_42936 : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • aux_sym_1549.f k := by
      rw [← sum_eq_of_laurent_finset_lem_3 h_step_42936]
      exact ((basis E g aux_sym_1549 h_step_28770).1 f.1).1 f.2
    have h_step_358 : aux_decl_412 u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [sum_eq_lem_2, sum_eq_of_laurent_finset_lem_3 h_step_42936]
    set T := S.filter fun k => k ∉ C.aux_sym_7455
    have hT : T.Nonempty := by
      by_contra hT
      apply aux_sym_706
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases h_step_5822 : k ∈ C.aux_sym_7455
      · rw [h_step_8549 k h_step_5822, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, h_step_5822⟩⟩ hT
    have h_step_25893 := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := h_step_25893.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.aux_sym_7455 → k ≤ T.max' hT := fun k hk _ h_step_5822 =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, h_step_5822⟩)
    obtain ⟨h1, h2⟩ := sum_eq_of_laurent_finset_lem_4 one_ne_zero hm h_step_25893.1 h_step_25893.2 hmax h_step_8549 h_step_44261
    obtain ⟨h3, h4⟩ := sum_eq_of_laurent_finset_lem_4 hμ hm h_step_25893.1 h_step_25893.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [h_step_358, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, h_step_26292⟩ := (cells.aux_sym_8896 E g aux_sym_1549 (Units.mk0 μ hμ) h_step_28770).2.2 aux_sym_5913 h_step_25479
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := h_step_26292 ⟨f.1.map (algebraMap F E), h_step_52382 _ f.2⟩
  rw [h_step_8562] at h
  rw [← h, aux_sym_4200 _ f.2]

end aux_sym_5167.aux_sym_7962.AuxNs1513.PowerSeriesLaurentNs3
