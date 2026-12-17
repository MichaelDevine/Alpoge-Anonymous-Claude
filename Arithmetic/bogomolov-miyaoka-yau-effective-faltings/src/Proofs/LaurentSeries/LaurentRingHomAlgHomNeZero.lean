import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open aux_sym_5167.aux_sym_7962.AuxNs3968
open HahnSeries (single)

variable {K : Type} [Field K]

private theorem of_laurent_coeff_lem_4 {y : K⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0) (hlt : ∀ m < n, y.coeff m = 0) :
    y ≠ 0 ∧ y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine ⟨hy, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  exact hy (HahnSeries.coeff_order_eq_zero.mp (hlt _ (not_le.mp h)))

private theorem iff_of_laurent_lem_5 {k : ℕ} {y : K⸨X⸩} :
    AuxNs2916 k y ↔ y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · intro h
    obtain ⟨hy, ho⟩ := of_laurent_coeff_lem_4 (by rw [h.1]; exact one_ne_zero) h.2
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun n hn => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)

private theorem of_laurent_lem_22 {a b : ℕ} {y z : K⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) :
    AuxNs2916 (a + b) (y * z) := by
  rw [iff_of_laurent_lem_5] at hy hz ⊢
  refine ⟨mul_ne_zero hy.1 hz.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy.1 hz.1, hy.2.1, hz.2.1]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hy.2.2, hz.2.2, one_mul]

private theorem of_laurent_lem_20 {a : ℕ} {y : K⸨X⸩} (hy : AuxNs2916 a y) (n : ℕ) : AuxNs2916 (n * a) (y ^ n) := by
  induction n with
  | zero =>
    simpa using (iff_of_laurent_lem_5 (k := 0) (y := (1 : K⸨X⸩))).2
      ⟨one_ne_zero, HahnSeries.order_one, HahnSeries.leadingCoeff_one⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact of_laurent_lem_22 ih hy

private theorem aux_lem_6504 (k : ℕ) : AuxNs2916 k (single (-(k : ℤ)) (1 : K)) :=
  ⟨by simp, fun n hn => by simp [hn.ne]⟩

private theorem eq_zero_of_laurent_coeff_lem_3 (hB : AuxNs4260) {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {y : K⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ n : ℤ, n ≤ 0 → y.coeff n = 0) : y = 0 := by
  rw [((hB K g C hC).1 y).1 hy]
  have hl : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h _ (by omega), zero_smul]
  simp only [hl, finsum_zero]

private theorem of_laurent_lem_16 (hE : AuxNs5107) {g : ℕ} (hg : 0 < g) {C : AuxStruct209 K g} (hC : C.AuxNs91)
    {T : K⸨X⸩} (hT : AuxNs2916 1 T) : T ∉ C.ring := by
  intro h_step_8167
  have hcard := ((hE K g C.ring).2 C hC rfl).2.1
  have hempty : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨T ^ k, C.ring.pow_mem h_step_8167 k, ?_⟩
    rw [((iff_of_laurent_lem_5.1 (of_laurent_lem_20 hT k))).2.1]
    simp
  rw [hempty, Set.encard_empty] at hcard
  exact absurd hcard.symm (by exact_mod_cast hg.ne')

private theorem aux_lem_5488 (hE : AuxNs5107) {g : ℕ} (hg : 0 < g) {C : AuxStruct209 K g} (hC : C.AuxNs91)
    (h_step_21078 : C.aux_sym_9380) : ¬ IsIntegrallyClosed C.ring := by
  obtain ⟨T, hT, aux_sym_5406⟩ := h_step_21078
  intro hic
  let a : C.ring := ⟨T ^ (2 * g), aux_sym_5406 _ le_rfl⟩
  let b : C.ring := ⟨T ^ (2 * g + 1), aux_sym_5406 _ (Nat.le_succ _)⟩
  have hdvd : a ^ (2 * g) ∣ b ^ (2 * g) := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [a, b, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : 2 * g ≠ 0)).1 hdvd
  have hc' : T ^ (2 * g) * T = T ^ (2 * g) * c.1 := by
    have := congrArg Subtype.val hc
    simpa [a, b, pow_succ] using this
  have aux_sym_4786 : T ^ (2 * g) ≠ 0 := pow_ne_zero _ (iff_of_laurent_lem_5.1 hT).1
  have h_step_13241 : T = c.1 := mul_left_cancel₀ aux_sym_4786 hc'
  exact of_laurent_lem_16 hE hg hC hT (h_step_13241 ▸ c.2)

private theorem aux_eq_lem_4717 (hB : AuxNs4260) {g : ℕ} (hg : 0 < g) {C : AuxStruct209 K g} (hC : C.AuxNs91)
    (h2g : ((2 * g : ℕ) : K) ≠ 0) (hN : C.AuxNs285) (hdisc : ∀ p ∈ finsetDef_352 g, C.c p.1 p.2 = 0) {j : ℕ}
    (hj1 : 2 * g ≤ j) (hj2 : j ≤ 4 * g + 1) : C.f j = single (-(j : ℤ)) 1 := by
  set z := C.f j with hz
  set t : K⸨X⸩ := single (-(j : ℤ)) 1 with ht
  have h_step_9658 : AuxNs2916 j z := (hB K g C hC).2.1 j hj1
  set d := z - t with hd
  have hdc : ∀ n : ℤ, n ≤ (4 * g + 2 : ℤ) ^ 2 - j → d.coeff n = 0 := by
    intro n hn
    rw [hd, HahnSeries.coeff_sub]
    rcases lt_trichotomy n (-(j : ℤ)) with hlt | heq | hgt
    · rw [h_step_9658.2 n hlt, (aux_lem_6504 (K := K) j).2 n hlt, sub_zero]
    · rw [heq, h_step_9658.1, (aux_lem_6504 (K := K) j).1, sub_self]
    · have hw : (j, n + j) ∈ finsetDef_352 g := by
        simp only [finsetDef_352, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hj1, hj2⟩, by omega, by omega⟩
      have := hdisc _ hw
      simp only [AuxStruct209.c, add_sub_cancel_right] at this
      rw [← hz] at this
      simp [this, ht, hgt.ne']
  by_contra aux_sym_8036
  have aux_sym_6653 : d ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  set Q := ∑ k ∈ Finset.range (2 * g), z ^ k * t ^ (2 * g - 1 - k) with hQ
  have h_step_12338 : ∀ k ∈ Finset.range (2 * g), AuxNs2916 ((2 * g - 1) * j) (z ^ k * t ^ (2 * g - 1 - k)) := by
    intro k hk
    have := of_laurent_lem_22 (of_laurent_lem_20 h_step_9658 k) (of_laurent_lem_20 (aux_lem_6504 (K := K) j) (2 * g - 1 - k))
    have he : k * j + (2 * g - 1 - k) * j = (2 * g - 1) * j := by
      rw [← add_mul]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    rwa [he] at this
  have h_step_3913 : Q ≠ 0 ∧ Q.order = -(((2 * g - 1) * j : ℕ) : ℤ) := by
    apply of_laurent_coeff_lem_4
    · rw [hQ, HahnSeries.coeff_sum, Finset.sum_congr rfl (fun k hk => (h_step_12338 k hk).1)]
      simpa using h2g
    · intro m hm
      rw [hQ, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k hk => (h_step_12338 k hk).2 m hm)
  have h_step_1033 : C.f (2 * g) ^ j = t ^ (2 * g) := by
    rw [hN.1, ht, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow]
    congr 2
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP : z ^ (2 * g) - C.f (2 * g) ^ j = Q * d := by
    rw [h_step_1033, hQ, hd]
    exact (geom_sum₂_mul z t (2 * g)).symm
  have hmem : z ^ (2 * g) - C.f (2 * g) ^ j ∈ C.ring := by
    have hfm : ∀ i, C.f i ∈ C.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact C.ring.sub_mem (C.ring.pow_mem (hfm j) _) (C.ring.pow_mem (hfm _) _)
  have h_step_12727 : (4 * g + 2 : ℤ) ^ 2 - j < d.order := by
    by_contra h
    exact aux_sym_6653 (HahnSeries.coeff_order_eq_zero.mp (hdc _ (not_lt.mp h)))
  have h_step_24241 : 0 < (Q * d).order := by
    rw [HahnSeries.order_mul h_step_3913.1 aux_sym_6653, h_step_3913.2]
    have hj : ((2 * g - 1) * j : ℕ) + j = 2 * g * j := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : 2 * g * j ≤ 2 * g * (4 * g + 1) := Nat.mul_le_mul_left _ hj2
    have hcast : (((2 * g - 1) * j : ℕ) : ℤ) + j ≤ 2 * g * (4 * g + 1) := by exact_mod_cast hj ▸ hle
    nlinarith
  have h0 := eq_zero_of_laurent_coeff_lem_3 hB hC hmem (fun n hn => by
    rw [hP]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn h_step_24241))
  rw [hP] at h0
  exact mul_ne_zero h_step_3913.1 aux_sym_6653 h0

private theorem aux_lem_11826 (hB : AuxNs4260) {g : ℕ} (hg : 0 < g) {C : AuxStruct209 K g} (hC : C.AuxNs91)
    (h_step_41736 : (small g : K) ≠ 0) (hN : C.AuxNs285) (hdisc : ∀ p ∈ finsetDef_352 g, C.c p.1 p.2 = 0) : C.aux_sym_9380 := by
  have h2g : ((2 * g : ℕ) : K) ≠ 0 := by
    intro h
    apply h_step_41736
    obtain ⟨m, hm⟩ : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    rw [hm, Nat.cast_mul, h, zero_mul]
  refine ⟨single (-1) 1, by simpa using aux_lem_6504 (K := K) 1, fun j hj => ?_⟩
  rw [HahnSeries.single_pow, one_pow]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj2 : j ≤ 4 * g + 1
    · rw [show j • (-1 : ℤ) = -(j : ℤ) by simp, ← aux_eq_lem_4717 hB hg hC h2g hN hdisc hj hj2]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · have h1 := ih (j - 2 * g) (by omega) (by omega)
      have h2 : single (-(2 * g : ℕ) : ℤ) (1 : K) ∈ C.ring := by
        rw [← hN.1]
        exact Algebra.subset_adjoin (Set.mem_range_self _)
      have := C.ring.mul_mem h1 h2
      rw [HahnSeries.single_mul_single, one_mul] at this
      convert this using 3
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast [show 2 * g ≤ j by omega]
      ring

private theorem of_laurent_alg_hom_lem_11 {g : ℕ} {C C' : AuxStruct209 K g} {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hI : C.AuxNs199 C' μ Φ)
    (h_step_21078 : C.aux_sym_9380) : C'.aux_sym_9380 := by
  obtain ⟨T, hT, aux_sym_5406⟩ := h_step_21078
  obtain ⟨hΦ, h_step_35653⟩ := hI
  have hc := hΦ (-((1 : ℕ) : ℤ)) T hT.2
  refine ⟨algebraMap K K⸨X⸩ (μ : K) * Φ T, ⟨?_, fun n hn => ?_⟩, fun j hj => ?_⟩
  · rw [laurent_alg_hom_eq_lem_28, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.2, hT.1, mul_one,
      smul_eq_mul]
    simp
  · rw [laurent_alg_hom_eq_lem_28, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.1 n hn, smul_zero]
  · rw [mul_pow, ← map_pow, ← map_pow, ← h_step_35653]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨T ^ j, aux_sym_5406 j hj, rfl⟩

private theorem eq_of_laurent_ring_hom_lem_13 {L : Type} [Field L] (ρ : K →+* L) (T : K⸨X⸩) (j : ℕ) :
    (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    ext n
    simp only [pow_zero, HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul (ρ : K →ₙ+* L)

private theorem of_ring_hom_lem_62 (hB : AuxNs4260) {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {L : Type} [Field L] (ρ : K →+* L)
    (h_step_21078 : C.aux_sym_9380) : (C.map ρ).aux_sym_9380 := by
  obtain ⟨T, hT, aux_sym_5406⟩ := h_step_21078
  refine ⟨T.map ρ, ⟨by simpa using congrArg ρ hT.1, fun n hn => by simp [hT.2 n hn]⟩, fun j hj => ?_⟩
  rw [← eq_of_laurent_ring_hom_lem_13]
  exact ((hB K g C hC).2.2.2.2.2.1 L ρ).2.2.2.1 _ (aux_sym_5406 j hj)

theorem aux_lem_10695 : auxDef_5275 := by
  intro hS K _ g C hg hC
  exact ⟨aux_lem_5488 hS.aux_sym_9094 hg hC,
    fun h_step_41736 hN hdisc => aux_lem_11826 hS.aux_sym_9134 hg hC h_step_41736 hN hdisc,
    fun _ _ _ hI h_step_21078 => of_laurent_alg_hom_lem_11 hI h_step_21078,
    fun _ _ ρ h_step_21078 => of_ring_hom_lem_62 hS.aux_sym_9134 hC ρ h_step_21078⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
