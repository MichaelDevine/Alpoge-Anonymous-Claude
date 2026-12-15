module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma zmod_iff_lem_18 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private noncomputable def abelianHeightsDef_158 (L : PeriodPair) (p : ℕ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 : ℂ) * L.ω₁ + x.2 * L.ω₂) / p

private def abelianHeightsDef_362 (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (p : ℤ) ×ˢ Finset.Ico 0 (p : ℤ)).erase (0, 0)

private lemma matrix_linear_eq_lem_13466 {p : ℕ} {a b : ℤ} (ha : a ∈ Finset.Ico 0 (p : ℤ))
    (hb : b ∈ Finset.Ico 0 (p : ℤ)) (h : (p : ℤ) ∣ a - b) : a = b := by
  simp only [Finset.mem_Ico] at ha hb
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

private lemma abelian_heights_eq_lem_1242 {L : PeriodPair} {p : ℕ} (hp : p ≠ 0)
    {x y : ℤ × ℤ} (hx : x ∈ abelianHeightsDef_362 p) (hy : y ∈ abelianHeightsDef_362 p)
    (h : abelianHeightsDef_158 L p x - abelianHeightsDef_158 L p y ∈ L.lattice) : x = y := by
  simp only [abelianHeightsDef_362, Finset.mem_erase, Finset.mem_product] at hx hy
  have e : abelianHeightsDef_158 L p x - abelianHeightsDef_158 L p y =
      (((x.1 - y.1 : ℤ) : ℂ) * L.ω₁ + ((x.2 - y.2 : ℤ) : ℂ) * L.ω₂) / p := by
    simp only [abelianHeightsDef_158]; push_cast; ring
  rw [e, zmod_iff_lem_18 L hp] at h
  exact Prod.ext (matrix_linear_eq_lem_13466 hx.2.1 hy.2.1 h.1) (matrix_linear_eq_lem_13466 hx.2.2 hy.2.2 h.2)

private lemma abelian_heights_exists_lem_8 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) {z : ℂ}
    (hz : (p : ℂ) * z ∈ L.lattice) : z ∈ L.lattice ∨
      ∃ t ∈ (abelianHeightsDef_362 p).image (abelianHeightsDef_158 L p), z - t ∈ L.lattice := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hz
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpz : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set x : ℤ × ℤ := (m % p, n % p) with hx
  have hmem : z - abelianHeightsDef_158 L p x ∈ L.lattice := by
    have complexAnalyticDef_58 : z - abelianHeightsDef_158 L p x =
        (((m - m % p : ℤ) : ℂ) * L.ω₁ + ((n - n % p : ℤ) : ℂ) * L.ω₂) / p := by
      rw [eq_div_iff hp', sub_mul, mul_comm z, ← e]
      simp only [abelianHeightsDef_158, hx]; push_cast; field_simp; ring
    rw [complexAnalyticDef_58, zmod_iff_lem_18 L hp]
    exact ⟨⟨m / p, by rw [Int.emod_def]; ring⟩, ⟨n / p, by rw [Int.emod_def]; ring⟩⟩
  by_cases h0 : x = (0, 0)
  · left
    simpa [h0, abelianHeightsDef_158] using hmem
  · refine Or.inr ⟨_, Finset.mem_image_of_mem _ ?_, hmem⟩
    simp only [abelianHeightsDef_362, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico, hx]
    exact ⟨h0, ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩,
      Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩

theorem abelian_heights_eq_lem_838 : IsAbelianHeightsEqPred822 := by
  classical
  intro hU hG hN hS W p hΔ hp hp3
  have := Fact.mk hp
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, h_surj_hyp_32, h_ne_zero_hyp_34, h_step_hyp_52698⟩ := hG W L hL
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨L', hL', hdisc⟩ := hS L p hp0
  have h_step_hyp_8636 : abelianHeightsDef_48 L = W.Δ := by
    rw [abelianHeightsDef_48, hL.1, hL.2]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  set s₀ := (abelianHeightsDef_362 p).image (abelianHeightsDef_158 L p)
  have witt_subspace_eq_zero_lem_174 : (0 : ℤ) ∈ Finset.Ico 0 (p : ℤ) := by simp [hp.pos]
  have h_sum_hyp_72 : (abelianHeightsDef_362 p).card = p ^ 2 - 1 := by
    rw [abelianHeightsDef_362, Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨witt_subspace_eq_zero_lem_174, witt_subspace_eq_zero_lem_174⟩),
      Finset.card_product, Int.card_Ico, sq]
    simp
  have hcard : s₀.card = p ^ 2 - 1 := by
    rw [Finset.card_image_of_injOn fun x hx y hy h ↦
      abelian_heights_eq_lem_1242 (L := L) hp.ne_zero hx hy (by simp [h]), h_sum_hyp_72]
  have hsub : L.lattice ≤ L'.lattice := fun z hz ↦
    (hL' z).mpr (by simpa using L.lattice.smul_mem (p : ℤ) hz)
  have hmem : ∀ t ∈ s₀, t ∈ L'.lattice ∧ t ∉ L.lattice := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hL' _).mpr (PeriodPair.mem_lattice.mpr ⟨x.1, x.2, ?_⟩), fun h ↦ ?_⟩
    · simp only [abelianHeightsDef_158]; field_simp
    · simp only [abelianHeightsDef_362, Finset.mem_erase, Finset.mem_product] at hx
      rw [abelianHeightsDef_158, zmod_iff_lem_18 L hp.ne_zero] at h
      exact hx.1 (Prod.ext (matrix_linear_eq_lem_13466 hx.2.1 witt_subspace_eq_zero_lem_174 (by simpa using h.1))
        (matrix_linear_eq_lem_13466 hx.2.2 witt_subspace_eq_zero_lem_174 (by simpa using h.2)))
  have hinj : ∀ t ∈ s₀, ∀ t' ∈ s₀, t - t' ∈ L.lattice → t = t' := by
    intro t ht t' ht' h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
    rw [abelian_heights_eq_lem_1242 hp.ne_zero hx hy h]
  have hcover : ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s₀, z - t ∈ L.lattice :=
    fun z hz ↦ abelian_heights_exists_lem_8 L hp.ne_zero ((hL' z).mp hz)
  have heven : Even s₀.card :=
    hcard ▸ Nat.Odd.sub_odd ((hp.odd_of_ne_two (by omega)).pow) odd_one
  have hnorm := hN L L' s₀ hsub heven hmem hinj hcover
  change abelianHeightsDef_48 L' * _ = abelianHeightsDef_48 L ^ _ at hnorm
  rw [hdisc, h_step_hyp_8636, hcard, pow_succ] at hnorm
  have h_eq_hyp_322 : (p : ℂ) ^ 12 * (∏ t ∈ s₀, L.derivWeierstrassP t) ^ 4 = W.Δ ^ (p ^ 2 - 1) :=
    mul_right_cancel₀ hΔ (by linear_combination hnorm)
  have h_inj_hyp_330 : Set.InjOn φ s₀ := fun t ht t' ht' h ↦
    hinj t ht t' ht' ((h_ne_zero_hyp_34 _).mp (by rw [map_sub, h, sub_self]))
  have h_step_hyp_42614 : ∀ t ∈ s₀, twoCubic W ((φ t).xRep 0) = L.derivWeierstrassP t ^ 2 := by
    intro t ht
    rw [h_step_hyp_52698 t (hmem t ht).2, L.derivWeierstrassP_sq t (hmem t ht).2, twoCubic, hL.1, hL.2]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  refine ⟨s₀.image φ, fun T ↦ ?_, by rw [Finset.card_image_of_injOn h_inj_hyp_330, hcard], ?_⟩
  · rw [addOrderOf_eq_prime_iff, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun h ↦ (hmem t ht).2 ((h_ne_zero_hyp_34 t).mp h)⟩
      rw [← map_nsmul, h_ne_zero_hyp_34, nsmul_eq_mul]
      exact (hL' t).mp (hmem t ht).1
    · rintro ⟨hT, val_fld_2864⟩
      obtain ⟨z, rfl⟩ := h_surj_hyp_32 T
      rw [← map_nsmul, h_ne_zero_hyp_34, nsmul_eq_mul] at hT
      obtain hz | ⟨t, ht, hzt⟩ := hcover z ((hL' z).mpr hT)
      · exact absurd ((h_ne_zero_hyp_34 z).mpr hz) val_fld_2864
      · refine ⟨t, ht, ?_⟩
        rw [← sub_eq_zero, ← map_sub, h_ne_zero_hyp_34]
        simpa using neg_mem hzt
  · rw [Finset.prod_image h_inj_hyp_330, Finset.prod_congr rfl fun t ht ↦ by rw [h_step_hyp_42614 t ht]]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow]
    exact h_eq_hyp_322

end Corollaries
