module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

private lemma complex_iff_lem_14 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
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

private noncomputable def complexDef_110 (L : PeriodPair) (p : ℕ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 : ℂ) * L.ω₁ + x.2 * L.ω₂) / p

private def finsetDef_179 (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (p : ℤ) ×ˢ Finset.Ico 0 (p : ℤ)).erase (0, 0)

private lemma aux_eq_lem_15941 {p : ℕ} {a b : ℤ} (ha : a ∈ Finset.Ico 0 (p : ℤ))
    (hb : b ∈ Finset.Ico 0 (p : ℤ)) (h : (p : ℤ) ∣ a - b) : a = b := by
  simp only [Finset.mem_Ico] at ha hb
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

private lemma aux_eq_lem_6284 {L : PeriodPair} {p : ℕ} (hp : p ≠ 0)
    {x y : ℤ × ℤ} (hx : x ∈ finsetDef_179 p) (hy : y ∈ finsetDef_179 p)
    (h : complexDef_110 L p x - complexDef_110 L p y ∈ L.lattice) : x = y := by
  simp only [finsetDef_179, Finset.mem_erase, Finset.mem_product] at hx hy
  have e : complexDef_110 L p x - complexDef_110 L p y =
      (((x.1 - y.1 : ℤ) : ℂ) * L.ω₁ + ((x.2 - y.2 : ℤ) : ℂ) * L.ω₂) / p := by
    simp only [complexDef_110]; push_cast; ring
  rw [e, complex_iff_lem_14 L hp] at h
  exact Prod.ext (aux_eq_lem_15941 hx.2.1 hy.2.1 h.1) (aux_eq_lem_15941 hx.2.2 hy.2.2 h.2)

private lemma aux_sym_888 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) {z : ℂ}
    (hz : (p : ℂ) * z ∈ L.lattice) : z ∈ L.lattice ∨
      ∃ t ∈ (finsetDef_179 p).image (complexDef_110 L p), z - t ∈ L.lattice := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hz
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpz : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set x : ℤ × ℤ := (m % p, n % p) with hx
  have hmem : z - complexDef_110 L p x ∈ L.lattice := by
    have aux_sym_3994 : z - complexDef_110 L p x =
        (((m - m % p : ℤ) : ℂ) * L.ω₁ + ((n - n % p : ℤ) : ℂ) * L.ω₂) / p := by
      rw [eq_div_iff hp', sub_mul, mul_comm z, ← e]
      simp only [complexDef_110, hx]; push_cast; field_simp; ring
    rw [aux_sym_3994, complex_iff_lem_14 L hp]
    exact ⟨⟨m / p, by rw [Int.emod_def]; ring⟩, ⟨n / p, by rw [Int.emod_def]; ring⟩⟩
  by_cases h0 : x = (0, 0)
  · left
    simpa [h0, complexDef_110] using hmem
  · refine Or.inr ⟨_, Finset.mem_image_of_mem _ ?_, hmem⟩
    simp only [finsetDef_179, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico, hx]
    exact ⟨h0, ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩,
      Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩

theorem aux_lem_8585 : auxDef_9965 := by
  classical
  intro hU hG hN hS W p hΔ hp hp3
  have := Fact.mk hp
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, h_step_22458, h_step_1004, h_step_46656⟩ := hG W L hL
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨L', hL', hdisc⟩ := hS L p hp0
  have h_step_7600 : complexDef_31 L = W.Δ := by
    rw [complexDef_31, hL.1, hL.2]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  set s₀ := (finsetDef_179 p).image (complexDef_110 L p)
  have aux_sym_6647 : (0 : ℤ) ∈ Finset.Ico 0 (p : ℤ) := by simp [hp.pos]
  have h_step_12206 : (finsetDef_179 p).card = p ^ 2 - 1 := by
    rw [finsetDef_179, Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨aux_sym_6647, aux_sym_6647⟩),
      Finset.card_product, Int.card_Ico, sq]
    simp
  have hcard : s₀.card = p ^ 2 - 1 := by
    rw [Finset.card_image_of_injOn fun x hx y hy h ↦
      aux_eq_lem_6284 (L := L) hp.ne_zero hx hy (by simp [h]), h_step_12206]
  have hsub : L.lattice ≤ L'.lattice := fun z hz ↦
    (hL' z).mpr (by simpa using L.lattice.smul_mem (p : ℤ) hz)
  have hmem : ∀ t ∈ s₀, t ∈ L'.lattice ∧ t ∉ L.lattice := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hL' _).mpr (PeriodPair.mem_lattice.mpr ⟨x.1, x.2, ?_⟩), fun h ↦ ?_⟩
    · simp only [complexDef_110]; field_simp
    · simp only [finsetDef_179, Finset.mem_erase, Finset.mem_product] at hx
      rw [complexDef_110, complex_iff_lem_14 L hp.ne_zero] at h
      exact hx.1 (Prod.ext (aux_eq_lem_15941 hx.2.1 aux_sym_6647 (by simpa using h.1))
        (aux_eq_lem_15941 hx.2.2 aux_sym_6647 (by simpa using h.2)))
  have hinj : ∀ t ∈ s₀, ∀ t' ∈ s₀, t - t' ∈ L.lattice → t = t' := by
    intro t ht t' ht' h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
    rw [aux_eq_lem_6284 hp.ne_zero hx hy h]
  have hcover : ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s₀, z - t ∈ L.lattice :=
    fun z hz ↦ aux_sym_888 L hp.ne_zero ((hL' z).mp hz)
  have heven : Even s₀.card :=
    hcard ▸ Nat.Odd.sub_odd ((hp.odd_of_ne_two (by omega)).pow) odd_one
  have hnorm := hN L L' s₀ hsub heven hmem hinj hcover
  change complexDef_31 L' * _ = complexDef_31 L ^ _ at hnorm
  rw [hdisc, h_step_7600, hcard, pow_succ] at hnorm
  have h_step_2030 : (p : ℂ) ^ 12 * (∏ t ∈ s₀, L.derivWeierstrassP t) ^ 4 = W.Δ ^ (p ^ 2 - 1) :=
    mul_right_cancel₀ hΔ (by linear_combination hnorm)
  have h_step_53293 : Set.InjOn φ s₀ := fun t ht t' ht' h ↦
    hinj t ht t' ht' ((h_step_1004 _).mp (by rw [map_sub, h, sub_self]))
  have h_step_37622 : ∀ t ∈ s₀, aux_sym_6085 W ((φ t).xRep 0) = L.derivWeierstrassP t ^ 2 := by
    intro t ht
    rw [h_step_46656 t (hmem t ht).2, L.derivWeierstrassP_sq t (hmem t ht).2, aux_sym_6085, hL.1, hL.2]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  refine ⟨s₀.image φ, fun T ↦ ?_, by rw [Finset.card_image_of_injOn h_step_53293, hcard], ?_⟩
  · rw [addOrderOf_eq_prime_iff, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun h ↦ (hmem t ht).2 ((h_step_1004 t).mp h)⟩
      rw [← map_nsmul, h_step_1004, nsmul_eq_mul]
      exact (hL' t).mp (hmem t ht).1
    · rintro ⟨hT, aux_sym_4786⟩
      obtain ⟨z, rfl⟩ := h_step_22458 T
      rw [← map_nsmul, h_step_1004, nsmul_eq_mul] at hT
      obtain hz | ⟨t, ht, hzt⟩ := hcover z ((hL' z).mpr hT)
      · exact absurd ((h_step_1004 z).mpr hz) aux_sym_4786
      · refine ⟨t, ht, ?_⟩
        rw [← sub_eq_zero, ← map_sub, h_step_1004]
        simpa using neg_mem hzt
  · rw [Finset.prod_image h_step_53293, Finset.prod_congr rfl fun t ht ↦ by rw [h_step_37622 t ht]]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow]
    exact h_step_2030

end AuxNs3019
