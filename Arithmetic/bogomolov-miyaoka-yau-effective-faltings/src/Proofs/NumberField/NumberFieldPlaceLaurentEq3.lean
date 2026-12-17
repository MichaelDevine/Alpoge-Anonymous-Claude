import Proofs.General.AuxLemmas747

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
open AuxNs204 Cone

private theorem eq_of_ring_hom_lem_181 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : AuxStruct209 R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).aux_sym_313 co = ρ ∘ C.aux_sym_313 co := rfl

private theorem of_ring_hom_finset_lem (h_step_27164 : AuxNs4260) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : AuxStruct209 R g}
    {S : Finset ℕ} (hC : C.AuxNs2025 S) (ρ : R →+* R') : (C.map ρ).AuxNs2025 S := by
  obtain ⟨-, -, -, -, -, aux_sym_5060, -⟩ := h_step_27164 R g C hC.1
  obtain ⟨aux_sym_6589, -, hn, -⟩ := aux_sym_5060 R' ρ
  refine ⟨aux_sym_6589, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem laurent_alg_hom_ne_zero_of_finset_lem_2 {g : ℕ} (h_step_27164 : AuxNs4260) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : AuxNs566 g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : AuxStruct209 F g} (hC : C.AuxNs2025 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.AuxNs4698 (algebraMap F E ∘ C.aux_sym_313 co) v a) :
    a ≠ 0 ∧ ∃ (D : AuxStruct209 E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.AuxNs91 ∧ D.AuxNs285 ∧ (C.map (algebraMap F E)).AuxNs199 D 1 Ψ ∧
      ∀ p ∈ finsetDef_352 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, h_step_39864⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := of_ring_hom_finset_lem h_step_27164 hC (algebraMap F E)
  rw [← eq_of_ring_hom_lem_181] at hz
  obtain ⟨b, D, h_step_2799, hDz⟩ := (hd.aux_sym_4531 E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, h_step_38058, -, Φ', hiso, -⟩, h_step_30864, -⟩ := h_step_2799
  refine ⟨D, Φ', h_step_38058, h_step_30864, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [finsetDef_352, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ aux_sym_8337 g := by
    simp only [aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have h_step_8192 : q ∈ Q.aux_sym_8326 := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := h_step_39864 q h_step_8192
  rw [← hDz, hwt] at hle
  have hD : D.aux_sym_313 co q = D.c p.1 p.2 := by simp only [AuxStruct209.aux_sym_313, hq]
  rw [hD] at hle
  rw [← map_pow]
  have aux_sym_5406 : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [aux_sym_5406] at hle

private theorem laurent_alg_hom_eq_of_subalgebra_lem_6 (h_step_29410 : AuxNs66) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : AuxStruct209 F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.AuxNs91) (hΦ : auxDef_8378 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : AuxStruct209 E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.AuxNs91)
    (h_step_30864 : D.AuxNs285) (hCD : (C.map (algebraMap F E)).AuxNs199 D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (aux_sym_903 : ∀ p ∈ finsetDef_352 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, AuxNs2932 g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, AuxNs2932 g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, aux_sym_9897, -⟩ := h_step_29410.aux_sym_10313.aux_sym_9134 E g D hD
  obtain ⟨D', Θ, h_step_35492, hDs, -, -, -, h_step_27449, -⟩ := aux_sym_9897 (Units.mk0 a ha)⁻¹
  have h_step_36023 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have h_step_9610 : ∀ p ∈ finsetDef_352 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := aux_sym_903 p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_step_36023, map_mul, map_pow] at h
    have aux_sym_5406 : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := h_step_29410.aux_sym_10313.aux_sym_759 E v g D' hg h_step_35492 (h_step_27449 h_step_30864) h_step_9610
  have aux_sym_4595 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun aux_sym_6589 => ?_, fun aux_sym_6589 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have aux_sym_3543 : v (2 : E) = 2 := by simpa using aux_sym_6589 2
    have h_step_6579 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, aux_sym_3543]
    refine h_step_29410.aux_sym_915 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [aux_sym_6589]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [h_step_36023, heq, map_mul, map_inv₀, map_pow, h_step_6579, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine h_step_29410.aux_sym_915 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 aux_sym_4595) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 aux_sym_6589
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [h_step_36023, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem eq_of_place_lem_76 {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem place_finrank_eq_of_number_field_lem_4 {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w n)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w n) = -(finrank ℚ E * Real.log n) := by
  have hx : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace E => w n).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w n)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (n : E) = algebraMap ℚ E (n : ℚ) := by simp
  rw [hq, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_pow, Real.log_pow, Nat.abs_cast]

private theorem log_le_lem_449 (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem aux_lem_1667 : auxDef_10306 := by
  intro h_step_29410 _ h_step_41059 h_step_52168 g r ε B hg h_step_17762 F _ _ hr A S hA h_step_23599
  obtain ⟨C, Φ, h_step_31245, hCe, h_step_9951, h_step_41877, hΦ, hAC, aux_sym_3024⟩ := h_step_29410.aux_sym_5947 F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_step_17762 C.aux_sym_7455 ⟨h_step_31245.card, h_step_31245.range⟩
  have aux_sym_4336 : C.AuxNs2025 C.aux_sym_7455 := ⟨h_step_31245, hCe, h_step_9951, rfl⟩
  have aux_sym_2202 : Q.aux_decl_954 (C.aux_sym_313 co) := ((h_step_41059 g C.aux_sym_7455 Q co cell hg hdesc F).1 C aux_sym_4336).1.2 h_step_41877
  have hoff : Q.aux_decl_507 (C.aux_sym_313 co) (S : Set (FinitePlace F)) :=
    h_step_52168 g C.aux_sym_7455 Q co cell hg hdesc F C S aux_sym_4336 fun w hw => aux_sym_3024 w (h_step_23599 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.aux_sym_313 co) S aux_sym_2202 S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, AuxNs2932 g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_step_30864, hCD, aux_sym_903⟩ := laurent_alg_hom_ne_zero_of_finset_lem_2 h_step_29410.aux_sym_10313.aux_sym_9134 hdesc aux_sym_4336 v.1 (a v) (ha v)
    exact (laurent_alg_hom_eq_of_subalgebra_lem_6 h_step_29410 hg h_step_31245 hΦ hAC hD h_step_30864 hCD v.1 ha0 aux_sym_903).1 (eq_of_place_lem_76 v)
  have h_step_35503 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, AuxNs2932 g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_step_30864, hCD, aux_sym_903⟩ := laurent_alg_hom_ne_zero_of_finset_lem_2 h_step_29410.aux_sym_10313.aux_sym_9134 hdesc aux_sym_4336 v.1 (b v) (hb v)
    exact (laurent_alg_hom_eq_of_subalgebra_lem_6 h_step_29410 hg h_step_31245 hΦ hAC hD h_step_30864 hCD v.1 ha0 aux_sym_903).2 fun x y => FinitePlace.add_le v x y
  have aux_sym_4595 : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have h_step_30602 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_4595
  obtain ⟨hsupp, aux_sym_8200⟩ := place_finrank_eq_of_number_field_lem_4 (E := E) aux_sym_4595
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have aux_sym_989 : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have h_step_18671 : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 h_step_30602
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have h_step_51460 : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have aux_sym_3543 : v (2 : E) = 2 := by simpa using eq_of_place_lem_76 v 2
    rw [map_inv₀, map_mul, map_pow, aux_sym_3543, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have h_step_52458 : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (h_step_18671 v) 2).ne' (inv_pos.2 (aux_sym_989 v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have h_step_42810 : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at aux_sym_6589 ⊢
    intro h
    exact aux_sym_6589 (by rw [h, Real.log_one])
  have h_step_46680 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_42457 : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [h_step_51460, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h_step_46680]
    ring
  have h_step_27898 : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [h_step_52458]
    rw [finsum_sub_distrib (hsupp.subset fun v aux_sym_6589 => right_ne_zero_of_mul aux_sym_6589) h_step_42810, ← mul_finsum,
      aux_sym_8200]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_4595)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (log_le_lem_449 g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, h_step_35503, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport h_step_30602)).subset fun v aux_sym_6589 => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at aux_sym_6589 ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply aux_sym_6589
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [h_step_42457, h_step_27898]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109
