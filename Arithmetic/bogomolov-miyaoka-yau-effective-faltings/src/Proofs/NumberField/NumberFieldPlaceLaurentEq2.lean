import Proofs.General.AuxLemmas744

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968 AuxNs204 Cone

variable {g n : ℕ}

private theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] (M : aux_sym_126 R g n) (ρ : R →+* R') :
    (M.map ρ).aux_sym_201 = ρ ∘ M.aux_sym_201 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem aux_mem_lem_1780 (hg : 0 < g) {p : AuxNs73 n} (hp : p ∈ finsetDef_352 g n) : p ∈ aux_sym_8337 g n := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [finsetDef_352, aux_sym_8337, Finset.inl_mem_disjSum, AuxNs3968.finsetDef_352, AuxNs3968.aux_sym_8337, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · simp only [finsetDef_352, aux_sym_8337, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hp ⊢
    omega

private theorem aux_lt_lem_687 (hg : 0 < g) {p : AuxNs73 n} (hp : p ∈ finsetDef_352 g n) : 0 < p.aux_sym_257 := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [finsetDef_352, Finset.inl_mem_disjSum, AuxNs3968.finsetDef_352, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inl]
    omega
  · simp only [finsetDef_352, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inr]
    omega

private theorem of_ring_hom_finset_lem (h_step_27164 : AuxNs4260) (hML : ringHomAlgHomDef_10) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] {M : aux_sym_126 R g n} {S : Finset ℕ} (hM : M.AuxNs2025 S) (ρ : R →+* R') : (M.map ρ).AuxNs2025 S := by
  obtain ⟨-, -, -, -, -, aux_sym_5060, -⟩ := h_step_27164 R g M.toAuxStruct209 hM.1.1
  obtain ⟨aux_sym_6589, -, hn, -⟩ := aux_sym_5060 R' ρ
  refine ⟨⟨aux_sym_6589, fun j w hw => ?_, hn hM.1.2.2.1, hM.1.2.2.2⟩, ((hML R g n M hg hM.2).2.2.2.2.2.2 R' ρ).1⟩
  change ρ (M.c j w) = 0
  rw [hM.1.2.1 j w hw, map_zero]

private theorem laurent_alg_hom_ne_zero_of_finset_lem (h_step_27164 : AuxNs4260) (hML : ringHomAlgHomDef_10) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → AuxNs73 n} {cell : Fin Q.r → Finset ℕ} (hd : AuxNs566 g n S₀ Q co cell) {F E : Type} [Field F]
    [Field E] [CharZero E] [Algebra F E] {M : aux_sym_126 F g n} (hM : M.AuxNs2025 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.AuxNs4698 (algebraMap F E ∘ M.aux_sym_201 ∘ co) v a) :
    a ≠ 0 ∧ ∃ (D : aux_sym_126 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.AuxNs91 ∧ D.AuxNs285 ∧
      (M.map (algebraMap F E)).AuxNs199 D 1 Ψ ∧ ∀ p ∈ finsetDef_352 g n, v (D.aux_sym_201 p) ≤ v a ^ p.aux_sym_257.toNat := by
  obtain ⟨ha0, z, hz, h_step_39864⟩ := ha
  refine ⟨ha0, ?_⟩
  have h_step_33883 := of_ring_hom_finset_lem h_step_27164 hML hg hM (algebraMap F E)
  have hx : algebraMap F E ∘ M.aux_sym_201 ∘ co = (M.map (algebraMap F E)).aux_sym_201 ∘ co := by
    rw [eq_of_ring_hom_lem_424]
    rfl
  rw [hx] at hz
  obtain ⟨b, D, h_step_2799, hDz⟩ := (hd.aux_sym_4531 E (M.map (algebraMap F E)) h_step_33883 z).1 hz
  obtain ⟨⟨-, h_step_30864, -⟩, h_step_38058, Ψ, hiso, -⟩ := h_step_2799
  refine ⟨D, Ψ, h_step_38058, h_step_30864, hiso, fun p hp => ?_⟩
  have hpr : p ∈ Set.range co := by
    rw [hd.box.1]
    exact Finset.mem_coe.mpr (aux_mem_lem_1780 hg hp)
  obtain ⟨q, rfl⟩ := hpr
  have hle := h_step_39864 q ((hd.box.2.2 q).2 hp)
  rw [← hDz, hd.box.2.1 q] at hle
  rw [← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (aux_lt_lem_687 hg hp).le]
  exact hle

private theorem laurent_alg_hom_eq_of_subalgebra_lem_7 (hS : AuxNs347) (hg : 0 < g) {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {M : aux_sym_126 F g n}
    (hdisc : ∀ (D : aux_sym_126 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), D.AuxNs91 →
      (M.map (algebraMap F E)).AuxNs199 D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) →
          ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v ι μ)
    {D : aux_sym_126 E g n} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.AuxNs91) (h_step_30864 : D.AuxNs285)
    (h_step_38491 : (M.map (algebraMap F E)).AuxNs199 D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (aux_sym_903 : ∀ p ∈ finsetDef_352 g n, v (D.aux_sym_201 p) ≤ v a ^ p.aux_sym_257.toNat) :
    ((∀ m : ℕ, v m = m) → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, aux_sym_9897, -⟩ := hS.aux_sym_9134 E g D.toAuxStruct209 hD.1
  obtain ⟨D', Θ, h_step_35492, hDs, -, -, -, h_step_27449, -⟩ := aux_sym_9897 (Units.mk0 a ha)⁻¹
  have h_step_36023 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have h_step_9610 : ∀ p ∈ AuxNs3968.finsetDef_352 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := aux_sym_903 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    change v (D.c p.1 p.2) ≤ v a ^ p.2.toNat at h
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_step_36023, map_mul, map_pow] at h
    have aux_sym_5406 : 0 < v a ^ m := pow_pos hva _
    nlinarith
  have aux_sym_1515 : ∀ i, ∀ j ∈ Set.Icc (2 * g) (4 * g), v (D.val i j) ≤ v a ^ j := by
    intro i j hj
    have hmem : (Sum.inr (i, j) : AuxNs73 n) ∈ finsetDef_352 g n := by
      simp only [finsetDef_352, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
      exact ⟨hj.1, by have := hj.2; omega⟩
    have h := aux_sym_903 _ hmem
    change v (D.val i j) ≤ v a ^ ((j : ℤ)).toNat at h
    rwa [Int.toNat_natCast] at h
  have hch := hS.aux_sym_759 E v g D' hg h_step_35492 (h_step_27449 h_step_30864) h_step_9610
  have aux_sym_4595 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun aux_sym_6589 => ?_, fun aux_sym_6589 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have aux_sym_3543 : v (2 : E) = 2 := by simpa using aux_sym_6589 2
    have h_step_6579 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, aux_sym_3543]
    have hK1 : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    refine hdisc D Ψ _ v hD h_step_38491 (inv_ne_zero (mul_ne_zero ha hK)) fun j hj => ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).1 fun m hm => by rw [aux_sym_6589]; exact_mod_cast hm
      have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
          (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
        rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
          inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
      rw [h_step_36023, heq, map_mul, map_inv₀, map_pow, h_step_6579, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hb
    · have h := aux_sym_1515 i j hj
      rw [map_mul, map_pow, map_inv₀, map_mul, h_step_6579, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, mul_pow]
      calc v (D.val i j) ≤ v a ^ j := h
        _ = v a ^ j * 1 := (mul_one _).symm
        _ ≤ v a ^ j * (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
  · have hs1 : v (small g : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) aux_sym_6589
    refine hdisc D Ψ _ v hD h_step_38491 (mul_ne_zero (pow_ne_zero 2 aux_sym_4595) (inv_ne_zero ha)) fun j hj =>
      ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).2 aux_sym_6589
      have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha),
          one_mul]
      rw [h_step_36023, heq, map_mul, map_pow, mul_comm]
      exact hb
    · have h := aux_sym_1515 i j hj
      rw [map_mul, map_pow, map_mul, map_pow, map_inv₀, mul_pow, inv_pow, mul_assoc]
      have h1 : (v a ^ j)⁻¹ * v (D.val i j) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact h
      have h2 : (v (small g : E) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (v.nonneg _) hs1)
      exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem eq_of_place_lem_76 {E : Type} [Field E] (v : InfinitePlace E) (m : ℕ) : v m = m := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem place_finrank_eq_of_number_field_lem_4 {E : Type} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w m)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w m) = -(finrank ℚ E * Real.log m) := by
  have hx : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfin : (Function.mulSupport fun w : FinitePlace E => w m).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w m)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (m : E) = algebraMap ℚ E (m : ℚ) := by simp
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
  intro hE hML htable h_step_52168 h_step_22105 g n r ε B hg h_step_17762 F _ _ hr A χ S hA hχ h_step_23599
  obtain ⟨M, hMf, hMg, aux_sym_3024, hdisc⟩ := h_step_22105 F g n A χ hg hA hχ
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_step_17762 M.aux_sym_7455 ⟨hMf.1.1.card, hMf.1.1.range⟩
  have aux_sym_2202 : Q.aux_decl_954 (M.aux_sym_201 ∘ co) := ((htable g n M.aux_sym_7455 Q co cell hg hdesc F).1 M hMf).1.2 hMg
  have hoff : Q.aux_decl_507 (M.aux_sym_201 ∘ co) (S : Set (FinitePlace F)) :=
    h_step_52168 g n M.aux_sym_7455 Q co cell hg hdesc F M S hMf fun w hw => aux_sym_3024 w (h_step_23599 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (M.aux_sym_201 ∘ co) S aux_sym_2202 S.finite_toSet hoff
  have h_step_27164 := hE.cells.aux_sym_10313.aux_sym_9134
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_step_30864, h_step_38491, aux_sym_903⟩ := laurent_alg_hom_ne_zero_of_finset_lem h_step_27164 hML hg hdesc hMf v.1 (a v) (ha v)
    exact (laurent_alg_hom_eq_of_subalgebra_lem_7 hE.cells.aux_sym_10313 hg (hdisc E) hD h_step_30864 h_step_38491 v.1 ha0 aux_sym_903).1
      (eq_of_place_lem_76 v)
  have h_step_35503 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_step_30864, h_step_38491, aux_sym_903⟩ := laurent_alg_hom_ne_zero_of_finset_lem h_step_27164 hML hg hdesc hMf v.1 (b v) (hb v)
    exact (laurent_alg_hom_eq_of_subalgebra_lem_7 hE.cells.aux_sym_10313 hg (hdisc E) hD h_step_30864 h_step_38491 v.1 ha0 aux_sym_903).2
      fun x y => FinitePlace.add_le v x y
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
    rw [finsum_sub_distrib (hsupp.subset fun v aux_sym_6589 => right_ne_zero_of_mul aux_sym_6589) h_step_42810, ← mul_finsum, aux_sym_8200]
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

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
