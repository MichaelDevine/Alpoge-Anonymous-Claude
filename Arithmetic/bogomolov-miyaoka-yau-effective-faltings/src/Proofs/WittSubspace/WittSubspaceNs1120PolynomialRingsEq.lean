import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open PolynomialRingsNs50 Cone

private theorem polynomial_rings_eq_lem_2776 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : CoreArithmeticNs2430 R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).combinatorics_graph_eq_of_finrank_lem co = ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co := rfl

private theorem matrix_linear_prop_lem_74 (h_step_hyp_30772 : MatrixLinearNs1716) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : CoreArithmeticNs2430 R g}
    {S : Finset ℕ} (hC : C.IsForm S) (ρ : R →+* R') : (C.map ρ).IsForm S := by
  obtain ⟨-, -, -, -, -, mvpoly_poly_coeff_eq_lem_106, -⟩ := h_step_hyp_30772 R g C hC.1
  obtain ⟨core_arithmetic_eq_lem_15176, -, hn, -⟩ := mvpoly_poly_coeff_eq_lem_106 R' ρ
  refine ⟨core_arithmetic_eq_lem_15176, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem witt_subspace_exists_lem_114 {g : ℕ} (h_step_hyp_30772 : MatrixLinearNs1716) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : ArtinGaloisNs138 g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : CoreArithmeticNs2430 F g} (hC : C.IsForm S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.WittSubspaceWeightNs2 (algebraMap F E ∘ C.combinatorics_graph_eq_of_finrank_lem co) v a) :
    a ≠ 0 ∧ ∃ (D : CoreArithmeticNs2430 E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.CoreArithmeticModelNs ∧ D.PolynomialRingsNs74 ∧ (C.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ ∧
      ∀ p ∈ matrixLinearDef_1268 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, h_le_hyp_11138⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := matrix_linear_prop_lem_74 h_step_hyp_30772 hC (algebraMap F E)
  rw [← polynomial_rings_eq_lem_2776] at hz
  obtain ⟨b, D, h_exists_hyp_20, hDz⟩ := (hd.forms E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, h_step_hyp_43102, -, Φ', hiso, -⟩, h_exists_hyp_264, -⟩ := h_exists_hyp_20
  refine ⟨D, Φ', h_step_hyp_43102, h_exists_hyp_264, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ matrixLinearDef_1230 g := by
    simp only [matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have h_step_hyp_9328 : q ∈ Q.matrix_linear_eq_lem_10600 := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := h_le_hyp_11138 q h_step_hyp_9328
  rw [← hDz, hwt] at hle
  have hD : D.combinatorics_graph_eq_of_finrank_lem co q = D.c p.1 p.2 := by simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, hq]
  rw [hD] at hle
  rw [← map_pow]
  have deriv_coeff_nat_deg_le_lem_6 : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [deriv_coeff_nat_deg_le_lem_6] at hle

private theorem witt_subspace_prop_lem_718 (h_step_hyp_33396 : ConvexMeasureNs20) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : CoreArithmeticNs2430 F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : CoreArithmeticNs2430 E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.CoreArithmeticModelNs)
    (h_exists_hyp_264 : D.PolynomialRingsNs74) (hCD : (C.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (prod_prop_lem : ∀ p ∈ matrixLinearDef_1268 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, mvpoly_poly_supp_mem_lem_114, -⟩ := h_step_hyp_33396.core_arithmetic_eq_lem_24118.val_fld_5560 E g D hD
  obtain ⟨D', Θ, h_mem_hyp_2736, hDs, -, -, -, h_step_hyp_31106, -⟩ := mvpoly_poly_supp_mem_lem_114 (Units.mk0 a ha)⁻¹
  have h_step_hyp_40776 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have h_mem_hyp_784 : ∀ p ∈ matrixLinearDef_1268 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := prod_prop_lem p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_step_hyp_40776, map_mul, map_pow] at h
    have deriv_coeff_nat_deg_le_lem_6 : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := h_step_hyp_33396.core_arithmetic_eq_lem_24118.val_fld_222 E v g D' hg h_mem_hyp_2736 (h_step_hyp_31106 h_exists_hyp_264) h_mem_hyp_784
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun core_arithmetic_eq_lem_15176 => ?_, fun core_arithmetic_eq_lem_15176 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have matrix_linear_eq_lem_4296 : v (2 : E) = 2 := by simpa using core_arithmetic_eq_lem_15176 2
    have h_step_hyp_7498 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, matrix_linear_eq_lem_4296]
    refine h_step_hyp_33396.val_fld_308 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [core_arithmetic_eq_lem_15176]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [h_step_hyp_40776, heq, map_mul, map_inv₀, map_pow, h_step_hyp_7498, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine h_step_hyp_33396.val_fld_308 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 polynomial_rings_eq_of_mvpoly_poly_lem_560) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 core_arithmetic_eq_lem_15176
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [h_step_hyp_40776, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem mvpoly_poly_inf_place_exists_lem {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem fin_place_finrank_log_eq_lem {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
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

private theorem log_le_lem_856 (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem witt_subspace_eq_lem_134 : IsCoreArithmeticEqPred2180 := by
  intro h_step_hyp_33396 _ h_step_hyp_46488 h_step_hyp_58940 g r ε B hg h_step_hyp_20072 F _ _ hr A S hA h_step_hyp_26672
  obtain ⟨C, Φ, h_step_hyp_35444, hCe, h_le_hyp_2696, h_eq_hyp_7304, hΦ, hAC, absDef_164⟩ := h_step_hyp_33396.val_fld_3540 F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_step_hyp_20072 C.card_le_of_prime_lem_16 ⟨h_step_hyp_35444.card, h_step_hyp_35444.range⟩
  have sumDef_264 : C.IsForm C.card_le_of_prime_lem_16 := ⟨h_step_hyp_35444, hCe, h_le_hyp_2696, rfl⟩
  have matrix_linear_exists_lem_288 : Q.IsWittSubspacePropPred52 (C.combinatorics_graph_eq_of_finrank_lem co) := ((h_step_hyp_46488 g C.card_le_of_prime_lem_16 Q co cell hg hdesc F).1 C sumDef_264).1.2 h_eq_hyp_7304
  have hoff : Q.AbsStruct18 (C.combinatorics_graph_eq_of_finrank_lem co) (S : Set (FinitePlace F)) :=
    h_step_hyp_58940 g C.card_le_of_prime_lem_16 Q co cell hg hdesc F C S sumDef_264 fun w hw => absDef_164 w (h_step_hyp_26672 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.combinatorics_graph_eq_of_finrank_lem co) S matrix_linear_exists_lem_288 S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_hyp_264, hCD, prod_prop_lem⟩ := witt_subspace_exists_lem_114 h_step_hyp_33396.core_arithmetic_eq_lem_24118.val_fld_5560 hdesc sumDef_264 v.1 (a v) (ha v)
    exact (witt_subspace_prop_lem_718 h_step_hyp_33396 hg h_step_hyp_35444 hΦ hAC hD h_exists_hyp_264 hCD v.1 ha0 prod_prop_lem).1 (mvpoly_poly_inf_place_exists_lem v)
  have h_finite_hyp_140 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_hyp_264, hCD, prod_prop_lem⟩ := witt_subspace_exists_lem_114 h_step_hyp_33396.core_arithmetic_eq_lem_24118.val_fld_5560 hdesc sumDef_264 v.1 (b v) (hb v)
    exact (witt_subspace_prop_lem_718 h_step_hyp_33396 hg h_step_hyp_35444 hΦ hAC hD h_exists_hyp_264 hCD v.1 ha0 prod_prop_lem).2 fun x y => FinitePlace.add_le v x y
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have h_step_hyp_34724 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨hsupp, mvpoly_poly_tot_deg_le_lem_206⟩ := fin_place_finrank_log_eq_lem (E := E) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have polynomial_rings_eq_lem_496 : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have h_le_hyp_5208 : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 h_step_hyp_34724
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have h_log_hyp_524 : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have matrix_linear_eq_lem_4296 : v (2 : E) = 2 := by simpa using mvpoly_poly_inf_place_exists_lem v 2
    rw [map_inv₀, map_mul, map_pow, matrix_linear_eq_lem_4296, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have h_step_hyp_59286 : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (h_le_hyp_5208 v) 2).ne' (inv_pos.2 (polynomial_rings_eq_lem_496 v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have h_fin_place_log_eq_hyp_22 : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
    intro h
    exact core_arithmetic_eq_lem_15176 (by rw [h, Real.log_one])
  have h_sum_mem_hyp_140 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_sum_hyp_260 : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [h_log_hyp_524, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h_sum_mem_hyp_140]
    ring
  have h_sum_hyp_158 : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [h_step_hyp_59286]
    rw [finsum_sub_distrib (hsupp.subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176) h_fin_place_log_eq_hyp_22, ← mul_finsum,
      mvpoly_poly_tot_deg_le_lem_206]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (log_le_lem_856 g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, h_finite_hyp_140, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport h_step_hyp_34724)).subset fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply core_arithmetic_eq_lem_15176
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [h_sum_hyp_260, h_sum_hyp_158]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
