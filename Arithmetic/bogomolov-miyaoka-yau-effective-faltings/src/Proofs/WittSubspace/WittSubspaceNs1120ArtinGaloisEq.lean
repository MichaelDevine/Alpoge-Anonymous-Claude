import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus PolynomialRingsNs50 Cone

variable {g n : ℕ}

private theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] (M : SchemesCurvesNs12 R g n) (ρ : R →+* R') :
    (M.map ρ).wittSubspaceDef_20 = ρ ∘ M.wittSubspaceDef_20 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem abs_lt_lem_330 (hg : 0 < g) {p : WittSubspaceNs16 n} (hp : p ∈ matrixLinearDef_1268 g n) : p ∈ matrixLinearDef_1230 g n := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [matrixLinearDef_1268, matrixLinearDef_1230, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1268, Genus.matrixLinearDef_1230, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · simp only [matrixLinearDef_1268, matrixLinearDef_1230, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hp ⊢
    omega

private theorem abs_lt_lem_254 (hg : 0 < g) {p : WittSubspaceNs16 n} (hp : p ∈ matrixLinearDef_1268 g n) : 0 < p.mvpolyPolyIdealDef := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [matrixLinearDef_1268, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inl]
    omega
  · simp only [matrixLinearDef_1268, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at hp
    simp only [WittSubspaceNs16.mvpolyPolyIdealDef, Sum.elim_inr]
    omega

private theorem matrix_linear_prop_lem_74 (h_step_hyp_30772 : MatrixLinearNs1716) (hML : WittSubspaceStruct34) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] {M : SchemesCurvesNs12 R g n} {S : Finset ℕ} (hM : M.IsForm S) (ρ : R →+* R') : (M.map ρ).IsForm S := by
  obtain ⟨-, -, -, -, -, mvpoly_poly_coeff_eq_lem_106, -⟩ := h_step_hyp_30772 R g M.toCoreArithmeticNs2430 hM.1.1
  obtain ⟨core_arithmetic_eq_lem_15176, -, hn, -⟩ := mvpoly_poly_coeff_eq_lem_106 R' ρ
  refine ⟨⟨core_arithmetic_eq_lem_15176, fun j w hw => ?_, hn hM.1.2.2.1, hM.1.2.2.2⟩, ((hML R g n M hg hM.2).2.2.2.2.2.2 R' ρ).1⟩
  change ρ (M.c j w) = 0
  rw [hM.1.2.1 j w hw, map_zero]

private theorem witt_subspace_exists_lem_68 (h_step_hyp_30772 : MatrixLinearNs1716) (hML : WittSubspaceStruct34) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → WittSubspaceNs16 n} {cell : Fin Q.r → Finset ℕ} (hd : ArtinGaloisNs138 g n S₀ Q co cell) {F E : Type} [Field F]
    [Field E] [CharZero E] [Algebra F E] {M : SchemesCurvesNs12 F g n} (hM : M.IsForm S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.WittSubspaceWeightNs2 (algebraMap F E ∘ M.wittSubspaceDef_20 ∘ co) v a) :
    a ≠ 0 ∧ ∃ (D : SchemesCurvesNs12 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.CoreArithmeticModelNs ∧ D.PolynomialRingsNs74 ∧
      (M.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ ∧ ∀ p ∈ matrixLinearDef_1268 g n, v (D.wittSubspaceDef_20 p) ≤ v a ^ p.mvpolyPolyIdealDef.toNat := by
  obtain ⟨ha0, z, hz, h_le_hyp_11138⟩ := ha
  refine ⟨ha0, ?_⟩
  have h_le_hyp_9524 := matrix_linear_prop_lem_74 h_step_hyp_30772 hML hg hM (algebraMap F E)
  have hx : algebraMap F E ∘ M.wittSubspaceDef_20 ∘ co = (M.map (algebraMap F E)).wittSubspaceDef_20 ∘ co := by
    rw [artin_galois_eq_lem_9782]
    rfl
  rw [hx] at hz
  obtain ⟨b, D, h_exists_hyp_20, hDz⟩ := (hd.forms E (M.map (algebraMap F E)) h_le_hyp_9524 z).1 hz
  obtain ⟨⟨-, h_exists_hyp_264, -⟩, h_step_hyp_43102, Ψ, hiso, -⟩ := h_exists_hyp_20
  refine ⟨D, Ψ, h_step_hyp_43102, h_exists_hyp_264, hiso, fun p hp => ?_⟩
  have hpr : p ∈ Set.range co := by
    rw [hd.box.1]
    exact Finset.mem_coe.mpr (abs_lt_lem_330 hg hp)
  obtain ⟨q, rfl⟩ := hpr
  have hle := h_le_hyp_11138 q ((hd.box.2.2 q).2 hp)
  rw [← hDz, hd.box.2.1 q] at hle
  rw [← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (abs_lt_lem_254 hg hp).le]
  exact hle

private theorem witt_subspace_prop_lem_1020 (hS : WittSubspaceNs56) (hg : 0 < g) {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {M : SchemesCurvesNs12 F g n}
    (hdisc : ∀ (D : SchemesCurvesNs12 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), D.CoreArithmeticModelNs →
      (M.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) →
          ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι μ)
    {D : SchemesCurvesNs12 E g n} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.CoreArithmeticModelNs) (h_exists_hyp_264 : D.PolynomialRingsNs74)
    (h_step_hyp_43588 : (M.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (prod_prop_lem : ∀ p ∈ matrixLinearDef_1268 g n, v (D.wittSubspaceDef_20 p) ≤ v a ^ p.mvpolyPolyIdealDef.toNat) :
    ((∀ m : ℕ, v m = m) → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, mvpoly_poly_supp_mem_lem_114, -⟩ := hS.val_fld_5560 E g D.toCoreArithmeticNs2430 hD.1
  obtain ⟨D', Θ, h_mem_hyp_2736, hDs, -, -, -, h_step_hyp_31106, -⟩ := mvpoly_poly_supp_mem_lem_114 (Units.mk0 a ha)⁻¹
  have h_step_hyp_40776 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have h_mem_hyp_784 : ∀ p ∈ Genus.matrixLinearDef_1268 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := prod_prop_lem (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    change v (D.c p.1 p.2) ≤ v a ^ p.2.toNat at h
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_step_hyp_40776, map_mul, map_pow] at h
    have deriv_coeff_nat_deg_le_lem_6 : 0 < v a ^ m := pow_pos hva _
    nlinarith
  have zmodDef_48 : ∀ i, ∀ j ∈ Set.Icc (2 * g) (4 * g), v (D.val i j) ≤ v a ^ j := by
    intro i j hj
    have hmem : (Sum.inr (i, j) : WittSubspaceNs16 n) ∈ matrixLinearDef_1268 g n := by
      simp only [matrixLinearDef_1268, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
      exact ⟨hj.1, by have := hj.2; omega⟩
    have h := prod_prop_lem _ hmem
    change v (D.val i j) ≤ v a ^ ((j : ℤ)).toNat at h
    rwa [Int.toNat_natCast] at h
  have hch := hS.val_fld_222 E v g D' hg h_mem_hyp_2736 (h_step_hyp_31106 h_exists_hyp_264) h_mem_hyp_784
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun core_arithmetic_eq_lem_15176 => ?_, fun core_arithmetic_eq_lem_15176 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have matrix_linear_eq_lem_4296 : v (2 : E) = 2 := by simpa using core_arithmetic_eq_lem_15176 2
    have h_step_hyp_7498 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, matrix_linear_eq_lem_4296]
    have hK1 : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    refine hdisc D Ψ _ v hD h_step_hyp_43588 (inv_ne_zero (mul_ne_zero ha hK)) fun j hj => ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).1 fun m hm => by rw [core_arithmetic_eq_lem_15176]; exact_mod_cast hm
      have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
          (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
        rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
          inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
      rw [h_step_hyp_40776, heq, map_mul, map_inv₀, map_pow, h_step_hyp_7498, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hb
    · have h := zmodDef_48 i j hj
      rw [map_mul, map_pow, map_inv₀, map_mul, h_step_hyp_7498, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, mul_pow]
      calc v (D.val i j) ≤ v a ^ j := h
        _ = v a ^ j * 1 := (mul_one _).symm
        _ ≤ v a ^ j * (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
  · have hs1 : v (small g : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) core_arithmetic_eq_lem_15176
    refine hdisc D Ψ _ v hD h_step_hyp_43588 (mul_ne_zero (pow_ne_zero 2 polynomial_rings_eq_of_mvpoly_poly_lem_560) (inv_ne_zero ha)) fun j hj =>
      ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).2 core_arithmetic_eq_lem_15176
      have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha),
          one_mul]
      rw [h_step_hyp_40776, heq, map_mul, map_pow, mul_comm]
      exact hb
    · have h := zmodDef_48 i j hj
      rw [map_mul, map_pow, map_mul, map_pow, map_inv₀, mul_pow, inv_pow, mul_assoc]
      have h1 : (v a ^ j)⁻¹ * v (D.val i j) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact h
      have h2 : (v (small g : E) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (v.nonneg _) hs1)
      exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem mvpoly_poly_inf_place_exists_lem {E : Type} [Field E] (v : InfinitePlace E) (m : ℕ) : v m = m := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem fin_place_finrank_log_eq_lem {E : Type} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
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
  intro hE hML htable h_step_hyp_58940 h_step_hyp_24966 g n r ε B hg h_step_hyp_20072 F _ _ hr A χ S hA hχ h_step_hyp_26672
  obtain ⟨M, hMf, hMg, absDef_164, hdisc⟩ := h_step_hyp_24966 F g n A χ hg hA hχ
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_step_hyp_20072 M.card_le_of_prime_lem_16 ⟨hMf.1.1.card, hMf.1.1.range⟩
  have matrix_linear_exists_lem_288 : Q.IsWittSubspacePropPred52 (M.wittSubspaceDef_20 ∘ co) := ((htable g n M.card_le_of_prime_lem_16 Q co cell hg hdesc F).1 M hMf).1.2 hMg
  have hoff : Q.AbsStruct18 (M.wittSubspaceDef_20 ∘ co) (S : Set (FinitePlace F)) :=
    h_step_hyp_58940 g n M.card_le_of_prime_lem_16 Q co cell hg hdesc F M S hMf fun w hw => absDef_164 w (h_step_hyp_26672 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (M.wittSubspaceDef_20 ∘ co) S matrix_linear_exists_lem_288 S.finite_toSet hoff
  have h_step_hyp_30772 := hE.cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_hyp_264, h_step_hyp_43588, prod_prop_lem⟩ := witt_subspace_exists_lem_68 h_step_hyp_30772 hML hg hdesc hMf v.1 (a v) (ha v)
    exact (witt_subspace_prop_lem_1020 hE.cells.core_arithmetic_eq_lem_24118 hg (hdisc E) hD h_exists_hyp_264 h_step_hyp_43588 v.1 ha0 prod_prop_lem).1
      (mvpoly_poly_inf_place_exists_lem v)
  have h_finite_hyp_140 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_hyp_264, h_step_hyp_43588, prod_prop_lem⟩ := witt_subspace_exists_lem_68 h_step_hyp_30772 hML hg hdesc hMf v.1 (b v) (hb v)
    exact (witt_subspace_prop_lem_1020 hE.cells.core_arithmetic_eq_lem_24118 hg (hdisc E) hD h_exists_hyp_264 h_step_hyp_43588 v.1 ha0 prod_prop_lem).2
      fun x y => FinitePlace.add_le v x y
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
    rw [finsum_sub_distrib (hsupp.subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176) h_fin_place_log_eq_hyp_22, ← mul_finsum, mvpoly_poly_tot_deg_le_lem_206]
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

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
