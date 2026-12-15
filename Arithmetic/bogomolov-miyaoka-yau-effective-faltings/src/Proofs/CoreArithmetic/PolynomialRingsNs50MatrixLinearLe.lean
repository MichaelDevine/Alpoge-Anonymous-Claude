import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

variable {K : Type} [Field K]

private theorem matrix_linear_le_of_coeff_lem {x : K⸨X⸩} {M : ℤ} (h : ∀ m < M, x.coeff m = 0) :
    (M : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj => h j (by exact_mod_cast hj)

private theorem core_arithmetic_eq_lem_7516 {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) (y : K⸨X⸩) :
    (Φ y).orderTop = y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have hc : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (Units.ne_zero _) ?_
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hy
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
  exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (matrix_linear_le_of_coeff_lem h.1)

private theorem core_arithmetic_eq_zero_lem_62 {x : K⸨X⸩} (h : ∀ M : ℤ, (M : WithTop ℤ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  have h' := h (x.order + 1)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h'
  have h'' : x.order + 1 ≤ x.order := by exact_mod_cast h'
  omega

private theorem core_arithmetic_eq_lem_17582 (n : ℤ) : (single n (1 : K) : K⸨X⸩) = single 1 1 ^ n := by
  have hpos : ∀ k : ℕ, (single (k : ℤ) (1 : K) : K⸨X⸩) = single 1 1 ^ k := fun k => by
    rw [HahnSeries.single_pow]
    simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hpos]
  · rw [zpow_neg, zpow_natCast, ← hpos]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single]
    simp

private theorem matrix_linear_ne_zero_lem_484 {k : ℕ} {y : K⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hc : y.coeff (-(k : ℤ)) ≠ 0 := by
    rw [hy.1]
    exact one_ne_zero
  have hy0 : y ≠ 0 := fun h => hc (by simp [h])
  have ho : y.order = -(k : ℤ) :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ((HahnSeries.le_order_iff_forall hy0).2 hy.2)
  refine ⟨hy0, ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, hy.1]

private theorem coeff_eq_zero_lem_244 {u : K⸨X⸩} {c : K} (h1 : u.order = 1) (h2 : u.leadingCoeff = c) :
    u.coeff 1 = c ∧ ∀ n < 1, u.coeff n = 0 := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h1]; exact hn)⟩
  have h := HahnSeries.leadingCoeff_eq (x := u)
  rw [h1] at h
  rw [← h, h2]

private theorem witt_subspace_le_of_matrix_zmod_lem {Θ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΘ : IsCoeffEqZeroPred6 (1 : Kˣ) Θ) (z : K⸨X⸩) (M : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → K), (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • Θ (single 1 1) ^ n).orderTop := by
  obtain ⟨y, rfl⟩ : ∃ y, z = Θ y := ⟨Θ.symm z, by simp⟩
  refine ⟨Finset.Ico y.order M, fun n => y.coeff n, ?_⟩
  have e : Θ y - ∑ n ∈ Finset.Ico y.order M, y.coeff n • Θ (single 1 1) ^ n =
      Θ (y - ∑ n ∈ Finset.Ico y.order M, single n (y.coeff n)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_zpow₀, ← core_arithmetic_eq_lem_17582, ← core_arithmetic_eq_lem_21502]
    congr 1
    ext m
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [e]
  refine matrix_linear_le_of_coeff_lem (hΘ M _ fun m hm => ?_).1
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hmem : m ∈ Finset.Ico y.order M
  · rw [Finset.sum_eq_single_of_mem m hmem]
    · simp
    · intro n _ hn
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm hn
  · rw [Finset.sum_eq_zero, sub_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hmem
      by_contra hle
      exact absurd (hmem (not_lt.1 hle)) (not_le.2 hm)
    · intro n hn
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hn) hmem

private theorem sum_mem_lem_1922 (x y q : K⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (s : Finset ℤ) (c : ℤ → K) (E E' : ℕ)
    (hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E) :
    x ^ E' * y ^ E * q - ∑ n ∈ s, c n • (x ^ (n + E').toNat * y ^ ((E : ℤ) - n).toNat) =
      x ^ E' * y ^ E * (q - ∑ n ∈ s, c n • (x * y⁻¹) ^ n) := by
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := hs n hn
  have e1 : x ^ (n + E').toNat = x ^ (n + E') := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : y ^ ((E : ℤ) - n).toNat = y ^ ((E : ℤ) - n) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646, e1, e2, zpow_add₀ hx, zpow_sub₀ hy, mul_zpow, inv_zpow,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

private theorem core_arithmetic_eq_of_sum_lem_60 (A : Subalgebra K K⸨X⸩) (ψ₁ ψ₂ : A →ₐ[K] K⸨X⸩)
    (h₁ : ∀ z, (ψ₁ z).orderTop = (z : K⸨X⸩).orderTop) (h₂ : ∀ z, (ψ₂ z).orderTop = (z : K⸨X⸩).orderTop)
    (a b : A) (ha : (a : K⸨X⸩) ≠ 0) (hb : (b : K⸨X⸩) ≠ 0) (hab : ψ₁ a * ψ₂ b = ψ₂ a * ψ₁ b)
    (h_step_hyp_1224 : ∀ (z : K⸨X⸩) (M : ℤ), ∃ (s : Finset ℤ) (c : ℤ → K),
      (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop) :
    ψ₁ = ψ₂ := by
  have coeff_ne_zero_of_val_lem : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ z : A, (z : K⸨X⸩) ≠ 0 → ψ z ≠ 0 := fun ψ hψ z hz h0 => by
    have h := hψ z
    rw [h0, HahnSeries.orderTop_zero] at h
    exact hz (HahnSeries.orderTop_eq_top.1 h.symm)
  have key : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ (z : A) (s : Finset ℤ) (c : ℤ → K) (M : ℤ),
      (M : WithTop ℤ) ≤ ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop →
      (M : WithTop ℤ) ≤ (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n).orderTop := by
    intro ψ hψ z s c M hM
    set E : ℕ := s.sup fun n => n.toNat
    set E' : ℕ := s.sup fun n => (-n).toNat
    have hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E := fun n hn => by
      have h1 : (-n).toNat ≤ E' := Finset.le_sup (f := fun n : ℤ => (-n).toNat) hn
      have h2 : n.toNat ≤ E := Finset.le_sup (f := fun n : ℤ => n.toNat) hn
      omega
    set w : A := a ^ E' * b ^ E * z - ∑ n ∈ s, c n • (a ^ (n + E').toNat * b ^ ((E : ℤ) - n).toNat) with h_step_hyp_24272
    have h_step_hyp_18654 := coeff_ne_zero_of_val_lem ψ hψ a ha
    have h_eq_hyp_188 := coeff_ne_zero_of_val_lem ψ hψ b hb
    have e1 : (w : K⸨X⸩) = (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E *
        ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n) := by
      rw [← sum_mem_lem_1922 _ _ _ ha hb s c E E' hs, h_step_hyp_24272]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
      rw [Algebra.smul_def, polynomial_rings_eq_lem_646]
    have e2 : ψ w = ψ a ^ E' * ψ b ^ E * (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n) := by
      rw [← sum_mem_lem_1922 _ _ _ h_step_hyp_18654 h_eq_hyp_188 s c E E' hs, h_step_hyp_24272]
      simp only [map_sub, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, map_pow, map_pow, polynomial_rings_eq_lem_646]
    set r := (z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n
    set r' := ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n
    by_cases hr' : r' = 0
    · rw [hr', HahnSeries.orderTop_zero]
      exact le_top
    have hD : (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have hD' : ψ a ^ E' * ψ b ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_hyp_18654) (pow_ne_zero _ h_eq_hyp_188)
    have hw' : ψ w ≠ 0 := by
      rw [e2]
      exact mul_ne_zero hD' hr'
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      intro h
      apply hw'
      have h_step_hyp_1988 : w = 0 := Subtype.ext h
      rw [h_step_hyp_1988, map_zero]
    have hr : r ≠ 0 := by
      intro h
      apply hw0
      rw [e1, h, mul_zero]
    have hwo : (ψ w).order = (w : K⸨X⸩).order := by
      have h := hψ w
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw', ← HahnSeries.order_eq_orderTop_of_ne_zero hw0] at h
      exact_mod_cast h
    have h_step_hyp_48892 : (ψ a ^ E' * ψ b ^ E).order = ((a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E).order := by
      have h := hψ (a ^ E' * b ^ E)
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hD', ← HahnSeries.order_eq_orderTop_of_ne_zero hD] at h
      exact_mod_cast h
    rw [e2, e1, HahnSeries.order_mul hD' hr', HahnSeries.order_mul hD hr, h_step_hyp_48892] at hwo
    have hro : r'.order = r.order := by omega
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr'] 
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr] at hM
    rw [hro]
    exact hM
  refine AlgHom.ext fun z => ?_
  have h_eq_hyp_2650 := coeff_ne_zero_of_val_lem ψ₁ h₁ b hb
  have h_eq_hyp_7598 := coeff_ne_zero_of_val_lem ψ₂ h₂ b hb
  have hτ : ψ₁ a * (ψ₁ b)⁻¹ = ψ₂ a * (ψ₂ b)⁻¹ := by
    field_simp
    linear_combination hab
  apply sub_eq_zero.1
  apply core_arithmetic_eq_zero_lem_62
  intro M
  obtain ⟨s, c, hM⟩ := h_step_hyp_1224 z M
  have linear_recurrence_eq_lem_486 := key ψ₁ h₁ z s c M hM
  have linear_recurrence_eq_lem_500 := key ψ₂ h₂ z s c M hM
  rw [hτ] at linear_recurrence_eq_lem_486
  have h := (HahnSeries.addVal ℤ K).map_sub (ψ₁ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
    (ψ₂ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
  simp only [HahnSeries.addVal_apply, sub_sub_sub_cancel_right] at h
  exact le_trans (le_min linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500) h

private theorem polynomial_rings_mem_of_mvpoly_poly_lem {A : Subalgebra K K⸨X⸩} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} {x : K⸨X⸩} :
    x ∈ A.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm x ∈ A := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

private theorem core_arithmetic_prop_lem_1068 (hS : WittSubspaceNs56) {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) :
    IsCoeffEqZeroPred6 μ⁻¹ Φ.symm :=
  (((hS.val_fld_4804 K).2 μ).2 Φ hΦ).1

private theorem core_arithmetic_prop_lem_3760 (hS : WittSubspaceNs56) {μ ν : Kˣ} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ)
    (hΨ : IsCoeffEqZeroPred6 ν Ψ) : IsCoeffEqZeroPred6 (μ * ν) (Φ.trans Ψ) :=
  (((hS.val_fld_4804 K).2 μ).2 Φ hΦ).2.1 ν Ψ hΨ

private theorem core_arithmetic_prop_lem_3734 (hS : WittSubspaceNs56) {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {μ : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsCoeffEqZeroPred6 μ Φ) : ∃ C' : CoreArithmeticNs2430 K g, C'.CoreArithmeticModelNs ∧ C'.PolynomialRingsNs34 ∧ C.MatrixLinearNs62 C' μ Φ := by
  obtain ⟨hneg, h_step_hyp_30238, -⟩ := (hS.val_fld_5536 K g C.ring).2 C hC rfl
  have h_step_hyp_30152 : ∀ f : K⸨X⸩, (Φ f).order = f.order := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · have h := core_arithmetic_eq_lem_7516 hΦ f
      have hf' : Φ f ≠ 0 := by simpa using hf
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf', ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h
      exact_mod_cast h
  have hmem : ∀ y, y ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm y ∈ C.ring := fun y => polynomial_rings_mem_of_mvpoly_poly_lem
  have h1 : ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≤ 0 := by
    intro f hf
    have h := hneg _ ((hmem f).1 hf)
    rwa [← h_step_hyp_30152, AlgEquiv.apply_symm_apply] at h
  have h2 : {k : ℕ | ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≠ -k}.encard = g := by
    convert h_step_hyp_30238 using 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' := h (Φ f) ((hmem _).2 (by simpa using hf))
      rwa [h_step_hyp_30152] at h'
    · intro h f hf
      have h' := h _ ((hmem f).1 hf)
      rwa [← h_step_hyp_30152, AlgEquiv.apply_symm_apply] at h'
  obtain ⟨C', core_arithmetic_eq_lem_15176, he, hr⟩ := (hS.val_fld_5536 K g (C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩))).1 h1 h2
  exact ⟨C', core_arithmetic_eq_lem_15176, he, hΦ, hr.symm⟩

private theorem core_arithmetic_eq_lem_23478 (hS : WittSubspaceNs56) (hN : DyadicSignedPlaquetteExpansion) {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {μ : Kˣ}
    (hg : 0 < g) (h_step_hyp_47216 : (small g : K) ≠ 0) {C' : CoreArithmeticNs2430 K g} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hΦ : C.MatrixLinearNs62 C' μ Φ) (hΨ : C.MatrixLinearNs62 C' μ Ψ) : Φ = Ψ := by
  have hu : IsUnit (small g : K) := h_step_hyp_47216.isUnit
  obtain ⟨D, h_step_hyp_43102, h_step_hyp_47186, -, hD⟩ := core_arithmetic_prop_lem_3734 hS hC (hS.val_fld_4804 K).1
  obtain ⟨-, ⟨b, D', ⟨⟨-, h_mem_hyp_2736, -, Θ, hΘ, -⟩, h_step_hyp_31106, -⟩, h_eq_hyp_8742⟩, -⟩ := hN K g D hg hu h_step_hyp_43102 h_step_hyp_47186
  have h_iff_hyp_90 : ∀ x, x ∈ D'.ring ↔ Θ.symm x ∈ C.ring := fun x => by
    rw [← hΘ.2, polynomial_rings_mem_of_mvpoly_poly_lem, ← hD, polynomial_rings_mem_of_mvpoly_poly_lem]
    rfl
  have h_iff_hyp_60 : ∀ y, Φ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΦ.2, polynomial_rings_mem_of_mvpoly_poly_lem, AlgEquiv.symm_apply_apply]
  have h_iff_hyp_56 : ∀ y, Ψ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΨ.2, polynomial_rings_mem_of_mvpoly_poly_lem, AlgEquiv.symm_apply_apply]
  set χ := Θ.symm.trans ((Φ.trans Ψ.symm).trans Θ) with h_step_hyp_9744
  have hχ : IsCoeffEqZeroPred6 1 χ := by
    have h := core_arithmetic_prop_lem_3760 hS (core_arithmetic_prop_lem_1068 hS hΘ.1)
      (core_arithmetic_prop_lem_3760 hS (core_arithmetic_prop_lem_3760 hS hΦ.1 (core_arithmetic_prop_lem_1068 hS hΨ.1)) hΘ.1)
    simpa using h
  have h_step_hyp_45468 : D'.ring.map (χ : K⸨X⸩ →ₐ[K] K⸨X⸩) = D'.ring := by
    ext x
    rw [polynomial_rings_mem_of_mvpoly_poly_lem, h_iff_hyp_90, h_iff_hyp_90]
    have h := h_iff_hyp_60 (Φ.symm (Ψ (Θ.symm x)))
    rw [AlgEquiv.apply_symm_apply, h_iff_hyp_56] at h
    simpa [h_step_hyp_9744] using h.symm
  obtain ⟨-, h_step_hyp_23344⟩ := (hN K g D' hg hu h_mem_hyp_2736 h_eq_hyp_8742).2.2 D' χ h_step_hyp_31106 h_mem_hyp_2736 h_step_hyp_31106 rfl ⟨hχ, h_step_hyp_45468⟩
  refine AlgEquiv.ext fun y => ?_
  have h := DFunLike.congr_fun h_step_hyp_23344 (Θ y)
  simp only [h_step_hyp_9744, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.coe_refl, id_eq] at h
  have h' := Θ.injective h
  rw [AlgEquiv.symm_apply_eq] at h'
  exact h'

private theorem core_arithmetic_exists_lem_834 (hS : WittSubspaceNs56) {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {μ : Kˣ}
    (ι : C.ring →ₐ[K] K⸨X⸩)
    (hι : ∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) :
    ∃ Φ, IsCoeffEqZeroPred6 μ Φ ∧ ∀ f, ι f = Φ f.1 := by
  have h_step_hyp_18768 := (hS.val_fld_5560 K g C hC).2.1
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  set a : C.ring := ⟨C.f (2 * g), hmem _⟩ with ha
  set b : C.ring := ⟨C.f (2 * g + 1), hmem _⟩ with hb
  obtain ⟨ha0, hao, matrix_linear_ne_zero_lem_686⟩ := matrix_linear_ne_zero_lem_484 (h_step_hyp_18768 (2 * g) le_rfl)
  obtain ⟨polynomial_rings_eq_lem_496, hbo, hbl⟩ := matrix_linear_ne_zero_lem_484 (h_step_hyp_18768 (2 * g + 1) (by omega))
  have h_step_hyp_2944 : ∀ f : C.ring, f.1 ≠ 0 → ι f ≠ 0 := fun f hf h0 => by
    have h := (hι f).2
    rw [h0, HahnSeries.leadingCoeff_zero] at h
    exact mul_ne_zero (zpow_ne_zero _ μ.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 hf) h.symm
  have h_step_hyp_55098 : ∀ f : C.ring, (ι f).orderTop = f.1.orderTop := fun f => by
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      simp [this]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero (h_step_hyp_2944 f hf),
        (hι f).1]
  have h_le_hyp_6602 := h_step_hyp_2944 a ha0
  have h_ne_zero_hyp_914 := h_step_hyp_2944 b polynomial_rings_eq_lem_496
  set t := (a : K⸨X⸩) * (b : K⸨X⸩)⁻¹ with ht
  set t' := ι a * (ι b)⁻¹ with ht'
  have matrix_linear_exists_lem_1318 : t ≠ 0 := mul_ne_zero ha0 (inv_ne_zero polynomial_rings_eq_lem_496)
  have h_ne_zero_hyp_1562 : t' ≠ 0 := mul_ne_zero h_le_hyp_6602 (inv_ne_zero h_ne_zero_hyp_914)
  have val_prod_le_lem_4 : t * b = a := inv_mul_cancel_right₀ polynomial_rings_eq_lem_496 _
  have h_step_hyp_28832 : t' * ι b = ι a := inv_mul_cancel_right₀ h_ne_zero_hyp_914 _
  have hto : t.order = 1 := by
    have h := HahnSeries.order_mul matrix_linear_exists_lem_1318 polynomial_rings_eq_lem_496
    rw [val_prod_le_lem_4, hao, hbo] at h
    push_cast at h
    omega
  have core_arithmetic_prop_lem_1342 : t.leadingCoeff = 1 := by
    have h := HahnSeries.leadingCoeff_mul t (b : K⸨X⸩)
    rw [val_prod_le_lem_4, matrix_linear_ne_zero_lem_686, hbl, mul_one] at h
    exact h.symm
  have h_step_hyp_2064 : t'.order = 1 := by
    have h := HahnSeries.order_mul h_ne_zero_hyp_1562 h_ne_zero_hyp_914
    rw [h_step_hyp_28832, (hι a).1, (hι b).1, hao, hbo] at h
    push_cast at h
    omega
  have h_step_hyp_42806 : t'.leadingCoeff = μ := by
    have h := HahnSeries.leadingCoeff_mul t' (ι b)
    rw [h_step_hyp_28832, (hι a).2, (hι b).2, hao, hbo, matrix_linear_ne_zero_lem_686, hbl, mul_one, mul_one] at h
    have hμ : (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ μ.ne_zero
    have e : (μ : K) ^ (-((2 * g : ℕ) : ℤ)) = (μ : K) * (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ μ.ne_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact (mul_right_cancel₀ hμ h).symm
  obtain ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := coeff_eq_zero_lem_244 hto core_arithmetic_prop_lem_1342
  obtain ⟨h_le_hyp_13002, h_step_hyp_51682⟩ := coeff_eq_zero_lem_244 h_step_hyp_2064 h_step_hyp_42806
  obtain ⟨Θ, hΘ, h_le_hyp_14390⟩ := (hS.val_fld_1160 K 1 t (by simpa using core_arithmetic_eq_lem_1284) polynomial_rings_eq_lem_2624).exists
  obtain ⟨Ψ, hΨ, h_step_hyp_39122⟩ := (hS.val_fld_1160 K μ t' h_le_hyp_13002 h_step_hyp_51682).exists
  have hΦ : IsCoeffEqZeroPred6 μ (Θ.symm.trans Ψ) := by
    simpa using core_arithmetic_prop_lem_3760 hS (core_arithmetic_prop_lem_1068 hS hΘ) hΨ
  refine ⟨Θ.symm.trans Ψ, hΦ, ?_⟩
  have h_eventually_hyp_172 : (Θ.symm.trans Ψ) t = t' := by
    rw [AlgEquiv.trans_apply, ← h_le_hyp_14390, AlgEquiv.symm_apply_apply, h_step_hyp_39122]
  have h_step_hyp_11622 : (Θ.symm.trans Ψ) (b : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 polynomial_rings_eq_lem_496
  have hab : ι a * (Θ.symm.trans Ψ) b = (Θ.symm.trans Ψ) a * ι b := by
    rw [ht, map_mul, map_inv₀, ht'] at h_eventually_hyp_172
    field_simp at h_eventually_hyp_172
    linear_combination -h_eventually_hyp_172
  have h := core_arithmetic_eq_of_sum_lem_60 C.ring ι (((Θ.symm.trans Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : K⸨X⸩ →ₐ[K] K⸨X⸩).comp C.ring.val)
    h_step_hyp_55098 (fun z => by simpa using core_arithmetic_eq_lem_7516 hΦ z) a b ha0 polynomial_rings_eq_lem_496 (by simpa using hab)
    (fun z M => by simpa [h_le_hyp_14390] using witt_subspace_le_of_matrix_zmod_lem hΘ z M)
  intro f
  simpa using DFunLike.congr_fun h f

theorem core_arithmetic_eq_lem_8372 : IsCoreArithmeticEqPred1178 := by
  intro hS hN K _ g C μ hC
  exact ⟨fun C' Φ Ψ hg hs hΦ hΨ => core_arithmetic_eq_lem_23478 hS hN hC hg hs hΦ hΨ,
    fun Φ hΦ => core_arithmetic_prop_lem_3734 hS hC hΦ, fun ι hι => core_arithmetic_exists_lem_834 hS hC ι hι⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
