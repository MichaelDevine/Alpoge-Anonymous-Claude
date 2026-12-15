import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

private theorem coeff_eq_lem_576 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have IsSumExistsPred28 : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) IsSumExistsPred28
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def matrixLinearDef_54 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_eq_lem_144 {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (matrixLinearDef_54 F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem matrix_linear_eq_lem_3604 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem matrix_linear_eq_lem_8686 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    matrixLinearDef_54 F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [coeff_eq_lem_144, Genus.matrix_linear_le_lem_1900, matrix_linear_eq_lem_3604]
  by_cases h : n = 0 <;> simp [h]

private theorem matrix_linear_eq_lem_4066 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [matrix_linear_eq_lem_3604, Genus.matrix_linear_le_lem_1900]

theorem matrix_linear_eq_lem_12024 : IsCoreArithmeticEqPred826 := by
  intro hS F E _ _ _ g A C Φ D Ψ μ v hC hΦ hA hD hΨ hμ hbound
  set h_step_hyp_27930 : Eˣ := Units.mk0 μ hμ with h_ne_zero_hyp_122
  have h_val_hyp_204 : ∀ n : ℤ, ((h_step_hyp_27930 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_ne_zero_hyp_122, Units.val_mk0]
  obtain ⟨σ, hσ, h_cont_hyp_160⟩ := ((hS.val_fld_4804 E).2 h_step_hyp_27930).1
  let ρ : A →+* E⸨X⸩ := (matrixLinearDef_54 F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (matrixLinearDef_54 F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, matrix_linear_eq_lem_8686, matrix_linear_eq_lem_4066,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, h_mem_hyp_3100⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (matrixLinearDef_54 F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [coeff_eq_lem_144, h1 m hm, map_zero]
    obtain ⟨h3, h_step_hyp_31410⟩ := hΨ.1 n _ h2
    obtain ⟨h4, h_le_hyp_4648⟩ := hσ n _ h3
    have zmodDef_48 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (matrixLinearDef_54 F E (Φ f.1)))).coeff n = _
      rw [h_le_hyp_4648, h_step_hyp_31410, coeff_eq_lem_144, h_mem_hyp_3100, h_val_hyp_204]
      simp
    have coeff_ne_zero_of_val_lem : (ι f).coeff n ≠ 0 := by
      rw [zmodDef_48]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := coeff_eq_lem_576 (fun m hm => by rw [hι]; exact h4 m hm) coeff_ne_zero_of_val_lem
    refine ⟨ho, ?_⟩
    rw [hl, zmodDef_48, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have h_step_hyp_18768 : CoreArithmeticEchelonNs2 k (D.f k) := (hS.val_fld_5560 E g D hD).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_mem_hyp_1386 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hA] at h_mem_hyp_1386
      obtain ⟨a, ha, h_ne_hyp_46⟩ := Subalgebra.mem_map.1 h_mem_hyp_1386
      refine ⟨⟨a, ha⟩, ?_⟩
      show matrixLinearDef_54 F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_ne_hyp_46]
      rfl
    have h_eq_hyp_8790 := ((hS.val_fld_5560 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
    have h_step_hyp_11284 := ((hS.val_fld_5560 E g _ h_eq_hyp_8790).1 y).1 hy
    have h_lt_hyp_1766 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_step_hyp_11284]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    have h_eq_hyp_3724 : σ (D.f k) ∈ Submodule.span E (Set.range ι) := by
      rw [← hyk]
      change σ (Ψ y) ∈ _
      clear hyk h_step_hyp_11284 hy
      induction h_lt_hyp_1766 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, (hι a).symm⟩
      | zero => simp
      | add z z' _ _ hz hz' =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hz hz'
      | smul c z _ hz =>
        rw [Genus.core_arithmetic_eq_lem_21502, Genus.core_arithmetic_eq_lem_21502]
        exact Submodule.smul_mem _ _ hz
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_cont_hyp_160, h_val_hyp_204, smul_eq_mul]
    refine ⟨μ ^ k • σ (D.f k), Submodule.smul_mem _ _ h_eq_hyp_3724, ?_⟩
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_step_hyp_18768.2 m hm, mul_zero, mul_zero]
    have matrix_linear_le_lem_796 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_step_hyp_18768.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := coeff_eq_lem_576 polynomial_rings_le_of_mvpoly_poly_lem_152 (by rw [matrix_linear_le_lem_796]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, matrix_linear_le_lem_796], fun n => ?_⟩
    by_cases hn : n < -(k : ℤ)
    · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 n hn, map_zero]
      exact zero_le_one
    · obtain ⟨w, hw⟩ : ∃ w : ℕ, n = (w : ℤ) - k := ⟨(n + k).toNat, by omega⟩
      have heq : (μ ^ k • σ (D.f k)).coeff n = μ ^ w * D.c k w := by
        rw [hcoeff, ← mul_assoc, CoreArithmeticNs2430.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
        congr 2
        omega
      rw [heq]
      exact hbound k hk w

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
