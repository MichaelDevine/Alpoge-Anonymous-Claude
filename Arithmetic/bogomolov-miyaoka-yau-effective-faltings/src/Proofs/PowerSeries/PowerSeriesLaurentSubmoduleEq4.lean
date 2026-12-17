import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

private theorem coeff_eq_of_laurent_lem_9 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have aux_sym_1561 : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) aux_sym_1561
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def aux_sym_367 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem alg_hom_coeff_eq_of_laurent_lem {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (aux_sym_367 F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem laurent_alg_hom_eq_lem_6 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem laurent_alg_hom_eq_lem_20 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    aux_sym_367 F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [alg_hom_coeff_eq_of_laurent_lem, AuxNs3968.laurent_alg_hom_eq_lem_28, laurent_alg_hom_eq_lem_6]
  by_cases h : n = 0 <;> simp [h]

private theorem laurent_alg_hom_eq_lem_8 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [laurent_alg_hom_eq_lem_6, AuxNs3968.laurent_alg_hom_eq_lem_28]

theorem aux_lem_28528 : auxDef_3930 := by
  intro hS F E _ _ _ g A C Φ D Ψ μ v hC hΦ hA hD hΨ hμ hbound
  set h_step_24683 : Eˣ := Units.mk0 μ hμ with h_step_3850
  have h_step_35181 : ∀ n : ℤ, ((h_step_24683 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_step_3850, Units.val_mk0]
  obtain ⟨σ, hσ, h_step_34771⟩ := ((hS.aux_sym_7914 E).2 h_step_24683).1
  let ρ : A →+* E⸨X⸩ := (aux_sym_367 F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (aux_sym_367 F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, laurent_alg_hom_eq_lem_20, laurent_alg_hom_eq_lem_8,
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
    obtain ⟨h1, h_step_40022⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (aux_sym_367 F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [alg_hom_coeff_eq_of_laurent_lem, h1 m hm, map_zero]
    obtain ⟨h3, h_step_27707⟩ := hΨ.1 n _ h2
    obtain ⟨h4, h_step_16828⟩ := hσ n _ h3
    have aux_sym_1515 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (aux_sym_367 F E (Φ f.1)))).coeff n = _
      rw [h_step_16828, h_step_27707, alg_hom_coeff_eq_of_laurent_lem, h_step_40022, h_step_35181]
      simp
    have aux_sym_8036 : (ι f).coeff n ≠ 0 := by
      rw [aux_sym_1515]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := coeff_eq_of_laurent_lem_9 (fun m hm => by rw [hι]; exact h4 m hm) aux_sym_8036
    refine ⟨ho, ?_⟩
    rw [hl, aux_sym_1515, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have h_step_16576 : AuxNs2916 k (D.f k) := (hS.aux_sym_9134 E g D hD).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_step_16956 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hA] at h_step_16956
      obtain ⟨a, ha, h_step_6138⟩ := Subalgebra.mem_map.1 h_step_16956
      refine ⟨⟨a, ha⟩, ?_⟩
      show aux_sym_367 F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_step_6138]
      rfl
    have h_step_50201 := ((hS.aux_sym_9134 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
    have h_step_9918 := ((hS.aux_sym_9134 E g _ h_step_50201).1 y).1 hy
    have h_step_42386 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_step_9918]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    have h_step_21113 : σ (D.f k) ∈ Submodule.span E (Set.range ι) := by
      rw [← hyk]
      change σ (Ψ y) ∈ _
      clear hyk h_step_9918 hy
      induction h_step_42386 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, (hι a).symm⟩
      | zero => simp
      | add z z' _ _ hz hz' =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hz hz'
      | smul c z _ hz =>
        rw [AuxNs3968.eq_of_laurent_alg_hom_lem_27, AuxNs3968.eq_of_laurent_alg_hom_lem_27]
        exact Submodule.smul_mem _ _ hz
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_step_34771, h_step_35181, smul_eq_mul]
    refine ⟨μ ^ k • σ (D.f k), Submodule.smul_mem _ _ h_step_21113, ?_⟩
    have aux_sym_8976 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_step_16576.2 m hm, mul_zero, mul_zero]
    have aux_sym_3753 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_step_16576.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := coeff_eq_of_laurent_lem_9 aux_sym_8976 (by rw [aux_sym_3753]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, aux_sym_3753], fun n => ?_⟩
    by_cases hn : n < -(k : ℤ)
    · rw [aux_sym_8976 n hn, map_zero]
      exact zero_le_one
    · obtain ⟨w, hw⟩ : ∃ w : ℕ, n = (w : ℤ) - k := ⟨(n + k).toNat, by omega⟩
      have heq : (μ ^ k • σ (D.f k)).coeff n = μ ^ w * D.c k w := by
        rw [hcoeff, ← mul_assoc, AuxStruct209.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
        congr 2
        omega
      rw [heq]
      exact hbound k hk w

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
