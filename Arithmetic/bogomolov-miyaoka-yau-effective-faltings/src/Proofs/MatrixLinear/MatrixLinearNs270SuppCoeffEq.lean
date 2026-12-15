import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.MatrixLinearNs270

open Arithmetic2.MilnorWood Arithmetic2.MilnorWood.Genus Arithmetic2.MilnorWood.CoreArithmeticNs2162

private theorem supp_coeff_eq_lem_6 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem schemes_curves_eq_lem_556 {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    value_2 p (y + z) = value_2 p y + value_2 p z := by
  unfold value_2
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (supp_coeff_eq_lem_6 p y) (supp_coeff_eq_lem_6 p z)

private theorem combinatorics_graph_eq_of_coeff_lem_6 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    value_2 p (c • y) = c * value_2 p y := by
  unfold value_2
  rw [mul_finsum' _ _ (supp_coeff_eq_lem_6 p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem schemes_curves_iff_lem_130 {R : Type} [CommRing R] (p : ℕ → R) : value_2 p 0 = 0 := by
  simp [value_2]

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

theorem matrix_linear_prop_lem_1782 (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : CoreArithmeticNs2430 F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.CoreArithmeticModelNs) (hΦ : IsCoeffEqZeroPred6 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, IsWittSubspacePropPred52 C (p i)) (h_step_hyp_21146 : ∀ i (a : A), χ i a = value_2 (p i) (Φ a))
    (D : SchemesCurvesNs12 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.CoreArithmeticModelNs)
    (hiso : ((⟨C, p⟩ : SchemesCurvesNs12 F g n).map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι μ := by
  have hS := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  have hΨ : (C.map (algebraMap F E)).MatrixLinearNs62 D.toCoreArithmeticNs2430 1 Ψ := hiso.1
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
  have h_eq_hyp_8790 := ((hS.val_fld_5560 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have h_step_hyp_49208 : ∀ i, IsWittSubspacePropPred52 (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((core_arithmetic_eq_lem_4442 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have h_eq_hyp_1006 : ∀ i (a : A), algebraMap F E (χ i a) = value_2 (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [h_step_hyp_21146]
    exact (((core_arithmetic_eq_lem_4442 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have h_step_hyp_57016 : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = value_2 (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, h_eq_hyp_1006]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, schemes_curves_iff_lem_130]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', h_abs_hyp_122⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), schemes_curves_eq_lem_556, hci, h_abs_hyp_122]
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), Genus.core_arithmetic_eq_lem_21502, Genus.core_arithmetic_eq_lem_21502, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), combinatorics_graph_eq_of_coeff_lem_6, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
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
    have h_step_hyp_18768 : CoreArithmeticEchelonNs2 k (D.f k) := (hS.val_fld_5560 E g D.toCoreArithmeticNs2430 hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_mem_hyp_1386 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at h_mem_hyp_1386
      obtain ⟨a, ha, h_ne_hyp_46⟩ := Subalgebra.mem_map.1 h_mem_hyp_1386
      refine ⟨⟨a, ha⟩, ?_⟩
      show matrixLinearDef_54 F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_ne_hyp_46]
      rfl
    have h_step_hyp_11284 := ((hS.val_fld_5560 E g _ h_eq_hyp_8790).1 y).1 hy
    have h_lt_hyp_1766 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_step_hyp_11284]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := h_step_hyp_57016 y h_lt_hyp_1766
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_cont_hyp_160, h_val_hyp_204, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have h_step_hyp_11542 : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), h_step_hyp_11542, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_step_hyp_18768.2 m hm, mul_zero, mul_zero]
    have matrix_linear_le_lem_796 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_step_hyp_18768.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := coeff_eq_lem_576 polynomial_rings_le_of_mvpoly_poly_lem_152 (by rw [matrix_linear_le_lem_796]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, matrix_linear_le_lem_796], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, CoreArithmeticNs2430.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have zmodDef_48 : value_2 (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((core_arithmetic_eq_lem_4442 E g _ h_eq_hyp_8790).2 _ (h_step_hyp_49208 i)).2.2.2.2.2 D.toCoreArithmeticNs2430 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((core_arithmetic_eq_lem_4442 E g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← zmodDef_48, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.MatrixLinearNs270
