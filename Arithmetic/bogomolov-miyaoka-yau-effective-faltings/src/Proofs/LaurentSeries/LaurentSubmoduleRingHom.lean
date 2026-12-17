import Proofs.Measure.MeasurableMeasureIntegral42
import Proofs.Derivation.DerivationPowerSeriesLaurentEq
import Proofs.Polynomial.PolyLaurentLinIndepEq
import Proofs.PowerSeries.PowerSeriesLaurentSubmoduleNeZero

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs5246
open AuxNs3968 AuxNs3968.AuxNs204

private def aux_sym_367 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem aux_lem_471 {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) :
    LaurentSeries.derivative E (y.map (algebraMap F E)) = (LaurentSeries.derivative F y).map (algebraMap F E) := by
  ext n; simp

private theorem coeff_eq_zero_of_laurent_lem {E : Type} [Field E] {x y : E⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) : (∀ n < 0, (x * y).coeff n = 0) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hxo : 0 ≤ x.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx0 (by rw [HahnSeries.leadingCoeff_eq]; exact hx _ (not_le.mp h))
  have hyo : 0 ≤ y.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 (by rw [HahnSeries.leadingCoeff_eq]; exact hy _ (not_le.mp h))
  have hmo := HahnSeries.order_mul hx0 hy0
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega), ?_⟩
  rcases hxo.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  rcases hyo.lt_or_eq with h' | h'
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h', mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  have hc := HahnSeries.coeff_mul_order_add_order x y
  rw [← h, ← h', add_zero, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← h'] at hc
  exact hc

private theorem of_laurent_lem_10 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : AuxNs2916 k y := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
  rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

private theorem mem_of_laurent_submodule_lem_2 {E : Type} [Field E] {s : Set E⸨X⸩} {f : E⸨X⸩}
    (h : f ∈ Submodule.span E s) : f ∈ Algebra.adjoin E s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mem_of_laurent_subalgebra_lem_7 _ a hx

theorem aux_lem_18482 : auxDef_6607 := by
  intro cells F E _ _ _ g A v ι μ hg hA hD
  obtain ⟨hμ, hι, hk⟩ := hD
  obtain ⟨Φ, hΦ, h_step_37673, C, hC, h_step_26678⟩ := AuxNs1905.PowerSeriesLaurentNs7.laurent_alg_hom_eq_of_subalgebra_lem_4 cells hA ι (Units.mk0 μ hμ) hι
  have h_step_26873 : ∀ f ∈ Submodule.span E (Set.range ι), f ∈ Algebra.adjoin E (Set.range ι) :=
    fun f hf => mem_of_laurent_submodule_lem_2 hf
  obtain ⟨y, hyA, hyo, aux_sym_4173, hyv⟩ := hk (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨z, h_step_19002, h_step_49849, h_step_8231, aux_sym_6080⟩ := hk (2 * g + 1) ⟨by omega, by omega⟩
  have h_step_50446 : AuxNs2916 (2 * g) y := of_laurent_lem_10 hyo aux_sym_4173
  have h_step_9658 : AuxNs2916 (2 * g + 1) z := of_laurent_lem_10 (by rw [h_step_49849]) h_step_8231
  have h_step_9260 : y ∈ Algebra.adjoin E (Set.range ι) := h_step_26873 y hyA
  have h_step_41588 : z ∈ Algebra.adjoin E (Set.range ι) := h_step_26873 z h_step_19002
  set J := LaurentSeries.derivative E (Φ (single 1 1)) with aux_sym_5952
  refine ⟨(Φ : E⸨X⸩ →+* E⸨X⸩).comp (aux_sym_367 F E), J, y, z, fun a => h_step_37673 a, fun f => ?_, fun m f hf => ?_,
    ⟨h_step_9260, h_step_41588, h_step_50446, h_step_9658, hyv, aux_sym_6080, AuxNs1905.AuxNs164.ne_zero_of_laurent_subalgebra_lem_3 cells.aux_sym_10313.aux_sym_9094 hg C hC h_step_26678
      h_step_9260 h_step_41588 h_step_50446 h_step_9658⟩⟩
  · show LaurentSeries.derivative E (Φ (f.map (algebraMap F E))) = Φ ((LaurentSeries.derivative F f).map _) * J
    rw [AuxNs1905.AuxNs159.laurent_of_alg_hom_lem hΦ, aux_lem_471]
  · have hf' : ∀ n < 0, (f.map (algebraMap F E)).coeff n = 0 := fun n hn => by simp [hf n hn]
    obtain ⟨h_step_31866, h_step_52619⟩ := hΦ 0 _ hf'
    have hX : ∀ n < (1 : ℤ), (single 1 (1 : E) : E⸨X⸩).coeff n = 0 := fun n hn => by
      simp [show n ≠ 1 by omega]
    obtain ⟨hX1, hX2⟩ := hΦ 1 _ hX
    have h_step_21458 : ∀ n, J.coeff n = ((n + 1 : ℤ) : E) * (Φ (single 1 1)).coeff (n + 1) := fun n => by
      rw [aux_sym_5952, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul]
      simp only [Nat.cast_one]
    have h_step_6853 : ∀ n < 0, J.coeff n = 0 := fun n hn => by rw [h_step_21458, hX1 _ (by omega), mul_zero]
    have h_step_35628 : J.coeff 0 = μ := by
      rw [h_step_21458, zero_add, hX2]; simp
    have aux_sym_5406 : ∀ k : ℕ, (∀ n < 0, (J ^ k).coeff n = 0) ∧ (J ^ k).coeff 0 = μ ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp [HahnSeries.coeff_one]⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := coeff_eq_zero_of_laurent_lem ih.1 h_step_6853
        exact ⟨by rw [pow_succ]; exact h1, by rw [pow_succ, h2, ih.2, h_step_35628, pow_succ]⟩
    obtain ⟨h1, h2⟩ := coeff_eq_zero_of_laurent_lem h_step_31866 (aux_sym_5406 m).1
    refine ⟨h1, ?_⟩
    show (Φ (f.map (algebraMap F E)) * J ^ m).coeff 0 = _
    rw [h2, h_step_52619, (aux_sym_5406 m).2]
    simp [mul_comm]

end aux_sym_5167.aux_sym_7962.AuxNs5246
