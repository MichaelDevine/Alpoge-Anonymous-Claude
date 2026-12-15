module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.ConvexMeasure.ConvexMeasureNs56WindowSumEq2612Part2
import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs56
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convex_le_lem_4 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.coeffAbsSumDef S) :=
  ConvexMeasureNs56.convex_le_lem_4 hS ho
private theorem convex_measure_le_lem_1960 (S : T.Sub ι) : 0 ≤ T.artinGaloisDef_56 S := ENNReal.toReal_nonneg
private theorem ConvexMeasureNs26.convex_measure_eq_lem_6718 (h : T.ConvexMeasureNs26 S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.artinGaloisDef_56 S) := by
  rw [convex_measure_eq_lem_1364 h hφ, convex_measure_eq_lem_3168 h hφ]

private theorem convex_measure_prop_lem_252 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.coeffAbsSumDef S φ = φ * r) : T.ConvexMeasureNs26 S := by
  have hr : rho T S = r := tendsto_nhds_unique (tendsto_eq_lem_474 hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.polynomial_rings_le_lem_388 t ht S hS) ((submodule_abs_le_lem_32 t hS convex_measure_le_lem_3976).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.polynomial_rings_le_lem_388 t ht S hS) ((submodule_abs_le_lem_32 t hS convex_measure_le_lem_3976).2 ho)) inf_le_left
  rw [T.prop_fld_2318, convex_measure_eq_lem_5016 hS ho ht, hr, ← convex_measure_eq_lem_1802 ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem convex_measure_iff_lem_190 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.ConvexMeasureNs26 S ↔ ∀ φ, 0 ≤ φ → T.coeffAbsSumDef S φ = φ * T.artinGaloisDef_56 S :=
  ⟨fun h φ hφ => by rw [coeffAbsSumDef, h.convex_measure_eq_lem_6718 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (convex_measure_le_lem_1960 S))],
    convex_measure_prop_lem_252 hS ho⟩
theorem card_eq_zero_lem_52 : T.ConvexMeasureNs26 (T.o.pow ι) ∧ T.artinGaloisDef_56 (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨convex_measure_le_lem_3976, le_rfl, fun t ht => inf_eq_right.2 (T.polynomial_rings_le_lem_388 t ht _ convex_measure_le_lem_3976)⟩, ?_⟩
  rw [artinGaloisDef_56, card_eq_lem_480 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem convex_measure_eq_zero_lem_876 : T.ConvexMeasureNs26 (⊥ : T.Sub ι) ∧ T.artinGaloisDef_56 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, convex_measure_mem_lem_446]⟩, by rw [artinGaloisDef_56, T.convex_measure_eq_zero_lem_766 bot_le, ENNReal.toReal_zero]⟩
theorem ConvexMeasureNs26.convex_measure_prop_lem_8 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') : T.ConvexMeasureNs26 (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, convex_measure_eq_lem_2640 t h.1 h'.1]⟩
theorem ConvexMeasureNs26.convex_measure_prop_of_matrix_lem_4 (h : T.ConvexMeasureNs26 S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.ConvexMeasureNs26 B) :
    T.ConvexMeasureNs26 (S ⊓ B.tensorLiouvilleDef_10 g) := by
  refine ⟨T.convex_measure_prop_of_matrix_lem_4 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.tensorPower t (T.o.pow ι) ≤ (T.tensorPower t (T.o.pow κ)).tensorLiouvilleDef_10 g := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 <| by
    rw [← convex_measure_eq_of_matrix_lem_154 t g convex_measure_le_lem_3976]
    exact (submodule_abs_le_lem_32 t (T.matrix_mem_fld_2 g _ convex_measure_le_lem_3976) convex_measure_le_lem_3976).2 (core_arithmetic_le_of_matrix_lem_12 g le_rfl)
  rw [convex_measure_eq_of_matrix_lem_60 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, CoreArithmeticNs170.Sub.matrix_eq_lem_32]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem ConvexMeasureNs26.convex_measure_eq_lem_4092 (h : T.ConvexMeasureNs26 S) {B : T.Sub κ} (hB : T.ConvexMeasureNs26 B) :
    T.ConvexMeasureNs26 (S.convex_measure_eq_lem_4092 B) ∧ T.artinGaloisDef_56 (S.convex_measure_eq_lem_4092 B) = T.artinGaloisDef_56 S + T.artinGaloisDef_56 B := by
  refine ⟨⟨T.prop_fld_1370 S h.1 B hB.1, by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128]; exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_498 h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128, convex_measure_eq_lem_2482 t convex_measure_le_lem_3976 convex_measure_le_lem_3976, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_5138, h.2.2 t ht, hB.2.2 t ht, convex_measure_eq_lem_2482 t h.1 hB.1]
  · rw [artinGaloisDef_56, CoreArithmeticNs170.Sub.matrix_eq_lem_128, convex_measure_eq_lem_2482 1 convex_measure_le_lem_3976 convex_measure_le_lem_3976, T.core_arithmetic_eq_lem_420, ENNReal.toReal_add
      (core_arithmetic_ne_lem_116 h.2.1 zero_le_one) (core_arithmetic_ne_lem_116 hB.2.1 zero_le_one), artinGaloisDef_56, artinGaloisDef_56]
theorem ConvexMeasureNs26.abs_le_lem_12 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (le : S ≤ S') (e : T.artinGaloisDef_56 S' ≤ T.artinGaloisDef_56 S) : S = S' := by
  refine le_antisymm le (convex_measure_le_lem_3230 h'.1 h.1 fun φ => T.strict ?_)
  have := convex_measure_eq_lem_1932 le φ
  rw [h'.convex_measure_eq_lem_6718 φ.cast_nonneg, h.convex_measure_eq_lem_6718 φ.cast_nonneg] at this
  have key : T.rel S' (T.coreArithmeticDef_804 φ S) + ENNReal.ofReal (φ * T.artinGaloisDef_56 S) ≤ 0 + ENNReal.ofReal (φ * T.artinGaloisDef_56 S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem ConvexMeasureNs26.convex_measure_eq_lem_4098 (h : T.ConvexMeasureNs26 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) = ENNReal.ofReal (t * T.artinGaloisDef_56 S) := convex_measure_eq_lem_3168 h ht
private theorem ConvexMeasureNs26.convex_measure_eq_lem_6488 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.coreArithmeticDef_804 φ S') = ENNReal.ofReal (φ * (T.artinGaloisDef_56 S - T.artinGaloisDef_56 S')) := by
  have := convex_measure_eq_lem_1932 le φ
  rw [h.convex_measure_eq_lem_6718 hφ, h'.convex_measure_eq_lem_6718 hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (convex_measure_le_lem_1960 _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem ConvexMeasureNs26.convex_measure_le_lem_4302 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.coreArithmeticDef_804 φ S') ≤ ENNReal.ofReal (φ * (T.artinGaloisDef_56 S - T.artinGaloisDef_56 (S ⊓ S'))) :=
  (T.convex_measure_le_lem_3936 S (sup_le_sup_right inf_le_right _)).trans_eq (h.convex_measure_eq_lem_6488 (h.convex_measure_prop_lem_8 h') inf_le_left hφ)

private theorem tendsto_eq_lem_370 (hS : S ∈ T.C ι) :
    T.ConvexMeasureNs488 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.tensorPower (-t) S) (T.IsAbsExistsPred10 S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.IsAbsExistsPred10 S) (T.coreArithmeticDef_804 φ (T.o.pow ι ⊓ T.tensorPower (-t) S))) atTop (𝓝 0) :=
  tendsto_eq_of_mono_lem_4 (fun _ => (T.C ι).inf_mem convex_measure_le_lem_3976 (T.submodule_lt_lem_10 _ S hS))
    (fun _ _ st => inf_le_inf_left _ (convex_measure_le_lem_3892 (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) convex_measure_le_lem_3976
    fun _ => inf_le_left
private theorem convex_measure_eq_lem_660 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.IsAbsExistsPred10 S) (T.tensorPower φ (T.o.pow ι)) = T.rel S (T.tensorPower φ S) := by
  have lim := ((tendsto_eq_lem_370 hS).2 φ).add ((tendsto_eq_lem_556 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.IsAbsExistsPred10 S) (T.tensorPower φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.tensorPower φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, convex_measure_eq_lem_2054 hS]
      exact (convex_measure_eq_lem_1932 ((tendsto_eq_lem_370 hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem tendsto_le_lem_26 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) = rho T S := by
  rw [artinGaloisDef_56, convex_measure_eq_lem_660 hS ho zero_le_one, rho]
theorem tendsto_le_lem_8 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.ConvexMeasureNs26 (T.IsAbsExistsPred10 S) ∧ S ≤ T.IsAbsExistsPred10 S ∧
    Tendsto (fun φ => T.coeffAbsSumDef S φ / φ) atTop (𝓝 (T.artinGaloisDef_56 (T.IsAbsExistsPred10 S))) := by
  have sp := (tendsto_eq_lem_370 hS).1
  have le : S ≤ T.IsAbsExistsPred10 S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, convex_measure_mem_lem_46 hS]))
  refine ⟨convex_measure_prop_lem_252 sp.1 (sp.2.2 _ convex_measure_le_lem_3976 fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := rho T S) fun φ hφ => ?_, le, ?_⟩
  · rw [coeffAbsSumDef, convex_measure_eq_lem_660 hS ho hφ, convex_measure_eq_lem_5016 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (convex_measure_le_lem_266 S))]
  · rw [tendsto_le_lem_26 hS ho]
    exact tendsto_eq_lem_474 hS ho
theorem convex_measure_le_lem_1360 (hS : S ∈ T.C ι) (h' : T.ConvexMeasureNs26 S') (le : S ≤ S') : T.IsAbsExistsPred10 S ≤ S' := by
  refine (tendsto_eq_lem_370 hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem convex_measure_le_lem_3976 (T.submodule_lt_lem_10 (-t) S' h'.1)
  refine (inf_le_inf_left _ ((submodule_abs_le_lem_32 _ hS h'.1).2 le)).trans ((submodule_abs_le_lem_32 t hX h'.1).1 ?_)
  rw [convex_measure_eq_lem_2640 t convex_measure_le_lem_3976 (T.submodule_lt_lem_10 _ S' h'.1), ← core_arithmetic_eq_lem_15122 _ _ h'.1, add_neg_cancel, convex_measure_mem_lem_46 h'.1, inf_comm,
    h'.2.2 t t.2]
theorem convex_measure_eq_lem_5830 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.IsAbsExistsPred10 (S ⊓ S') = T.IsAbsExistsPred10 S ⊓ T.IsAbsExistsPred10 S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (tendsto_le_lem_8 hS ho).1.convex_measure_prop_lem_8 (tendsto_le_lem_8 hS' ho').1
  have hs : T.IsAbsExistsPred10 S ⊔ T.IsAbsExistsPred10 S' ∈ T.C ι := (T.C ι).sup_mem (tendsto_le_lem_8 hS ho).1.1 (tendsto_le_lem_8 hS' ho').1.1
  have mvpolyPolyIdealDef_138 := tendsto_le_lem_8 hi (inf_le_left.trans ho)
  refine mvpolyPolyIdealDef_138.1.abs_le_lem_12 p ?_ ?_
  · exact le_inf (convex_measure_le_lem_1360 hi (tendsto_le_lem_8 hS ho).1 (inf_le_left.trans (tendsto_le_lem_8 hS ho).2.1))
      (convex_measure_le_lem_1360 hi (tendsto_le_lem_8 hS' ho').1 (inf_le_right.trans (tendsto_le_lem_8 hS' ho').2.1))
  · have := convex_measure_eq_lem_4242 (tendsto_le_lem_8 hS ho).1.1 (tendsto_le_lem_8 hS ho).1.2.1 (tendsto_le_lem_8 hS' ho').1.1 (tendsto_le_lem_8 hS' ho').1.2.1
    have m := convex_measure_le_lem_1862 ((T.C ι).sup_mem hS hS') hs (sup_le (tendsto_le_lem_8 hS ho).1.2.1 (tendsto_le_lem_8 hS' ho').1.2.1)
      (sup_le_sup (tendsto_le_lem_8 hS ho).2.1 (tendsto_le_lem_8 hS' ho').2.1)
    have := convex_measure_eq_lem_4242 hS ho hS' ho'
    rw [← convex_measure_le_lem_392 (tendsto_le_lem_8 hS ho).1, ← convex_measure_le_lem_392 (tendsto_le_lem_8 hS' ho').1, tendsto_le_lem_26 hS ho, tendsto_le_lem_26 hS' ho'] at *
    rw [convex_measure_le_lem_392 p, tendsto_le_lem_26 hi (inf_le_left.trans ho)]
    linarith
theorem convex_measure_eq_of_matrix_lem_50 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsAbsExistsPred10 ((T.IsAbsExistsPred10 S).map g) = T.IsAbsExistsPred10 (S.map g) := by
  have p := tendsto_le_lem_8 hS ho
  have hm := T.matrix_mem_fld_2 g _ p.1.1
  have hm' := tendsto_le_lem_8 hm (core_arithmetic_le_of_matrix_lem_12 g p.1.2.1)
  have hn := tendsto_le_lem_8 (T.matrix_mem_fld_2 g S hS) (core_arithmetic_le_of_matrix_lem_12 g ho)
  refine (hn.1.abs_le_lem_12 hm'.1 (convex_measure_le_lem_1360 (T.matrix_mem_fld_2 g S hS) hm'.1 ((CoreArithmeticNs170.Sub.matrix_le_lem_6 g p.2.1).trans hm'.2.1)) ?_).symm
  have k := matrix_le_lem_106 g hS
  have k' := matrix_le_lem_106 g p.1.1
  have a := convex_measure_eq_of_matrix_lem_120 g hS ho
  have b := convex_measure_eq_of_matrix_lem_120 g p.1.1 p.1.2.1
  have := convex_measure_le_lem_1862 k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [tendsto_le_lem_26 hm (core_arithmetic_le_of_matrix_lem_12 g p.1.2.1), tendsto_le_lem_26 (T.matrix_mem_fld_2 g S hS) (core_arithmetic_le_of_matrix_lem_12 g ho)]
  rw [← convex_measure_le_lem_392 p.1, tendsto_le_lem_26 hS ho] at b
  linarith
theorem convex_measure_eq_of_matrix_lem_90 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) = T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S.map g)) + T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥)) := by
  rw [tendsto_le_lem_26 hS ho, tendsto_le_lem_26 (T.matrix_mem_fld_2 g S hS) (core_arithmetic_le_of_matrix_lem_12 g ho), tendsto_le_lem_26 (matrix_le_lem_106 g hS) (inf_le_left.trans ho),
    convex_measure_eq_of_matrix_lem_120 g hS ho]
theorem convex_measure_eq_lem_5210 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S ⊔ S')) + T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S ⊓ S')) = T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) + T.artinGaloisDef_56 (T.IsAbsExistsPred10 S') := by
  rw [tendsto_le_lem_26 ((T.C ι).sup_mem hS hS') (sup_le ho ho'), tendsto_le_lem_26 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    tendsto_le_lem_26 hS ho, tendsto_le_lem_26 hS' ho', convex_measure_eq_lem_4242 hS ho hS' ho']

theorem card_integral_exists_of_integrable_lem {A : ℝ → T.Sub ι} (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.ConvexMeasureNs488 (Set.range fun b => T.tensorPower (-b) (A b)) n ∧
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = ∫ b, (T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  ConvexMeasureNs56.card_integral_exists_of_integrable_lem hA anti int
set_option linter.unusedVariables false in
theorem convex_measure_eq_lem_7226 {A : ℝ → T.Sub ι} (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.ConvexMeasureNs488 (Set.range fun b => T.tensorPower (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.tensorPower (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := core_arithmetic_exists_lem_18 (G := Set.range fun b => T.tensorPower (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.submodule_lt_lem_10 _ _ (hA c).1) ⟨b, congrArg (fun X => T.tensorPower (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.prop_fld_1106 ι hN) lub.1)) ▸ lub
end Closed2

end PlacedTensorLiouville
