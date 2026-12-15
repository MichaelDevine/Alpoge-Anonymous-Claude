module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart8
import Proofs.ConvexMeasure.ConvexMeasureNs56WindowSumEq2612
import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMem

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
private theorem ConvexMeasureNs26.convex_measure_eq_lem_6718 (h : T.ConvexMeasureNs26 S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.artinGaloisDef_56 S) :=
  (convex_measure_eq_lem_1364 h hφ).trans (convex_measure_eq_lem_3168 h hφ)
private theorem convex_measure_le_lem_1960 (S : T.Sub ι) : 0 ≤ T.artinGaloisDef_56 S := ENNReal.toReal_nonneg
private theorem convex_measure_prop_lem_252 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.coeffAbsSumDef S φ = φ * r) :
    T.ConvexMeasureNs26 S := by
  have hr : rho T S = r := tendsto_nhds_unique (tendsto_eq_lem_474 hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.tensorPower t S ≤ S ⊓ T.tensorPower t (T.o.pow ι) := le_inf (T.polynomial_rings_le_lem_388 t ht S hS) ((submodule_abs_le_lem_32 t hS convex_measure_le_lem_3976).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.prop_fld_2318, convex_measure_eq_lem_5016 hS ho ht, ← convex_measure_eq_lem_1802 ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem convex_measure_iff_lem_190 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.ConvexMeasureNs26 S ↔ ∀ φ, 0 ≤ φ → T.coeffAbsSumDef S φ = φ * T.artinGaloisDef_56 S :=
  ⟨fun h φ hφ => by rw [coeffAbsSumDef, h.convex_measure_eq_lem_6718 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (convex_measure_le_lem_1960 S))],
    convex_measure_prop_lem_252 hS ho⟩
theorem card_eq_zero_lem_52 : T.ConvexMeasureNs26 (T.o.pow ι) ∧ T.artinGaloisDef_56 (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨convex_measure_le_lem_3976, le_rfl, fun t ht => inf_eq_right.2 (T.polynomial_rings_le_lem_388 t ht _ convex_measure_le_lem_3976)⟩, by
    rw [artinGaloisDef_56, card_eq_lem_480 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem convex_measure_eq_zero_lem_876 : T.ConvexMeasureNs26 (⊥ : T.Sub ι) ∧ T.artinGaloisDef_56 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, convex_measure_mem_lem_446]⟩, by
    rw [artinGaloisDef_56, T.convex_measure_eq_zero_lem_766 bot_le, ENNReal.toReal_zero]⟩
theorem ConvexMeasureNs26.convex_measure_prop_lem_8 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') : T.ConvexMeasureNs26 (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [convex_measure_eq_lem_2640 t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem ConvexMeasureNs26.convex_measure_prop_of_matrix_lem_4 (h : T.ConvexMeasureNs26 S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.ConvexMeasureNs26 B) :
    T.ConvexMeasureNs26 (S ⊓ B.tensorLiouvilleDef_10 g) := by
  refine ⟨T.convex_measure_prop_of_matrix_lem_4 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.tensorPower t (T.o.pow ι) ≤ (T.tensorPower t (T.o.pow κ)).tensorLiouvilleDef_10 g := by
    rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, ← convex_measure_eq_of_matrix_lem_154 t g convex_measure_le_lem_3976]
    exact (submodule_abs_le_lem_32 t (T.matrix_mem_fld_2 g _ convex_measure_le_lem_3976) convex_measure_le_lem_3976).2 (core_arithmetic_le_of_matrix_lem_12 g le_rfl)
  rw [convex_measure_eq_of_matrix_lem_60 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, CoreArithmeticNs170.Sub.matrix_eq_lem_32, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem ConvexMeasureNs26.convex_measure_eq_lem_4092 (h : T.ConvexMeasureNs26 S) {B : T.Sub κ} (hB : T.ConvexMeasureNs26 B) :
    T.ConvexMeasureNs26 (S.convex_measure_eq_lem_4092 B) ∧ T.artinGaloisDef_56 (S.convex_measure_eq_lem_4092 B) = T.artinGaloisDef_56 S + T.artinGaloisDef_56 B := by
  have e : ∀ t, T.tensorPower t (T.o.pow (ι ⊕ κ)) = (T.tensorPower t (T.o.pow ι)).convex_measure_eq_lem_4092 (T.tensorPower t (T.o.pow κ)) := fun t => by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128, convex_measure_eq_lem_2482 t convex_measure_le_lem_3976 convex_measure_le_lem_3976]
  refine ⟨⟨T.prop_fld_1370 S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [CoreArithmeticNs170.Sub.matrix_eq_lem_128]
    exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_498 h.2.1 hB.2.1
  · rw [e, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_5138, h.2.2 t ht, hB.2.2 t ht, convex_measure_eq_lem_2482 t h.1 hB.1]
  · rw [artinGaloisDef_56, e, T.core_arithmetic_eq_lem_420, ENNReal.toReal_add (core_arithmetic_ne_lem_116 h.2.1 zero_le_one)
      (core_arithmetic_ne_lem_116 hB.2.1 zero_le_one), artinGaloisDef_56, artinGaloisDef_56]
private theorem ConvexMeasureNs26.convex_measure_eq_lem_6488 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.coreArithmeticDef_804 φ S') = ENNReal.ofReal (φ * (T.artinGaloisDef_56 S - T.artinGaloisDef_56 S')) := by
  have e := convex_measure_eq_lem_1932 le φ
  rw [h.convex_measure_eq_lem_6718 hφ, h'.convex_measure_eq_lem_6718 hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (convex_measure_le_lem_1960 S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem ConvexMeasureNs26.abs_le_lem_12 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (le : S ≤ S') (e : T.artinGaloisDef_56 S' ≤ T.artinGaloisDef_56 S) : S = S' :=
  le_antisymm le <| convex_measure_le_lem_3230 h'.1 h.1 fun φ => T.strict <| by
    rw [h'.convex_measure_eq_lem_6488 h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem ConvexMeasureNs26.convex_measure_eq_lem_4098 (h : T.ConvexMeasureNs26 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.tensorPower t S) = ENNReal.ofReal (t * T.artinGaloisDef_56 S) := convex_measure_eq_lem_3168 h ht
theorem ConvexMeasureNs26.convex_measure_le_lem_4302 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.coreArithmeticDef_804 φ S') ≤ ENNReal.ofReal (φ * (T.artinGaloisDef_56 S - T.artinGaloisDef_56 (S ⊓ S'))) :=
  (T.convex_measure_le_lem_3936 S (sup_le_sup_right inf_le_right _)).trans_eq (h.convex_measure_eq_lem_6488 (h.convex_measure_prop_lem_8 h') inf_le_left hφ)

private theorem tendsto_eq_lem_370 (hS : S ∈ T.C ι) :
    T.ConvexMeasureNs488 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.tensorPower (-t) S) (T.IsAbsExistsPred10 S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.IsAbsExistsPred10 S) (T.coreArithmeticDef_804 φ (T.o.pow ι ⊓ T.tensorPower (-t) S))) atTop (𝓝 0) :=
  tendsto_eq_of_mono_lem_4 (fun _ => (T.C ι).inf_mem convex_measure_le_lem_3976 (T.submodule_lt_lem_10 _ S hS))
    (fun _ _ h => inf_le_inf_left _ (convex_measure_le_lem_3892 (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) convex_measure_le_lem_3976 fun _ => inf_le_left
private theorem convex_measure_eq_lem_660 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.IsAbsExistsPred10 S) (T.tensorPower φ (T.o.pow ι)) = T.rel S (T.tensorPower φ S) := by
  have lim := ((tendsto_eq_lem_370 hS).2 φ).add ((tendsto_eq_lem_556 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, convex_measure_eq_lem_2054 hS]
  exact convex_measure_eq_lem_1932 ((tendsto_eq_lem_370 hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem tendsto_le_lem_26 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) = rho T S := by
  rw [artinGaloisDef_56, convex_measure_eq_lem_660 hS ho zero_le_one, rho]
theorem tendsto_le_lem_8 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.ConvexMeasureNs26 (T.IsAbsExistsPred10 S) ∧ S ≤ T.IsAbsExistsPred10 S ∧
    Tendsto (fun φ => T.coeffAbsSumDef S φ / φ) atTop (𝓝 (T.artinGaloisDef_56 (T.IsAbsExistsPred10 S))) := by
  obtain ⟨mem, up, least⟩ := (tendsto_eq_lem_370 hS).1
  refine ⟨convex_measure_prop_lem_252 mem (least _ convex_measure_le_lem_3976 (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := rho T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), tendsto_le_lem_26 hS ho ▸ tendsto_eq_lem_474 hS ho⟩
  · rw [coeffAbsSumDef, convex_measure_eq_lem_660 hS ho hφ, convex_measure_eq_lem_5016 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (convex_measure_le_lem_266 S))]
  · simpa only [NNReal.coe_zero, neg_zero, convex_measure_mem_lem_46 hS, le_inf_iff, le_refl, and_true] using ho
theorem convex_measure_le_lem_1360 (hS : S ∈ T.C ι) (h' : T.ConvexMeasureNs26 S') (le : S ≤ S') : T.IsAbsExistsPred10 S ≤ S' := by
  refine (tendsto_eq_lem_370 hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.submodule_lt_lem_10 (-t) S hS
  rw [← submodule_abs_le_lem_32 t ((T.C ι).inf_mem convex_measure_le_lem_3976 ht) h'.1, convex_measure_eq_lem_2640 t convex_measure_le_lem_3976 ht, ← core_arithmetic_eq_lem_15122 _ _ hS, add_neg_cancel,
    convex_measure_mem_lem_46 hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem convex_measure_eq_lem_5830 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.IsAbsExistsPred10 (S ⊓ S') = T.IsAbsExistsPred10 S ⊓ T.IsAbsExistsPred10 S' := by
  obtain ⟨p, le, -⟩ := tendsto_le_lem_8 hS ho
  obtain ⟨p', le', -⟩ := tendsto_le_lem_8 hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (tendsto_le_lem_8 hi (inf_le_left.trans ho)).1.abs_le_lem_12 (p.convex_measure_prop_lem_8 p') (convex_measure_le_lem_1360 hi (p.convex_measure_prop_lem_8 p') (inf_le_inf le le')) ?_
  have e := convex_measure_eq_lem_4242 p.1 p.2.1 p'.1 p'.2.1
  rw [← convex_measure_le_lem_392 p, ← convex_measure_le_lem_392 p', tendsto_le_lem_26 hS ho, tendsto_le_lem_26 hS' ho', ← convex_measure_eq_lem_4242 hS ho hS' ho'] at e
  rw [tendsto_le_lem_26 hi (inf_le_left.trans ho), convex_measure_le_lem_392 (p.convex_measure_prop_lem_8 p')]
  linarith [convex_measure_le_lem_1862 ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem convex_measure_eq_of_matrix_lem_50 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsAbsExistsPred10 ((T.IsAbsExistsPred10 S).map g) = T.IsAbsExistsPred10 (S.map g) := by
  obtain ⟨p, le, -⟩ := tendsto_le_lem_8 hS ho
  obtain ⟨q, le', -⟩ := tendsto_le_lem_8 (T.matrix_mem_fld_2 g _ p.1) (core_arithmetic_le_of_matrix_lem_12 g p.2.1)
  have hg := T.matrix_mem_fld_2 g S hS
  refine ((tendsto_le_lem_8 hg (core_arithmetic_le_of_matrix_lem_12 g ho)).1.abs_le_lem_12 q (convex_measure_le_lem_1360 hg q ((CoreArithmeticNs170.Sub.matrix_le_lem_6 g le).trans le')) ?_).symm
  have e := convex_measure_eq_of_matrix_lem_120 g p.1 p.2.1
  rw [← convex_measure_le_lem_392 p, tendsto_le_lem_26 hS ho, convex_measure_eq_of_matrix_lem_120 g hS ho] at e
  rw [tendsto_le_lem_26 hg (core_arithmetic_le_of_matrix_lem_12 g ho), tendsto_le_lem_26 (T.matrix_mem_fld_2 g _ p.1) (core_arithmetic_le_of_matrix_lem_12 g p.2.1)]
  linarith [convex_measure_le_lem_1862 (matrix_le_lem_106 g hS) (matrix_le_lem_106 g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem convex_measure_eq_of_matrix_lem_90 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) = T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S.map g)) + T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 g ⊥)) := by
  rw [tendsto_le_lem_26 hS ho, tendsto_le_lem_26 (T.matrix_mem_fld_2 g S hS) (core_arithmetic_le_of_matrix_lem_12 g ho), tendsto_le_lem_26 (matrix_le_lem_106 g hS) (inf_le_left.trans ho),
    convex_measure_eq_of_matrix_lem_120 g hS ho]
theorem convex_measure_eq_lem_5210 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S ⊔ S')) + T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S ⊓ S')) = T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) + T.artinGaloisDef_56 (T.IsAbsExistsPred10 S') := by
  rw [tendsto_le_lem_26 hS ho, tendsto_le_lem_26 hS' ho', tendsto_le_lem_26 ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    tendsto_le_lem_26 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), convex_measure_eq_lem_4242 hS ho hS' ho']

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
  obtain ⟨N, hN, lub⟩ := core_arithmetic_exists_lem_18 (Set.forall_mem_range.2 fun b => T.submodule_lt_lem_10 (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.prop_fld_1106 ι hN) lub.1).trans (lub.2 hU)⟩
end Closed2

end PlacedTensorLiouville
