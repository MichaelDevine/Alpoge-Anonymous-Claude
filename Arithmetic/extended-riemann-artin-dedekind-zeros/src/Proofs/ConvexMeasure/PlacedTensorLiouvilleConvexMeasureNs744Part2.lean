module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 FilteredRingGrading
namespace Closed2

structure ConvexMeasureNs744 (T : Closed2) (𝔏 : Type) [CoreArithmeticExtendNs4 𝔏] where
  convex_measure_eq_lem_1214 : mass_2 𝔏 = 1
  IsPolynomialRingsExistsPred102 : 𝔏 →o T.toCoreArithmeticNs170.Sub Unit
  pure : ∀ S, T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S)
  prop_fld_762 : ∀ S, T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = val S

namespace ConvexMeasureNs744
variable {T : Closed2}

theorem convex_measure_mem_lem_450 : T.o ∈ T.L Unit := by simpa only [matrix_mem_lem_262] using T.matrix_mem_lem_52 Unit
theorem convex_measure_le_lem_1412 : T.o ∈ T.C Unit := T.prop_fld_1106 Unit convex_measure_mem_lem_450
theorem convex_measure_eq_lem_6564 : (Chain2.o : T.toConvexMeasureNs1682.X).pt.1 = T.o := matrix_mem_lem_262 T.o
theorem convex_measure_eq_lem_2992 (r : ℝ) (A : T.L Unit) : (ConvexMeasureNs1242.shift r A).1 = T.tensorPower (-r) A.1 := by
  rw [T.prop_fld_156, neg_neg]; rfl
theorem card_eq_lem_390 : ConvexMeasureNs1242.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem convex_measure_le_lem_4356 {F G : T.toConvexMeasureNs1682.X} (h : F.pt.1 = G.pt.1) : F = G := Chain2.ext (Subtype.ext h)
theorem convex_measure_le_lem_2628 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 B := ConvexMeasureNs2062.convex_measure_le_lem_2072 (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem convex_measure_eq_lem_6156 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.tensorPower (-c) (T.tensorPower c A) = A := by
  rw [← core_arithmetic_eq_lem_15122 _ _ hA, neg_add_cancel, convex_measure_mem_lem_46 hA]
theorem convex_measure_eq_lem_1832 (F G : T.toConvexMeasureNs1682.X) (r : ℝ) :
    Chain2.coeffAbsSumDef F G r = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 F.pt.1 - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (F.pt.1 ⊓ T.tensorPower (-r) G.pt.1) := by
  rw [Chain2.coeffAbsSumDef, ConvexMeasureNs2062.rel, ← convex_measure_eq_lem_2992]; rfl
theorem convex_measure_eq_lem_6498 (F G : T.toConvexMeasureNs1682.X) (r : ℝ) :
    Chain2.coeffAbsSumDef F G r = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (F.pt.1 ⊔ T.tensorPower (-r) G.pt.1) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.tensorPower (-r) G.pt.1) := by
  rw [Chain2.coeffAbsSumDef, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ← convex_measure_eq_lem_2992]; rfl

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (P : T.ConvexMeasureNs744 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem convex_measure_le_lem_2116 (S : 𝔏) : P.IsPolynomialRingsExistsPred102 S ∈ T.C Unit := (P.pure S).1
theorem matrix_le_lem_110 (S : 𝔏) : P.IsPolynomialRingsExistsPred102 S ≤ T.o := matrix_mem_lem_262 T.o ▸ (P.pure S).2.1
theorem core_arithmetic_eq_lem_14748 : P.IsPolynomialRingsExistsPred102 ⊤ = T.o := by
  have h := card_eq_zero_lem_52 (T := T) (ι := Unit)
  rw [← matrix_mem_lem_262 T.o]
  refine ConvexMeasureNs26.abs_le_lem_12 (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.prop_fld_762, show val (⊤ : 𝔏) = mass_2 𝔏 from rfl, P.convex_measure_eq_lem_1214]; simp
theorem matrix_eq_lem_1346 : P.IsPolynomialRingsExistsPred102 ⊥ = ⊥ :=
  (ConvexMeasureNs26.abs_le_lem_12 (convex_measure_eq_zero_lem_876 (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.prop_fld_762, CoreArithmeticExtendNs4.val_bot, (convex_measure_eq_zero_lem_876 (T := T) (ι := Unit)).2])).symm

def ConvexMeasureNs2106 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.tensorPower (-β) (P.IsPolynomialRingsExistsPred102 (s β))) n

theorem tendsto_eq_lem_630 (hs : ConvexMeasureNs504 s) : ∃ n ∈ T.L Unit, P.ConvexMeasureNs2106 s n ∧ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = ∫ β, core_arithmetic_eq_of_matrix_lem_476 s β := by
  have e : ∀ b, (T.artinGaloisDef_56 (P.IsPolynomialRingsExistsPred102 (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = core_arithmetic_eq_of_matrix_lem_476 s b := fun b => by
    rw [P.prop_fld_762, core_arithmetic_eq_of_matrix_lem_476, Fintype.card_unit, Nat.cast_one, ← P.convex_measure_eq_lem_1214]
  have anti : Antitone fun b => P.IsPolynomialRingsExistsPred102 (s b) := P.IsPolynomialRingsExistsPred102.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, core_arithmetic_eq_lem_15176⟩ := card_integral_exists_of_integrable_lem (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrable_eq_lem_70)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, convex_measure_eq_lem_7226 (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.IsPolynomialRingsExistsPred102 ha).trans (P.core_arithmetic_eq_lem_14748.trans (matrix_mem_lem_262 T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using core_arithmetic_eq_lem_15176

variable {P}
theorem ConvexMeasureNs2106.le (h : P.ConvexMeasureNs2106 s n) (β : ℝ) : T.tensorPower (-β) (P.IsPolynomialRingsExistsPred102 (s β)) ≤ n := h.1 (mem_range_self β)
theorem ConvexMeasureNs2106.core_arithmetic_le_lem_5160 (h : P.ConvexMeasureNs2106 s n) {U : T.Sub Unit} (hU : ∀ β, T.tensorPower (-β) (P.IsPolynomialRingsExistsPred102 (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem ConvexMeasureNs2106.convex_measure_mem_lem_458 (h : P.ConvexMeasureNs2106 s n) (hs : ConvexMeasureNs504 s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.tendsto_eq_lem_630 hs
  rwa [IsLUB.unique h hj]
theorem ConvexMeasureNs2106.integral_mem_lem_4 (h : P.ConvexMeasureNs2106 s n) (hs : ConvexMeasureNs504 s) : n ∈ T.C Unit := T.prop_fld_1106 _ (h.convex_measure_mem_lem_458 hs)
theorem ConvexMeasureNs2106.convex_measure_eq_lem_7024 (h : P.ConvexMeasureNs2106 s n) (hs : ConvexMeasureNs504 s) : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = ∫ β, core_arithmetic_eq_of_matrix_lem_476 s β := by
  obtain ⟨m, -, hj, core_arithmetic_eq_lem_15176⟩ := P.tendsto_eq_lem_630 hs
  rwa [IsLUB.unique h hj]
theorem ConvexMeasureNs2106.mono (h : P.ConvexMeasureNs2106 s n) (h' : P.ConvexMeasureNs2106 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.core_arithmetic_le_lem_5160 fun β => ((submodule_abs_le_lem_32 _ (P.convex_measure_le_lem_2116 _) (P.convex_measure_le_lem_2116 _)).2 (P.IsPolynomialRingsExistsPred102.monotone (le β))).trans (h'.le β)

theorem ConvexMeasureNs2106.tensorPower (h : P.ConvexMeasureNs2106 s n) (hs : ConvexMeasureNs504 s) (c : ℝ) : P.ConvexMeasureNs2106 (fun β => s (β - c)) (T.tensorPower (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.tendsto_eq_lem_630 (hs.core_arithmetic_prop_lem_12 c)
  have hn := h.integral_mem_lem_4 hs
  have h_lt_hyp_1426 := hm.integral_mem_lem_4 (hs.core_arithmetic_prop_lem_12 c)
  suffices e : m = T.tensorPower (-c) n by rwa [← e]
  refine le_antisymm (hm.core_arithmetic_le_lem_5160 fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, core_arithmetic_eq_lem_15122 _ _ (P.convex_measure_le_lem_2116 _)]
    exact (submodule_abs_le_lem_32 _ (T.submodule_lt_lem_10 _ _ (P.convex_measure_le_lem_2116 _)) hn).2 (h.le _)
  · have : n ≤ T.tensorPower c m := h.core_arithmetic_le_lem_5160 fun β => by
      have := (submodule_abs_le_lem_32 c (T.submodule_lt_lem_10 _ _ (P.convex_measure_le_lem_2116 _)) h_lt_hyp_1426).2 (hm.le (β + c))
      rwa [← core_arithmetic_eq_lem_15122 _ _ (P.convex_measure_le_lem_2116 _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((submodule_abs_le_lem_32 _ hn (T.submodule_lt_lem_10 _ _ h_lt_hyp_1426)).2 this).trans_eq (convex_measure_eq_lem_6156 h_lt_hyp_1426 c)

theorem ConvexMeasureNs2106.abs_eq_lem_14 (h : P.ConvexMeasureNs2106 s n) (h' : P.ConvexMeasureNs2106 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.ConvexMeasureNs2106 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (submodule_abs_le_lem_32 (-β) (P.convex_measure_le_lem_2116 a) (P.convex_measure_le_lem_2116 b)).2 (P.IsPolynomialRingsExistsPred102.monotone e)
    exact sup_le (h.core_arithmetic_le_lem_5160 fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.core_arithmetic_le_lem_5160 fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem ConvexMeasureNs2106.mvpoly_poly_ne_zero_lem_8 (h : P.ConvexMeasureNs2106 s n) (hs : ConvexMeasureNs504 s) : ∃ F : T.toConvexMeasureNs1682.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.convex_measure_exists_lem_244
  refine Closed2.mvpoly_poly_ne_zero_lem_8 (h.convex_measure_mem_lem_458 hs) (φ := R) ⟨?_, h.core_arithmetic_le_lem_5160 fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.core_arithmetic_eq_lem_14748] at this
  · rcases le_total β R with hβ | hβ
    · exact ((submodule_abs_le_lem_32 _ (P.convex_measure_le_lem_2116 _) convex_measure_le_lem_1412).2 (P.matrix_le_lem_110 _)).trans
        (convex_measure_le_lem_3892 (neg_le_neg hβ) convex_measure_le_lem_1412)
    · rw [high _ hβ, P.matrix_eq_lem_1346, convex_measure_mem_lem_446]; exact bot_le

theorem convex_measure_mem_lem_194 : P.ConvexMeasureNs2106 (0 : FilteredRingGrading 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [convex_measure_ne_zero_lem_168]
    split_ifs with hβ
    · rw [P.core_arithmetic_eq_lem_14748]; exact T.polynomial_rings_le_lem_388 _ (neg_nonneg.2 hβ) _ convex_measure_le_lem_1412
    · rw [P.matrix_eq_lem_1346, convex_measure_mem_lem_446]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [convex_measure_ne_zero_lem_168, le_refl, ↓reduceIte, P.core_arithmetic_eq_lem_14748, neg_zero, convex_measure_mem_lem_46 convex_measure_le_lem_1412] using this

variable {y y' : FilteredRingGrading 𝔏} {F G : T.toConvexMeasureNs1682.X}

theorem ConvexMeasureNs2106.convex_measure_le_lem_3210 (h : P.ConvexMeasureNs2106 y.step F.pt.1) (h' : P.ConvexMeasureNs2106 y'.step G.pt.1) (hy : ConvexMeasureNs504 y.step)
    (hy' : ConvexMeasureNs504 y'.step) (r : ℝ) : Chain2.coeffAbsSumDef F G r ≤ FilteredRingGrading.coeffAbsSumDef y y' r := by
  have hm := h'.tensorPower hy' r
  obtain ⟨k, hk, hj, core_arithmetic_eq_lem_15176⟩ := P.tendsto_eq_lem_630 (hy.convex_measure_prop_lem_8 (hy'.core_arithmetic_prop_lem_12 r))
  have le : k ≤ F.pt.1 ⊓ T.tensorPower (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := convex_measure_le_lem_2628 hk ((T.L Unit).inf_mem F.pt.2 (tendsto_mem_lem_8 _ G.pt.2)) le
  rw [convex_measure_eq_lem_1832, h.convex_measure_eq_lem_7024 hy, FilteredRingGrading.coeffAbsSumDef, hy.integral_eq_lem_68 (hy'.core_arithmetic_prop_lem_12 r)]
  linarith

theorem ConvexMeasureNs2106.convex_measure_eq_lem_6880 (h : P.ConvexMeasureNs2106 y.step F.pt.1) (h' : P.ConvexMeasureNs2106 y'.step G.pt.1) (hy : ConvexMeasureNs504 y.step)
    (hy' : ConvexMeasureNs504 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    Chain2.coeffAbsSumDef F G r = FilteredRingGrading.coeffAbsSumDef y y' r := by
  have hm := h'.tensorPower hy' r
  have hsup := h.abs_eq_lem_14 hm fun β => cmp β (β - r)
  rw [convex_measure_eq_lem_6498, hsup.convex_measure_eq_lem_7024 (hy.abs_eq_lem_14 (hy'.core_arithmetic_prop_lem_12 r)), hm.convex_measure_eq_lem_7024 (hy'.core_arithmetic_prop_lem_12 r), FilteredRingGrading.coeffAbsSumDef,
    hy.integral_eq_lem_126 (hy'.core_arithmetic_prop_lem_12 r)]

theorem ConvexMeasureNs2106.integral_le_lem (h : P.ConvexMeasureNs2106 y.step F.pt.1) (h' : P.ConvexMeasureNs2106 y'.step G.pt.1) (hy : ConvexMeasureNs504 y.step)
    (hy' : ConvexMeasureNs504 y'.step) : dist F G ≤ dist y y' := by
  rw [Chain2.integral_eq_lem_128, FilteredRingGrading.integral_eq_lem_128]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((Chain2.integrable_eq_lem_38 F G).add (Chain2.integrable_eq_lem_38 G F)) ((hy.integrable_eq_lem_38 hy').add
    (hy'.integrable_eq_lem_38 hy)) fun r => add_le_add (h.convex_measure_le_lem_3210 h' hy hy' r) (h'.convex_measure_le_lem_3210 h hy' hy r)) zero_le_two)

theorem ConvexMeasureNs2106.convex_measure_eq_lem_124 (h : P.ConvexMeasureNs2106 y.step F.pt.1) (h' : P.ConvexMeasureNs2106 y'.step G.pt.1) (hy : ConvexMeasureNs504 y.step)
    (hy' : ConvexMeasureNs504 y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [Chain2.integral_eq_lem_128, FilteredRingGrading.integral_eq_lem_128]
  simp only [h.convex_measure_eq_lem_6880 h' hy hy' cmp, h'.convex_measure_eq_lem_6880 h hy' hy fun a b => (cmp b a).symm]

theorem ConvexMeasureNs2106.convex_measure_eq_lem_6998 (h : P.ConvexMeasureNs2106 y.step F.pt.1) (hy : ConvexMeasureNs504 y.step) : dist F Chain2.o = norm_integral_eq_of_measurable_lem y := by
  have h0 : P.ConvexMeasureNs2106 (0 : FilteredRingGrading 𝔏).step (Chain2.o : T.toConvexMeasureNs1682.X).pt.1 := by rw [convex_measure_eq_lem_6564]; exact convex_measure_mem_lem_194
  exact h.convex_measure_eq_lem_124 h0 hy integral_eq_zero_lem_2.convex_measure_eq_lem_2594 fun a b => by rw [convex_measure_ne_zero_lem_168]; split_ifs <;> simp

variable (P) in
theorem convex_measure_eq_of_cont_lem_38 : ∃ val_fld_6074 : FilteredRingGrading 𝔏 → T.toConvexMeasureNs1682.X, Continuous val_fld_6074 ∧
    ∀ y : FilteredRingGrading 𝔏, (range y.step).Finite → P.ConvexMeasureNs2106 y.step (val_fld_6074 y).pt.1 := by
  let S := {y : FilteredRingGrading 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.toConvexMeasureNs1682.X, P.ConvexMeasureNs2106 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.tendsto_eq_lem_630 (convex_measure_eq_lem_3180 y.2)
    obtain ⟨F, hF⟩ := hn.mvpoly_poly_ne_zero_lem_8 (convex_measure_eq_lem_3180 y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have IsSumZmodLePred8 : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).integral_le_lem (hf y') (convex_measure_eq_lem_3180 y.2) (convex_measure_eq_lem_3180 y'.2)
  have tensor_liouville_eq_lem_620 := isUniformInducing_val S
  have IsConvexMeasureLePred102 : DenseRange ((↑) : S → FilteredRingGrading 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact abs_eq_lem_816
  refine ⟨(tensor_liouville_eq_lem_620.isDenseInducing IsConvexMeasureLePred102).extend f,
    (uniformContinuous_uniformly_extend tensor_liouville_eq_lem_620 IsConvexMeasureLePred102 IsSumZmodLePred8.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind tensor_liouville_eq_lem_620 IsConvexMeasureLePred102 IsSumZmodLePred8.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.toConvexMeasureNs1682.X => P.ConvexMeasureNs2106 y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end ConvexMeasureNs744
end Closed2
end PlacedTensorLiouville
