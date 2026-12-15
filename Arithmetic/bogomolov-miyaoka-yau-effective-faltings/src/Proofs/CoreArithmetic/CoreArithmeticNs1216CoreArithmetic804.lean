module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs1216
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev coreArithmeticDef_804 (φ : ℝ) (ι : Type) [Fintype ι] : T.toCoreArithmeticNs170.Sub ι := T.tensorPower φ (T.o.pow ι)

theorem convex_measure_eq_lem_4136 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem convex_measure_le_lem_3976 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
theorem core_arithmetic_eq_lem_7422 (φ : ℝ) : coreArithmeticDef_804 T φ ι = (T.shift (-φ) ι ⟨_, T.matrix_mem_lem_52 ι⟩).1 := T.prop_fld_156 φ ⟨_, T.matrix_mem_lem_52 ι⟩
theorem core_arithmetic_le_lem_3972 (ϑ φ : ℝ) : T.tensorPower ϑ (coreArithmeticDef_804 T φ ι) = coreArithmeticDef_804 T (ϑ + φ) ι := by
  rw [core_arithmetic_eq_lem_7422, core_arithmetic_eq_lem_7422, T.prop_fld_156, ← T.shift_add, neg_add]
theorem core_arithmetic_le_lem_3730 {φ φ' : ℝ} (h : φ ≤ φ') : coreArithmeticDef_804 T φ' ι ≤ coreArithmeticDef_804 T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.matrix_mem_lem_52 ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.matrix_mem_lem_52 ι⟩ from
    (T.prop_fld_1018 (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [core_arithmetic_eq_lem_7422, core_arithmetic_eq_lem_7422]
  exact this
theorem card_eq_lem_430 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (coreArithmeticDef_804 T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.prop_fld_192 φ ι ⟨_, T.matrix_mem_lem_52 ι⟩ (T.shift (-φ) ι ⟨_, T.matrix_mem_lem_52 ι⟩)
  rw [← T.shift_add, add_neg_cancel, convex_measure_eq_lem_4136, (T.prop_fld_1018 φ ι h).2] at this
  rw [core_arithmetic_eq_lem_7422, this]

variable {T}
theorem core_arithmetic_prop_lem_2314 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ coreArithmeticDef_804 T φ ι) (Y ⊔ coreArithmeticDef_804 T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.convex_measure_le_lem_2880 _ _ _)
  rw [T.card_eq_of_matrix_lem_10 X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.matrix_linear_eq_lem_12718 (X ⊔ _), sup_sup_distrib_right X Y]
theorem convex_measure_le_lem_3230 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ coreArithmeticDef_804 T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.card_eq_of_matrix_lem_10 X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.convex_measure_eq_zero_lem_766 (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem convex_measure_mem_lem_22 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ coreArithmeticDef_804 T φ ι = Y ⊔ coreArithmeticDef_804 T φ ι) : X = Y :=
  le_antisymm (convex_measure_le_lem_3230 hX hY fun φ _ => h φ ▸ le_sup_left) (convex_measure_le_lem_3230 hY hX fun φ _ => h φ ▸ le_sup_left)
theorem core_arithmetic_eq_lem_2108 (ϑ φ : ℝ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) :
    T.tensorPower ϑ X ⊔ coreArithmeticDef_804 T φ ι = (T.shift (-ϑ) ι ⟨_, T.prop_fld_1992 (φ - ϑ) X hX⟩).1 :=
  (T.core_arithmetic_eq_lem_20178 ϑ φ X hX).trans (T.prop_fld_156 ϑ ⟨_, T.prop_fld_1992 (φ - ϑ) X hX⟩)
theorem convex_measure_eq_lem_4098 (ϑ : ℝ) {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.tensorPower ϑ X) (T.tensorPower ϑ Y) = T.rel X Y := by
  rw [core_arithmetic_prop_lem_2314 (T.submodule_lt_lem_10 ϑ X hX) (T.submodule_lt_lem_10 ϑ Y hY), core_arithmetic_prop_lem_2314 hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ coreArithmeticDef_804 T φ ι) (Y ⊔ coreArithmeticDef_804 T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [core_arithmetic_eq_lem_2108 ϑ φ hX, core_arithmetic_eq_lem_2108 ϑ φ hY, T.prop_fld_192]
  rfl
theorem core_arithmetic_iff_lem_578 (ϑ : ℝ) {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.tensorPower ϑ X ≤ T.tensorPower ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← convex_measure_eq_lem_4098 ϑ hX hY, T.convex_measure_eq_zero_lem_766 h]),
    fun h => T.strict (by rw [convex_measure_eq_lem_4098 ϑ hX hY, T.convex_measure_eq_zero_lem_766 h])⟩
theorem convex_measure_mem_lem_446 (ϑ : ℝ) : T.tensorPower ϑ (⊥ : T.toCoreArithmeticNs170.Sub ι) = ⊥ :=
  convex_measure_mem_lem_22 (T.submodule_lt_lem_10 ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.core_arithmetic_eq_lem_20178 ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, core_arithmetic_le_lem_3972, add_sub_cancel]
theorem matrix_le_lem_48 (ϑ h_step_hyp_49074 : ℝ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) : T.tensorPower ϑ (T.tensorPower h_step_hyp_49074 X) = T.tensorPower (ϑ + h_step_hyp_49074) X :=
  convex_measure_mem_lem_22 (T.submodule_lt_lem_10 _ _ (T.submodule_lt_lem_10 _ _ hX)) (T.submodule_lt_lem_10 _ _ hX) fun φ => by
    rw [T.core_arithmetic_eq_lem_20178 ϑ φ _ (T.submodule_lt_lem_10 _ _ hX), core_arithmetic_eq_lem_2108 h_step_hyp_49074 _ hX, T.prop_fld_156, ← T.shift_add, core_arithmetic_eq_lem_2108 _ _ hX]
    simp only [neg_add, sub_sub]
theorem core_arithmetic_le_of_matrix_lem_82 (t : Matrix κ ι ℤ) (φ : ℝ) : (coreArithmeticDef_804 T φ ι).map t ≤ coreArithmeticDef_804 T φ κ := by
  have := T.linear_recurrence_eq_lem_956 (-φ) t ⟨_, T.matrix_mem_lem_52 ι⟩ ⟨_, T.matrix_mem_lem_52 κ⟩
  simp only [sup_eq_right.2 (sum_le_of_matrix_lem_28 t T.o)] at this
  rw [core_arithmetic_eq_lem_7422, core_arithmetic_eq_lem_7422]
  exact le_sup_left.trans this.ge
theorem convex_measure_eq_of_matrix_lem_154 (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) :
    T.tensorPower ϑ (X.map t) = (T.tensorPower ϑ X).map t :=
  convex_measure_mem_lem_22 (T.submodule_lt_lem_10 _ _ (T.matrix_mem_fld_2 t X hX)) (T.matrix_mem_fld_2 t _ (T.submodule_lt_lem_10 _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toCoreArithmeticNs170.Sub ι), (Z ⊔ coreArithmeticDef_804 T ψ ι).map t ⊔ coreArithmeticDef_804 T ψ κ = Z.map t ⊔ coreArithmeticDef_804 T ψ κ := fun ψ Z => by
      rw [Sub.core_arithmetic_prop_of_matrix_lem_2, sup_assoc, sup_eq_right.2 (core_arithmetic_le_of_matrix_lem_82 t ψ)]
    have := T.linear_recurrence_eq_lem_956 (-ϑ) t ⟨_, T.prop_fld_1992 (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.matrix_mem_lem_52 κ⟩)
    rw [← core_arithmetic_eq_lem_2108 ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← core_arithmetic_eq_lem_7422 T φ, e] at this
    rw [core_arithmetic_eq_lem_2108 ϑ φ (T.matrix_mem_fld_2 t X hX), ← this]
    simp only [← core_arithmetic_eq_lem_7422, e]

theorem core_arithmetic_ne_lem_128 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (coreArithmeticDef_804 T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.convex_measure_le_lem_2076 hX.2.1 _).trans (card_eq_lem_430 T h).le)
theorem core_arithmetic_eq_lem_11364 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.tensorPower φ X) = T.rel X (coreArithmeticDef_804 T φ ι) := by rw [← hX.2.2 φ h, T.prop_fld_2318]
theorem core_arithmetic_le_lem_2362 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) : T.tensorPower φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem core_arithmetic_eq_lem_9284 {l : ℝ → ℝ} (matrix_linear_le_lem_250 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using matrix_linear_le_lem_250 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, matrix_linear_le_lem_250 _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := matrix_linear_le_lem_250 b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := matrix_linear_le_lem_250 (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem))).1 hlt)
theorem core_arithmetic_eq_lem_17154 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (coreArithmeticDef_804 T φ ι) = ENNReal.ofReal (φ * T.artinGaloisDef_56 X) := by
  have := core_arithmetic_eq_lem_9284 (l := fun a => (T.rel X (coreArithmeticDef_804 T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [Closed2.artinGaloisDef_56, ← this, ENNReal.ofReal_toReal (core_arithmetic_ne_lem_128 hX h)]
  · have hle : T.tensorPower (a + b) X ≤ T.tensorPower a X := by
      rw [← matrix_le_lem_48 a b hX.1]
      exact (core_arithmetic_iff_lem_578 a (T.submodule_lt_lem_10 _ _ hX.1) hX.1).2 (core_arithmetic_le_lem_2362 hX hb)
    rw [← ENNReal.toReal_add (core_arithmetic_ne_lem_128 hX ha) (core_arithmetic_ne_lem_128 hX hb), ← core_arithmetic_eq_lem_11364 hX ha,
      ← core_arithmetic_eq_lem_11364 hX hb, ← core_arithmetic_eq_lem_11364 hX (add_nonneg ha hb), T.rel_add hle (core_arithmetic_le_lem_2362 hX ha),
      ← matrix_le_lem_48 a b hX.1, convex_measure_eq_lem_4098 a hX.1 (T.submodule_lt_lem_10 _ _ hX.1)]
theorem convex_measure_eq_lem_3168 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.tensorPower φ X) = ENNReal.ofReal (φ * T.artinGaloisDef_56 X) := by rw [core_arithmetic_eq_lem_11364 hX h, core_arithmetic_eq_lem_17154 hX h]
theorem core_arithmetic_eq_lem_12322 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) (hY : T.ConvexMeasureNs26 Y) (h : X ≤ Y) (hr : T.artinGaloisDef_56 X = T.artinGaloisDef_56 Y) :
    X = Y := by
  refine le_antisymm h (convex_measure_le_lem_3230 hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : coreArithmeticDef_804 T φ ι ≤ X ⊔ coreArithmeticDef_804 T φ ι) (sup_le_sup_right h (coreArithmeticDef_804 T φ ι))
  rw [T.matrix_linear_eq_lem_12718, T.matrix_linear_eq_lem_12718, core_arithmetic_eq_lem_17154 hX hφ, core_arithmetic_eq_lem_17154 hY hφ, hr] at e
  have e' : T.rel (Y ⊔ coreArithmeticDef_804 T φ ι) (X ⊔ coreArithmeticDef_804 T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.convex_measure_le_lem_2076 le_sup_left _).trans e'.le)
theorem convex_measure_eq_zero_lem_876 : T.ConvexMeasureNs26 (⊥ : T.toCoreArithmeticNs170.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, convex_measure_mem_lem_446]⟩
theorem core_arithmetic_eq_zero_lem_786 : T.artinGaloisDef_56 (⊥ : T.toCoreArithmeticNs170.Sub ι) = 0 := by rw [Closed2.artinGaloisDef_56, T.convex_measure_eq_zero_lem_766 bot_le, ENNReal.toReal_zero]
theorem card_eq_zero_lem_52 : T.ConvexMeasureNs26 (T.o.pow ι) :=
  ⟨convex_measure_le_lem_3976 T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := core_arithmetic_le_lem_3730 T (ι := ι) h
    rwa [core_arithmetic_eq_lem_7422 T 0, neg_zero, convex_measure_eq_lem_4136] at this⟩
theorem matrix_card_le_lem_34 : T.artinGaloisDef_56 (T.o.pow ι) = Fintype.card ι := by
  rw [Closed2.artinGaloisDef_56, card_eq_lem_430 T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem core_arithmetic_eq_of_matrix_lem_202 (t : Matrix κ ι ℤ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) (hK : T.ConvexMeasureNs26 (X ⊓ tensorLiouvilleDef_10 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.tensorPower ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.artinGaloisDef_56 (X ⊓ tensorLiouvilleDef_10 t ⊥)) =
      ENNReal.ofReal (ϑ * T.artinGaloisDef_56 X) := by
  rw [convex_measure_eq_of_matrix_lem_154 ϑ t hX.1, ← convex_measure_eq_lem_3168 hX h, T.core_arithmetic_eq_of_matrix_lem_782 t (core_arithmetic_le_lem_2362 hX h),
    ← core_arithmetic_eq_lem_17154 hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.matrix_linear_le_lem_34 (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end PlacedTensorLiouville.CoreArithmeticNs1216
