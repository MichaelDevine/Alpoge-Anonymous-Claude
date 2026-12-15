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
theorem core_arithmetic_le_lem_3972 (ϑ φ : ℝ) : T.tensorPower ϑ (coreArithmeticDef_804 T φ ι) = coreArithmeticDef_804 T (ϑ + φ) ι := (Closed2.core_arithmetic_eq_lem_15122 ϑ φ (convex_measure_le_lem_3976 T)).symm
theorem core_arithmetic_le_lem_3730 {φ φ' : ℝ} (h : φ ≤ φ') : coreArithmeticDef_804 T φ' ι ≤ coreArithmeticDef_804 T φ ι := Closed2.convex_measure_le_lem_3892 h (convex_measure_le_lem_3976 T)
theorem card_eq_lem_430 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (coreArithmeticDef_804 T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := convex_measure_le_lem_3976 T (ι := ι)
  rw [← Closed2.convex_measure_eq_lem_4098 (-φ) ho (T.submodule_lt_lem_10 φ _ ho), ← Closed2.core_arithmetic_eq_lem_15122 _ _ ho, neg_add_cancel,
    Closed2.convex_measure_mem_lem_46 ho, T.prop_fld_156 (-φ) ⟨_, T.matrix_mem_lem_52 ι⟩, neg_neg]
  exact (T.prop_fld_1018 φ ι h).2

variable {T}
private theorem core_arithmetic_le_lem_6592 (X Y W : T.toCoreArithmeticNs170.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.matrix_linear_eq_lem_12718 (X ⊔ W), ← T.matrix_linear_eq_lem_12718 X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem core_arithmetic_prop_lem_2314 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ coreArithmeticDef_804 T φ ι) (Y ⊔ coreArithmeticDef_804 T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ coreArithmeticDef_804 T φ ι) (Y ⊔ coreArithmeticDef_804 T φ ι) := fun a b hab => by
    simp only [core_arithmetic_le_lem_6592]
    exact T.convex_measure_le_lem_3936 X (sup_le_sup_left (core_arithmetic_le_lem_3730 T hab) Y)
  exact tendsto_nhds_unique (Closed2.tendsto_eq_lem_586 hX hY) (tendsto_atTop_iSup mono)
theorem convex_measure_le_lem_3230 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ coreArithmeticDef_804 T φ ι) : X ≤ Y :=
  Closed2.convex_measure_le_lem_3230 hX hY fun n => h n n.cast_nonneg
theorem convex_measure_mem_lem_22 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ coreArithmeticDef_804 T φ ι = Y ⊔ coreArithmeticDef_804 T φ ι) : X = Y :=
  le_antisymm (convex_measure_le_lem_3230 hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (convex_measure_le_lem_3230 hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem core_arithmetic_eq_lem_2108 (ϑ φ : ℝ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) :
    T.tensorPower ϑ X ⊔ coreArithmeticDef_804 T φ ι = (T.shift (-ϑ) ι ⟨_, T.prop_fld_1992 (φ - ϑ) X hX⟩).1 :=
  (T.core_arithmetic_eq_lem_20178 ϑ φ X hX).trans (T.prop_fld_156 ϑ ⟨_, T.prop_fld_1992 (φ - ϑ) X hX⟩)
theorem convex_measure_eq_lem_4098 (ϑ : ℝ) {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.tensorPower ϑ X) (T.tensorPower ϑ Y) = T.rel X Y := Closed2.convex_measure_eq_lem_4098 ϑ hX hY
theorem core_arithmetic_iff_lem_578 (ϑ : ℝ) {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.tensorPower ϑ X ≤ T.tensorPower ϑ Y ↔ X ≤ Y := Closed2.submodule_abs_le_lem_32 ϑ hX hY
theorem convex_measure_mem_lem_446 (ϑ : ℝ) : T.tensorPower ϑ (⊥ : T.toCoreArithmeticNs170.Sub ι) = ⊥ := Closed2.convex_measure_mem_lem_446 ϑ
theorem matrix_le_lem_48 (ϑ h_step_hyp_49074 : ℝ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) : T.tensorPower ϑ (T.tensorPower h_step_hyp_49074 X) = T.tensorPower (ϑ + h_step_hyp_49074) X :=
  (Closed2.core_arithmetic_eq_lem_15122 ϑ h_step_hyp_49074 hX).symm
theorem core_arithmetic_le_of_matrix_lem_82 (t : Matrix κ ι ℤ) (φ : ℝ) : (coreArithmeticDef_804 T φ ι).map t ≤ coreArithmeticDef_804 T φ κ := by
  rw [← Closed2.convex_measure_eq_of_matrix_lem_154 φ t (convex_measure_le_lem_3976 T)]
  exact (Closed2.submodule_abs_le_lem_32 φ (T.matrix_mem_fld_2 t _ (convex_measure_le_lem_3976 T)) (convex_measure_le_lem_3976 T)).2 (sum_le_of_matrix_lem_28 t _)
theorem convex_measure_eq_of_matrix_lem_154 (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ T.C ι) :
    T.tensorPower ϑ (X.map t) = (T.tensorPower ϑ X).map t := Closed2.convex_measure_eq_of_matrix_lem_154 ϑ t hX

theorem core_arithmetic_ne_lem_128 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (coreArithmeticDef_804 T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.convex_measure_le_lem_2076 hX.2.1 _).trans_eq (card_eq_lem_430 T h))
theorem core_arithmetic_eq_lem_11364 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.tensorPower φ X) = T.rel X (coreArithmeticDef_804 T φ ι) := by
  rw [← hX.2.2 φ h, T.prop_fld_2318]
theorem core_arithmetic_le_lem_2362 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) : T.tensorPower φ X ≤ X :=
  T.polynomial_rings_le_lem_388 φ h X hX.1
theorem core_arithmetic_eq_lem_9284 {l : ℝ → ℝ} (matrix_linear_le_lem_250 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := matrix_linear_le_lem_250 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := matrix_linear_le_lem_250 x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, matrix_linear_le_lem_250 _ _ (by positivity) hx, ih]; ring
  have c0 := hpos 1 zero_le_one
  have err : ∀ n : ℕ, 0 < n → |l a - a * l 1| * n ≤ l 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := mono _ _ (Nat.cast_nonneg _) h1
    have e2 := mono _ _ (by positivity) h2.le
    have f1 := nsmul ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have f2 := nsmul (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    push_cast at f2
    rw [mul_one] at f1 f2
    rw [nsmul n a ha, f1] at e1
    rw [nsmul n a ha, f2] at e2
    rw [← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 c0, mul_le_mul_of_nonneg_right h2.le c0]
  by_contra coeff_ne_zero_of_val_lem
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have core_arithmetic_le_lem_1142 : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n core_arithmetic_le_lem_1142]
theorem core_arithmetic_eq_lem_17154 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (coreArithmeticDef_804 T φ ι) = ENNReal.ofReal (φ * T.artinGaloisDef_56 X) :=
  (core_arithmetic_eq_lem_11364 hX h).symm.trans (hX.convex_measure_eq_lem_4098 h)
theorem convex_measure_eq_lem_3168 {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.tensorPower φ X) = ENNReal.ofReal (φ * T.artinGaloisDef_56 X) := hX.convex_measure_eq_lem_4098 h
theorem core_arithmetic_eq_lem_12322 {X Y : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) (hY : T.ConvexMeasureNs26 Y) (h : X ≤ Y) (hr : T.artinGaloisDef_56 X = T.artinGaloisDef_56 Y) :
    X = Y := hX.abs_le_lem_12 hY h hr.ge
theorem convex_measure_eq_zero_lem_876 : T.ConvexMeasureNs26 (⊥ : T.toCoreArithmeticNs170.Sub ι) := Closed2.convex_measure_eq_zero_lem_876.1
theorem core_arithmetic_eq_zero_lem_786 : T.artinGaloisDef_56 (⊥ : T.toCoreArithmeticNs170.Sub ι) = 0 := Closed2.convex_measure_eq_zero_lem_876.2
theorem card_eq_zero_lem_52 : T.ConvexMeasureNs26 (T.o.pow ι) := Closed2.card_eq_zero_lem_52.1
theorem matrix_card_le_lem_34 : T.artinGaloisDef_56 (T.o.pow ι) = Fintype.card ι := Closed2.card_eq_zero_lem_52.2
theorem core_arithmetic_eq_of_matrix_lem_202 (t : Matrix κ ι ℤ) {X : T.toCoreArithmeticNs170.Sub ι} (hX : T.ConvexMeasureNs26 X) (hK : T.ConvexMeasureNs26 (X ⊓ tensorLiouvilleDef_10 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.tensorPower ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.artinGaloisDef_56 (X ⊓ tensorLiouvilleDef_10 t ⊥)) =
      ENNReal.ofReal (ϑ * T.artinGaloisDef_56 X) := by
  have e := T.core_arithmetic_eq_of_matrix_lem_782 t (T.polynomial_rings_le_lem_388 ϑ h X hX.1)
  have k : T.rel (X ⊓ tensorLiouvilleDef_10 t ⊥) (T.tensorPower ϑ X) = T.rel (X ⊓ tensorLiouvilleDef_10 t ⊥) (T.tensorPower ϑ (X ⊓ tensorLiouvilleDef_10 t ⊥)) := by
    refine T.matrix_linear_le_lem_34 ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [Closed2.convex_measure_eq_of_matrix_lem_154 ϑ t hX.1, ← hX.convex_measure_eq_lem_4098 h, ← hK.convex_measure_eq_lem_4098 h, ← k, e]

end PlacedTensorLiouville.CoreArithmeticNs1216
