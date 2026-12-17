module
public import Proofs.General.AuxModule49
public import Proofs.General.AuxModule21

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2181
open AuxStruct26 AuxStruct26.Sub
variable (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev aux_sym_3054 (φ : ℝ) (ι : Type) [Fintype ι] : T.toAuxStruct26.Sub ι := T.aux_sym_9569 φ (T.o.pow ι)

theorem aux_lem_18303 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem aux_mem_lem_2553 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
theorem aux_sym_3337 (φ : ℝ) : aux_sym_3054 T φ ι = (T.shift (-φ) ι ⟨_, T.aux_sym_2712 ι⟩).1 := T.fld_178 φ ⟨_, T.aux_sym_2712 ι⟩
theorem aux_eq_lem_9530 (ϑ φ : ℝ) : T.aux_sym_9569 ϑ (aux_sym_3054 T φ ι) = aux_sym_3054 T (ϑ + φ) ι := (aux_sym_223.aux_lem_19528 ϑ φ (aux_mem_lem_2553 T)).symm
theorem aux_le_lem_5700 {φ φ' : ℝ} (h : φ ≤ φ') : aux_sym_3054 T φ' ι ≤ aux_sym_3054 T φ ι := aux_sym_223.aux_sym_9837 h (aux_mem_lem_2553 T)
theorem ennreal_card_eq_lem_2 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (aux_sym_3054 T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := aux_mem_lem_2553 T (ι := ι)
  rw [← aux_sym_223.aux_eq_lem_9031 (-φ) ho (T.aux_sym_7336 φ _ ho), ← aux_sym_223.aux_lem_19528 _ _ ho, neg_add_cancel,
    aux_sym_223.aux_eq_lem_845 ho, T.fld_178 (-φ) ⟨_, T.aux_sym_2712 ι⟩, neg_neg]
  exact (T.fld_1308 φ ι h).2

variable {T}
private theorem aux_eq_lem_16049 (X Y W : T.toAuxStruct26.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.aux_eq_lem_15046 (X ⊔ W), ← T.aux_eq_lem_15046 X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem i_sup_eq_lem_47 {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ aux_sym_3054 T φ ι) (Y ⊔ aux_sym_3054 T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ aux_sym_3054 T φ ι) (Y ⊔ aux_sym_3054 T φ ι) := fun a b hab => by
    simp only [aux_eq_lem_16049]
    exact T.aux_le_lem_9646 X (sup_le_sup_left (aux_le_lem_5700 T hab) Y)
  exact tendsto_nhds_unique (aux_sym_223.tendsto_nhds_lem_281 hX hY) (tendsto_atTop_iSup mono)
theorem aux_le_lem_7928 {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ aux_sym_3054 T φ ι) : X ≤ Y :=
  aux_sym_223.aux_le_lem_7928 hX hY fun n => h n n.cast_nonneg
theorem aux_eq_lem_378 {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ aux_sym_3054 T φ ι = Y ⊔ aux_sym_3054 T φ ι) : X = Y :=
  le_antisymm (aux_le_lem_7928 hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (aux_le_lem_7928 hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem aux_eq_lem_1480 (ϑ φ : ℝ) {X : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) :
    T.aux_sym_9569 ϑ X ⊔ aux_sym_3054 T φ ι = (T.shift (-ϑ) ι ⟨_, T.fld_2495 (φ - ϑ) X hX⟩).1 :=
  (T.aux_sym_8679 ϑ φ X hX).trans (T.fld_178 ϑ ⟨_, T.fld_2495 (φ - ϑ) X hX⟩)
theorem aux_eq_lem_9031 (ϑ : ℝ) {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.aux_sym_9569 ϑ X) (T.aux_sym_9569 ϑ Y) = T.rel X Y := aux_sym_223.aux_eq_lem_9031 ϑ hX hY
theorem aux_iff_lem_1139 (ϑ : ℝ) {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.aux_sym_9569 ϑ X ≤ T.aux_sym_9569 ϑ Y ↔ X ≤ Y := aux_sym_223.aux_sym_4375 ϑ hX hY
theorem aux_eq_lem_13946 (ϑ : ℝ) : T.aux_sym_9569 ϑ (⊥ : T.toAuxStruct26.Sub ι) = ⊥ := aux_sym_223.aux_eq_lem_13946 ϑ
theorem aux_eq_lem_2992 (ϑ h_step_43419 : ℝ) {X : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) : T.aux_sym_9569 ϑ (T.aux_sym_9569 h_step_43419 X) = T.aux_sym_9569 (ϑ + h_step_43419) X :=
  (aux_sym_223.aux_lem_19528 ϑ h_step_43419 hX).symm
theorem le_of_matrix_lem_158 (t : Matrix κ ι ℤ) (φ : ℝ) : (aux_sym_3054 T φ ι).map t ≤ aux_sym_3054 T φ κ := by
  rw [← aux_sym_223.aux_sym_10593 φ t (aux_mem_lem_2553 T)]
  exact (aux_sym_223.aux_sym_4375 φ (T.matrix_fld_28 t _ (aux_mem_lem_2553 T)) (aux_mem_lem_2553 T)).2 (le_of_matrix_lem_94 t _)
theorem aux_sym_10593 (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) :
    T.aux_sym_9569 ϑ (X.map t) = (T.aux_sym_9569 ϑ X).map t := aux_sym_223.aux_sym_10593 ϑ t hX

theorem aux_ne_lem_121 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (aux_sym_3054 T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.aux_le_lem_5168 hX.2.1 _).trans_eq (ennreal_card_eq_lem_2 T h))
theorem aux_eq_lem_7288 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.aux_sym_9569 φ X) = T.rel X (aux_sym_3054 T φ ι) := by
  rw [← hX.2.2 φ h, T.fld_2898]
theorem aux_le_lem_3558 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) : T.aux_sym_9569 φ X ≤ X :=
  T.aux_sym_2354 φ h X hX.1
theorem aux_eq_lem_5973 {l : ℝ → ℝ} (aux_sym_1264 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := aux_sym_1264 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := aux_sym_1264 x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, aux_sym_1264 _ _ (by positivity) hx, ih]; ring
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
  by_contra aux_sym_8036
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 aux_sym_8036)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have aux_sym_1930 : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n aux_sym_1930]
theorem ennreal_eq_lem_23 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (aux_sym_3054 T φ ι) = ENNReal.ofReal (φ * T.aux_sym_332 X) :=
  (aux_eq_lem_7288 hX h).symm.trans (hX.aux_eq_lem_9031 h)
theorem ennreal_eq_lem_12 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.aux_sym_9569 φ X) = ENNReal.ofReal (φ * T.aux_sym_332 X) := hX.aux_eq_lem_9031 h
theorem aux_eq_lem_7948 {X Y : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) (hY : T.AuxNs94 Y) (h : X ≤ Y) (hr : T.aux_sym_332 X = T.aux_sym_332 Y) :
    X = Y := hX.aux_eq_lem_154 hY h hr.ge
theorem aux_lem_25738 : T.AuxNs94 (⊥ : T.toAuxStruct26.Sub ι) := aux_sym_223.aux_lem_25738.1
theorem aux_eq_zero_lem_1615 : T.aux_sym_332 (⊥ : T.toAuxStruct26.Sub ι) = 0 := aux_sym_223.aux_lem_25738.2
theorem aux_lem_29874 : T.AuxNs94 (T.o.pow ι) := aux_sym_223.aux_lem_29874.1
theorem card_eq_lem_178 : T.aux_sym_332 (T.o.pow ι) = Fintype.card ι := aux_sym_223.aux_lem_29874.2
theorem ennreal_of_matrix_lem (t : Matrix κ ι ℤ) {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) (hK : T.AuxNs94 (X ⊓ aux_sym_254 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.aux_sym_9569 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.aux_sym_332 (X ⊓ aux_sym_254 t ⊥)) =
      ENNReal.ofReal (ϑ * T.aux_sym_332 X) := by
  have e := T.eq_of_matrix_lem_835 t (T.aux_sym_2354 ϑ h X hX.1)
  have k : T.rel (X ⊓ aux_sym_254 t ⊥) (T.aux_sym_9569 ϑ X) = T.rel (X ⊓ aux_sym_254 t ⊥) (T.aux_sym_9569 ϑ (X ⊓ aux_sym_254 t ⊥)) := by
    refine T.aux_eq_lem_146 ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [aux_sym_223.aux_sym_10593 ϑ t hX.1, ← hX.aux_eq_lem_9031 h, ← hK.aux_eq_lem_9031 h, ← k, e]

end aux_sym_4249.AuxNs2181
