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
theorem aux_eq_lem_9530 (ϑ φ : ℝ) : T.aux_sym_9569 ϑ (aux_sym_3054 T φ ι) = aux_sym_3054 T (ϑ + φ) ι := by
  rw [aux_sym_3337, aux_sym_3337, T.fld_178, ← T.shift_add, neg_add]
theorem aux_le_lem_5700 {φ φ' : ℝ} (h : φ ≤ φ') : aux_sym_3054 T φ' ι ≤ aux_sym_3054 T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.aux_sym_2712 ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.aux_sym_2712 ι⟩ from
    (T.fld_1308 (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [aux_sym_3337, aux_sym_3337]
  exact this
theorem ennreal_card_eq_lem_2 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (aux_sym_3054 T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.fld_217 φ ι ⟨_, T.aux_sym_2712 ι⟩ (T.shift (-φ) ι ⟨_, T.aux_sym_2712 ι⟩)
  rw [← T.shift_add, add_neg_cancel, aux_lem_18303, (T.fld_1308 φ ι h).2] at this
  rw [aux_sym_3337, this]

variable {T}
theorem i_sup_eq_lem_47 {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ aux_sym_3054 T φ ι) (Y ⊔ aux_sym_3054 T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.aux_le_lem_7067 _ _ _)
  rw [T.aux_sym_3789 X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.aux_eq_lem_15046 (X ⊔ _), sup_sup_distrib_right X Y]
theorem aux_le_lem_7928 {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ aux_sym_3054 T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.aux_sym_3789 X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.aux_sym_7315 (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem aux_eq_lem_378 {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ aux_sym_3054 T φ ι = Y ⊔ aux_sym_3054 T φ ι) : X = Y :=
  le_antisymm (aux_le_lem_7928 hX hY fun φ _ => h φ ▸ le_sup_left) (aux_le_lem_7928 hY hX fun φ _ => h φ ▸ le_sup_left)
theorem aux_eq_lem_1480 (ϑ φ : ℝ) {X : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) :
    T.aux_sym_9569 ϑ X ⊔ aux_sym_3054 T φ ι = (T.shift (-ϑ) ι ⟨_, T.fld_2495 (φ - ϑ) X hX⟩).1 :=
  (T.aux_sym_8679 ϑ φ X hX).trans (T.fld_178 ϑ ⟨_, T.fld_2495 (φ - ϑ) X hX⟩)
theorem aux_eq_lem_9031 (ϑ : ℝ) {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.aux_sym_9569 ϑ X) (T.aux_sym_9569 ϑ Y) = T.rel X Y := by
  rw [i_sup_eq_lem_47 (T.aux_sym_7336 ϑ X hX) (T.aux_sym_7336 ϑ Y hY), i_sup_eq_lem_47 hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ aux_sym_3054 T φ ι) (Y ⊔ aux_sym_3054 T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [aux_eq_lem_1480 ϑ φ hX, aux_eq_lem_1480 ϑ φ hY, T.fld_217]
  rfl
theorem aux_iff_lem_1139 (ϑ : ℝ) {X Y : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.aux_sym_9569 ϑ X ≤ T.aux_sym_9569 ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← aux_eq_lem_9031 ϑ hX hY, T.aux_sym_7315 h]),
    fun h => T.strict (by rw [aux_eq_lem_9031 ϑ hX hY, T.aux_sym_7315 h])⟩
theorem aux_eq_lem_13946 (ϑ : ℝ) : T.aux_sym_9569 ϑ (⊥ : T.toAuxStruct26.Sub ι) = ⊥ :=
  aux_eq_lem_378 (T.aux_sym_7336 ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.aux_sym_8679 ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, aux_eq_lem_9530, add_sub_cancel]
theorem aux_eq_lem_2992 (ϑ h_step_43419 : ℝ) {X : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) : T.aux_sym_9569 ϑ (T.aux_sym_9569 h_step_43419 X) = T.aux_sym_9569 (ϑ + h_step_43419) X :=
  aux_eq_lem_378 (T.aux_sym_7336 _ _ (T.aux_sym_7336 _ _ hX)) (T.aux_sym_7336 _ _ hX) fun φ => by
    rw [T.aux_sym_8679 ϑ φ _ (T.aux_sym_7336 _ _ hX), aux_eq_lem_1480 h_step_43419 _ hX, T.fld_178, ← T.shift_add, aux_eq_lem_1480 _ _ hX]
    simp only [neg_add, sub_sub]
theorem le_of_matrix_lem_158 (t : Matrix κ ι ℤ) (φ : ℝ) : (aux_sym_3054 T φ ι).map t ≤ aux_sym_3054 T φ κ := by
  have := T.aux_sym_10422 (-φ) t ⟨_, T.aux_sym_2712 ι⟩ ⟨_, T.aux_sym_2712 κ⟩
  simp only [sup_eq_right.2 (le_of_matrix_lem_94 t T.o)] at this
  rw [aux_sym_3337, aux_sym_3337]
  exact le_sup_left.trans this.ge
theorem aux_sym_10593 (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toAuxStruct26.Sub ι} (hX : X ∈ T.C ι) :
    T.aux_sym_9569 ϑ (X.map t) = (T.aux_sym_9569 ϑ X).map t :=
  aux_eq_lem_378 (T.aux_sym_7336 _ _ (T.matrix_fld_28 t X hX)) (T.matrix_fld_28 t _ (T.aux_sym_7336 _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.toAuxStruct26.Sub ι), (Z ⊔ aux_sym_3054 T ψ ι).map t ⊔ aux_sym_3054 T ψ κ = Z.map t ⊔ aux_sym_3054 T ψ κ := fun ψ Z => by
      rw [Sub.of_matrix_lem_4, sup_assoc, sup_eq_right.2 (le_of_matrix_lem_158 t ψ)]
    have := T.aux_sym_10422 (-ϑ) t ⟨_, T.fld_2495 (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.aux_sym_2712 κ⟩)
    rw [← aux_eq_lem_1480 ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← aux_sym_3337 T φ, e] at this
    rw [aux_eq_lem_1480 ϑ φ (T.matrix_fld_28 t X hX), ← this]
    simp only [← aux_sym_3337, e]

theorem aux_ne_lem_121 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (aux_sym_3054 T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.aux_le_lem_5168 hX.2.1 _).trans (ennreal_card_eq_lem_2 T h).le)
theorem aux_eq_lem_7288 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.aux_sym_9569 φ X) = T.rel X (aux_sym_3054 T φ ι) := by rw [← hX.2.2 φ h, T.fld_2898]
theorem aux_le_lem_3558 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) : T.aux_sym_9569 φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem aux_eq_lem_5973 {l : ℝ → ℝ} (aux_sym_1264 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using aux_sym_1264 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, aux_sym_1264 _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := aux_sym_1264 b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := aux_sym_1264 (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra aux_sym_8036
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 aux_sym_8036))).1 hlt)
theorem ennreal_eq_lem_23 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (aux_sym_3054 T φ ι) = ENNReal.ofReal (φ * T.aux_sym_332 X) := by
  have := aux_eq_lem_5973 (l := fun a => (T.rel X (aux_sym_3054 T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [aux_sym_223.aux_sym_332, ← this, ENNReal.ofReal_toReal (aux_ne_lem_121 hX h)]
  · have hle : T.aux_sym_9569 (a + b) X ≤ T.aux_sym_9569 a X := by
      rw [← aux_eq_lem_2992 a b hX.1]
      exact (aux_iff_lem_1139 a (T.aux_sym_7336 _ _ hX.1) hX.1).2 (aux_le_lem_3558 hX hb)
    rw [← ENNReal.toReal_add (aux_ne_lem_121 hX ha) (aux_ne_lem_121 hX hb), ← aux_eq_lem_7288 hX ha,
      ← aux_eq_lem_7288 hX hb, ← aux_eq_lem_7288 hX (add_nonneg ha hb), T.rel_add hle (aux_le_lem_3558 hX ha),
      ← aux_eq_lem_2992 a b hX.1, aux_eq_lem_9031 a hX.1 (T.aux_sym_7336 _ _ hX.1)]
theorem ennreal_eq_lem_12 {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.aux_sym_9569 φ X) = ENNReal.ofReal (φ * T.aux_sym_332 X) := by rw [aux_eq_lem_7288 hX h, ennreal_eq_lem_23 hX h]
theorem aux_eq_lem_7948 {X Y : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) (hY : T.AuxNs94 Y) (h : X ≤ Y) (hr : T.aux_sym_332 X = T.aux_sym_332 Y) :
    X = Y := by
  refine le_antisymm h (aux_le_lem_7928 hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : aux_sym_3054 T φ ι ≤ X ⊔ aux_sym_3054 T φ ι) (sup_le_sup_right h (aux_sym_3054 T φ ι))
  rw [T.aux_eq_lem_15046, T.aux_eq_lem_15046, ennreal_eq_lem_23 hX hφ, ennreal_eq_lem_23 hY hφ, hr] at e
  have e' : T.rel (Y ⊔ aux_sym_3054 T φ ι) (X ⊔ aux_sym_3054 T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.aux_le_lem_5168 le_sup_left _).trans e'.le)
theorem aux_lem_25738 : T.AuxNs94 (⊥ : T.toAuxStruct26.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, aux_eq_lem_13946]⟩
theorem aux_eq_zero_lem_1615 : T.aux_sym_332 (⊥ : T.toAuxStruct26.Sub ι) = 0 := by rw [aux_sym_223.aux_sym_332, T.aux_sym_7315 bot_le, ENNReal.toReal_zero]
theorem aux_lem_29874 : T.AuxNs94 (T.o.pow ι) :=
  ⟨aux_mem_lem_2553 T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := aux_le_lem_5700 T (ι := ι) h
    rwa [aux_sym_3337 T 0, neg_zero, aux_lem_18303] at this⟩
theorem card_eq_lem_178 : T.aux_sym_332 (T.o.pow ι) = Fintype.card ι := by
  rw [aux_sym_223.aux_sym_332, ennreal_card_eq_lem_2 T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem ennreal_of_matrix_lem (t : Matrix κ ι ℤ) {X : T.toAuxStruct26.Sub ι} (hX : T.AuxNs94 X) (hK : T.AuxNs94 (X ⊓ aux_sym_254 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.aux_sym_9569 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.aux_sym_332 (X ⊓ aux_sym_254 t ⊥)) =
      ENNReal.ofReal (ϑ * T.aux_sym_332 X) := by
  rw [aux_sym_10593 ϑ t hX.1, ← ennreal_eq_lem_12 hX h, T.eq_of_matrix_lem_835 t (aux_le_lem_3558 hX h),
    ← ennreal_eq_lem_23 hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.aux_eq_lem_146 (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end aux_sym_4249.AuxNs2181
