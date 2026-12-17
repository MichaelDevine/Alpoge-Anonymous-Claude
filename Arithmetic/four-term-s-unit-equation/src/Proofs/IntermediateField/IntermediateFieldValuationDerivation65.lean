import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

def auxDef_8230 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def auxDef_903 : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' auxDef_8230

def auxDef_6189 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def auxDef_8246 : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' auxDef_6189

namespace AuxNs979

local notation "L" => auxDef_903
local notation "O" => auxDef_8246

lemma aux_lem_5146 : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma aux_eq_lem_4190 (x y : Γ) : L (max x y) = max (L x) (L y) := aux_lem_5146.map_max

lemma eq_of_finset_lem_32 {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => aux_eq_lem_4190 x y) (map_zero L)
  exact this

lemma aux_iff_lem_1531 {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [auxDef_903] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma aux_lem_22930 : Z 0 := Or.inl (map_zero O)
lemma aux_lem_7401 : Z 1 := Or.inr (map_one O)
lemma aux_lem_30670 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma aux_lem_8726 {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma aux_lem_32974 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact aux_lem_30670 hx (aux_lem_8726 hy)
lemma aux_lem_16052 {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using aux_lem_7401
  | succ n ih => rw [pow_succ]; exact aux_lem_30670 ih hx
lemma aux_lem_22288 {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma of_finset_lem_138 {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction aux_lem_22930 (fun _ h1 _ h2 => aux_lem_22288 h1 h2) (fun b _ => h b)

lemma aux_lem_8546 {x : Γ} (h : aux_sym_9748 x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact aux_lem_22930
  | coe u =>
    right
    simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [auxDef_8246, WithZero.map'_coe]
    congr 1

lemma aux_lt_lem_85 {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using aux_iff_lem_1531.mp h0)
    | coe u =>
      simp only [auxDef_903, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [auxDef_8246] at hx
      rcases hy with hy | hy
      · simp [auxDef_8246] at hy
      simp only [auxDef_8246, WithZero.map'_coe] at hx hy
      have hx' : auxDef_6189 u = 1 := by exact_mod_cast hx
      have hy' : auxDef_6189 v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma aux_lt_lem_378 {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (aux_lem_5146 (not_lt.mp h')) (not_le.mpr h)

lemma aux_eq_lem_2431 {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : aux_sym_6360 x = aux_sym_6360 y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [auxDef_903, WithZero.map'_coe]
      congr 1

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma eq_of_valuation_lem_484 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym_4 w' a) = L (aux_sym_4 w a) := by
  simp only [aux_sym_4, eq_of_finset_lem_32, H]

lemma eq_of_valuation_lem_156 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym_2 D w' a) = L (aux_sym_2 D w a) := by
  simp only [aux_sym_2, map_div₀, map_pow, eq_of_finset_lem_32, H, eq_of_valuation_lem_484 w w' H]

lemma eq_of_valuation_lem_374 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym_6 D w' a) = L (aux_sym_6 D w a) := by
  simp only [aux_sym_6, map_div₀, map_pow, aux_eq_lem_4190, H, eq_of_valuation_lem_484 w w' H]

lemma eq_of_valuation_lem_215 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym w' a) = L (aux_sym w a) := by
  simp only [aux_sym, map_div₀, aux_eq_lem_4190, H, eq_of_valuation_lem_484 w w' H]

lemma eq_of_valuation_lem_481 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym_5 w' a) = L (aux_sym_5 w a) := by
  simp only [aux_sym_5, map_div₀, map_pow, H, eq_of_valuation_lem_484 w w' H]

lemma eq_of_valuation_lem_173 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym_2030 D w' a) = L (aux_sym_2030 D w a) := by
  simp only [aux_sym_2030, map_div₀, map_pow, H, eq_of_valuation_lem_484 w w' H]

lemma eq_of_valuation_lem_36 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (aux_sym_7 D w' a) = L (aux_sym_7 D w a) := by
  simp only [aux_sym_7, map_div₀, map_mul, map_pow, aux_eq_lem_4190, eq_of_valuation_lem_156 w w' H, eq_of_valuation_lem_481 w w' H, eq_of_valuation_lem_215 w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma aux_lem_4718 (a : Fin 4 → F) : Z (aux_sym_4 w a) := of_finset_lem_138 _ _ fun _ => hw _
lemma aux_lem_12159 (a : Fin 4 → F) : Z (aux_sym_2 D w a) :=
  aux_lem_32974 (of_finset_lem_138 _ _ fun _ => hw _) (aux_lem_16052 (aux_lem_4718 w hw a) _)
lemma aux_lem_27709 (a : Fin 4 → F) : Z (aux_sym_6 D w a) := aux_lem_32974 (aux_lem_22288 (hw _) (hw _)) (aux_lem_16052 (aux_lem_4718 w hw a) _)
lemma aux_lem_9581 (a : Fin 4 → F) : Z (aux_sym w a) := aux_lem_32974 (aux_lem_22288 (hw _) (hw _)) (aux_lem_4718 w hw a)
lemma aux_lem_3073 (a : Fin 4 → F) : Z (aux_sym_5 w a) := aux_lem_32974 (hw _) (aux_lem_16052 (aux_lem_4718 w hw a) _)
lemma aux_lem_5472 (a : Fin 4 → F) : Z (aux_sym_2030 D w a) := aux_lem_32974 (hw _) (aux_lem_16052 (aux_lem_4718 w hw a) _)
lemma aux_lem_26225 (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (aux_sym_6281 D w δ a k) :=
  aux_lem_32974 (hw _) (aux_lem_16052 (aux_lem_4718 w hw a) _)
lemma aux_lem_6503 (δ : F → F) (a : Fin 4 → F) : Z (aux_sym_9735 D w δ a) := of_finset_lem_138 _ _ fun k => aux_lem_26225 w hw δ a k

end

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma eq_of_valuation_lem_421 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (aux_sym_6281 D w' δ a k) = L (aux_sym_6281 D w δ a k) := by
  simp only [aux_sym_6281, map_div₀, map_pow, H, eq_of_valuation_lem_484 w w' H]

lemma eq_of_valuation_lem_127 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (aux_sym_9735 D w' δ a) = L (aux_sym_9735 D w δ a) := by
  simp only [aux_sym_9735, eq_of_finset_lem_32, eq_of_valuation_lem_421 w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma aux_eq_lem_9602 (b : Fin 4 → F) (i : Fin 4) : aux_sym_648 b i = b (σ i) := by
  fin_cases i <;> rfl

lemma aux_sym_1322 (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma aux_eq_lem_1238 (b : Fin 4 → F) : aux_sym_648 (aux_sym_648 b) = b := by
  funext i; rw [aux_eq_lem_9602, aux_eq_lem_9602, aux_sym_1322]

lemma aux_sym_1973 (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [aux_eq_lem_9602]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = aux_sym_648 b (σ i) := by rw [aux_eq_lem_9602, aux_sym_1322]
      rw [this]; exact Finset.le_sup (f := fun i => w (aux_sym_648 b i)) (Finset.mem_univ _)

lemma aux_eq_lem_7552 (b : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D (aux_sym_648 b) i j = aux_sym_68 D b (σ i) (σ j) := by
  simp only [aux_sym_68, aux_eq_lem_9602]

lemma eq_of_valuation_lem_145 (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_2 D w (aux_sym_648 b) = aux_sym_2 D w b := by
  unfold aux_sym_2
  rw [aux_sym_1973]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [aux_eq_lem_7552]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : aux_sym_68 D b q.1 q.2 = aux_sym_68 D (aux_sym_648 b) (σ q.1) (σ q.2) := by rw [aux_eq_lem_7552, aux_sym_1322, aux_sym_1322]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma aux_eq_lem_398 (δ : F → F) (b : Fin 4 → F) : aux_sym_3 D δ (aux_sym_648 b) 2 = aux_sym_3 D δ b 0 := by
  simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_648, Fin.succAbove]
  ring_nf
  try simp

lemma aux_eq_lem_7392 (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    aux_sym_3 D δ' a k - aux_sym_3 D δ a k = 4 * aux_sym_14 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma aux_lem_2230 (a e : Fin 4 → F) (k : Fin 4) : aux_sym_14 D a e k =
    e (k.succAbove 0) * aux_sym_68 D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * aux_sym_68 D a (k.succAbove 0) (k.succAbove 1) := by
  simp [aux_sym_14, Matrix.det_fin_three, aux_sym_68]
  ring

end

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma aux_sym_3161 (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ aux_sym_4 w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma ne_zero_of_valuation_lem_12 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : aux_sym_4 w a ≠ 0 := by
  intro h
  have := aux_sym_3161 w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma aux_lem_31275 (w : Valuation F Γ) (a : Fin 4 → F) (hn : aux_sym_4 w a ≠ 0) (i j : Fin 4) :
    w (aux_sym_68 D a i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
  unfold aux_sym_2
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma le_of_valuation_lem_471 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym w a ≤ 1 := by
  unfold aux_sym
  by_cases hn : aux_sym_4 w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (aux_sym_3161 w a 0) (aux_sym_3161 w a 1)

lemma aux_le_lem_7957 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma le_of_valuation_lem_172 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_2030 D w a ≤ aux_sym_6 D w a :=
  aux_le_lem_7957 (le_max_left _ _)

lemma le_of_valuation_lem_406 (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_2030 D w (aux_sym_648 b) ≤ aux_sym_6 D w b := by
  unfold aux_sym_2030 aux_sym_6
  rw [aux_sym_1973, aux_eq_lem_7552]
  exact aux_le_lem_7957 (le_max_right _ _)

lemma le_of_valuation_lem_65 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    aux_sym_6281 D w δ a k ≤ aux_sym_9735 D w δ a :=
  Finset.le_sup (f := aux_sym_6281 D w δ a) (Finset.mem_univ k)

lemma eq_of_valuation_lem_440 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_6281 D w δ (aux_sym_648 b) 2 = aux_sym_6281 D w δ b 0 := by
  unfold aux_sym_6281; rw [aux_eq_lem_398, aux_sym_1973]

lemma aux_le_lem_2428 {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (aux_le_lem_7957 h) (le_max_left _ _)
  · refine le_trans (aux_le_lem_7957 h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma aux_sym_1230 (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma aux_sym_6813 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : aux_sym_4 w a ≠ 0) (k : Fin 4) :
    w (aux_sym_3 D δ' a k) ≤ max (w (aux_sym_3 D δ a k)) (w 8 * aux_sym_2 D w a * aux_sym_4 w a ^ 3) := by
  have e := aux_eq_lem_7392 (D := D) δ δ' φ a k
  have e' : aux_sym_3 D δ' a k =
      aux_sym_3 D δ a k + 4 * aux_sym_14 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, aux_lem_2230]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * aux_sym_68 D a j l) ≤
      w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * aux_sym_4 w a) * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (aux_sym_3161 w a i) _)) (aux_lem_31275 w a hn j l)
      _ = w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by rw [aux_sym_1230]; ac_rfl

lemma le_of_valuation_lem_174 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : aux_sym_4 w a ≠ 0) (k : Fin 4) :
    aux_sym_6281 D w δ' a k ≤ max (aux_sym_6281 D w δ a k) (w 8 * aux_sym_2 D w a) := by
  unfold aux_sym_6281
  apply aux_le_lem_2428 (pow_ne_zero _ hn)
  exact aux_sym_6813 w δ δ' φ hc a hn k

lemma le_of_valuation_lem_407 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : aux_sym_4 w a ≠ 0) :
    aux_sym_9735 D w δ' a ≤ max (aux_sym_9735 D w δ a) (w 8 * aux_sym_2 D w a) :=
  Finset.sup_le fun k _ => le_trans (le_of_valuation_lem_174 w δ δ' φ hc a hn k)
    (max_le_max (le_of_valuation_lem_65 w δ a k) le_rfl)

lemma aux_eq_lem_2520 (a e : Fin 4 → F) :
    aux_sym_14 D a e 2 = e 0 * aux_sym_68 D a 1 3 - e 1 * aux_sym_68 D a 0 3 + e 3 * aux_sym_68 D a 0 1 := by
  rw [aux_lem_2230]; rfl

lemma le_of_valuation_lem_37 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : aux_sym_4 w a ≠ 0) :
    aux_sym_6281 D w δ' a 2 ≤ max (aux_sym_6281 D w δ a 2) (w 8 * max (aux_sym w a * aux_sym_2 D w a) (aux_sym_2030 D w a)) := by
  unfold aux_sym_6281
  apply aux_le_lem_2428 (pow_ne_zero _ hn)
  have e := aux_eq_lem_7392 (D := D) δ δ' φ a 2
  have e' : aux_sym_3 D δ' a 2 =
      aux_sym_3 D δ a 2 + 4 * aux_sym_14 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, aux_eq_lem_2520]
  set M := max (aux_sym w a * aux_sym_2 D w a) (aux_sym_2030 D w a)
  have hem : aux_sym w a * aux_sym_4 w a = max (w (a 0)) (w (a 1)) := by unfold aux_sym; rw [div_mul_cancel₀ _ hn]
  have hpn : aux_sym_2030 D w a * aux_sym_4 w a ^ 2 = w (aux_sym_68 D a 0 1) := by
    unfold aux_sym_2030; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * aux_sym_68 D a j l) ≤
      w 2 * (M * aux_sym_4 w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ aux_sym w a * aux_sym_4 w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (aux_sym w a * aux_sym_4 w a)) * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (aux_lem_31275 w a hn j l)
      _ = w 2 * ((aux_sym w a * aux_sym_2 D w a) * aux_sym_4 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * aux_sym_4 w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * aux_sym_68 D a 0 1) ≤ w 2 * (M * aux_sym_4 w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * aux_sym_4 w a) * (aux_sym_2030 D w a * aux_sym_4 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (aux_sym_3161 w a 3) _)) le_rfl
      _ = w 2 * (aux_sym_2030 D w a * aux_sym_4 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * aux_sym_4 w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * aux_sym_4 w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * aux_sym_4 w a ^ 3 := by rw [aux_sym_1230]; ac_rfl

end

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma lt_of_valuation_lem_19 (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma aux_sym_8855 (aux_sym_6643 w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (aux_sym_5944 : ∀ g, Z (aux_sym_6643 g))
    (H : ∀ g, L (w' g) = L (aux_sym_6643 g)) (hc : ∀ g, aux_sym_6643 (δ' g - δ0 g - φ * D g) ≤ aux_sym_6643 2 * aux_sym_6643 g)
    (h2 : aux_sym_6643 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : aux_sym_644 D aux_sym_6643 δ0 b) :
    aux_sym_644 D w' δ' b ∨ (¬ aux_sym aux_sym_6643 b < 1 ∧ aux_sym_644 D w' δ' (aux_sym_648 b)) := by
  have hn : aux_sym_4 aux_sym_6643 b ≠ 0 := ne_zero_of_valuation_lem_12 aux_sym_6643 b hb
  have h_step_21241 := lt_of_valuation_lem_19 aux_sym_6643 h2
  unfold aux_sym_644 at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold aux_sym_644
    have h_step_7172 : aux_sym w' b < 1 := by
      apply aux_lt_lem_378
      rw [eq_of_valuation_lem_215 aux_sym_6643 w' H, map_one]
      simpa using aux_lt_lem_85 (aux_lem_9581 aux_sym_6643 aux_sym_5944 b) aux_lem_7401 hem
    rw [if_pos h_step_7172]
    have hpos : 0 < aux_sym aux_sym_6643 b * aux_sym_2 D aux_sym_6643 b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply aux_lt_lem_378
      rw [eq_of_valuation_lem_173 aux_sym_6643 w' H, map_mul, eq_of_valuation_lem_215 aux_sym_6643 w' H, eq_of_valuation_lem_156 aux_sym_6643 w' H, ← map_mul]
      exact aux_lt_lem_85 (aux_lem_5472 aux_sym_6643 aux_sym_5944 b) (aux_lem_30670 (aux_lem_9581 aux_sym_6643 aux_sym_5944 b) (aux_lem_12159 aux_sym_6643 aux_sym_5944 b)) r1
    · have hm : aux_sym_6281 D aux_sym_6643 δ' b 2 < aux_sym aux_sym_6643 b * aux_sym_2 D aux_sym_6643 b := by
        refine lt_of_le_of_lt (le_of_valuation_lem_37 aux_sym_6643 δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos h_step_21241
      apply aux_lt_lem_378
      rw [eq_of_valuation_lem_421 aux_sym_6643 w' H, map_mul, eq_of_valuation_lem_215 aux_sym_6643 w' H, eq_of_valuation_lem_156 aux_sym_6643 w' H, ← map_mul]
      exact aux_lt_lem_85 (aux_lem_26225 aux_sym_6643 aux_sym_5944 δ' b 2) (aux_lem_30670 (aux_lem_9581 aux_sym_6643 aux_sym_5944 b) (aux_lem_12159 aux_sym_6643 aux_sym_5944 b)) hm
  · obtain ⟨aux_sym_6612, r1, r2, aux_sym_1252⟩ := R
    have e1 : aux_sym aux_sym_6643 b = 1 := le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp hem)
    have hep : 0 < aux_sym_2 D aux_sym_6643 b := lt_of_le_of_lt zero_le r2
    have hjm : aux_sym_9735 D aux_sym_6643 δ' b < aux_sym_2 D aux_sym_6643 b :=
      lt_of_le_of_lt (le_of_valuation_lem_407 aux_sym_6643 δ0 δ' φ hc b hn) (max_lt aux_sym_1252 (mul_lt_of_lt_one_left hep h_step_21241))
    have h_step_13337 : L (aux_sym w' b) = 1 := by rw [eq_of_valuation_lem_215 aux_sym_6643 w' H, e1, map_one]
    have h_step_16037 : L (aux_sym w' (aux_sym_648 b)) = 1 := by rw [eq_of_valuation_lem_215 aux_sym_6643 w' H, aux_sym_6612, map_one]
    have h_step_25884 : L (aux_sym_6 D w' b) < L (aux_sym_2 D w' b) := by
      rw [eq_of_valuation_lem_374 aux_sym_6643 w' H, eq_of_valuation_lem_156 aux_sym_6643 w' H]; exact aux_lt_lem_85 (aux_lem_27709 aux_sym_6643 aux_sym_5944 b) (aux_lem_12159 aux_sym_6643 aux_sym_5944 b) r2
    have h_step_5664 : L (aux_sym_9735 D w' δ' b) < L (aux_sym_2 D w' b) := by
      rw [eq_of_valuation_lem_127 aux_sym_6643 w' H, eq_of_valuation_lem_156 aux_sym_6643 w' H]; exact aux_lt_lem_85 (aux_lem_6503 aux_sym_6643 aux_sym_5944 δ' b) (aux_lem_12159 aux_sym_6643 aux_sym_5944 b) hjm
    have h_step_44761 : L (aux_sym_2030 D w' b) ≤ L (aux_sym_6 D w' b) := aux_lem_5146 (le_of_valuation_lem_172 w' b)
    have h_step_55028 : L (aux_sym_6281 D w' δ' b 2) ≤ L (aux_sym_9735 D w' δ' b) := aux_lem_5146 (le_of_valuation_lem_65 w' δ' b 2)
    by_cases hb1 : aux_sym w' b < 1
    · left; unfold aux_sym_644; rw [if_pos hb1]
      constructor
      · apply aux_lt_lem_378; rw [map_mul, h_step_13337, one_mul]; exact lt_of_le_of_lt h_step_44761 h_step_25884
      · apply aux_lt_lem_378; rw [map_mul, h_step_13337, one_mul]; exact lt_of_le_of_lt h_step_55028 h_step_5664
    · by_cases hx1 : aux_sym w' (aux_sym_648 b) = 1
      · left; unfold aux_sym_644; rw [if_neg hb1]
        refine ⟨hx1, ?_, aux_lt_lem_378 h_step_25884, aux_lt_lem_378 h_step_5664⟩
        apply aux_lt_lem_378
        rw [eq_of_valuation_lem_481 aux_sym_6643 w' H, map_one]
        simpa using aux_lt_lem_85 (aux_lem_3073 aux_sym_6643 aux_sym_5944 b) aux_lem_7401 r1
      · right
        refine ⟨hem, ?_⟩
        have hx : aux_sym w' (aux_sym_648 b) < 1 := lt_of_le_of_ne (le_of_valuation_lem_471 _ _) hx1
        unfold aux_sym_644; rw [if_pos hx, eq_of_valuation_lem_145]
        constructor
        · apply aux_lt_lem_378; rw [map_mul, h_step_16037, one_mul]
          exact lt_of_le_of_lt (aux_lem_5146 (le_of_valuation_lem_406 w' b)) h_step_25884
        · apply aux_lt_lem_378; rw [map_mul, h_step_16037, one_mul, eq_of_valuation_lem_440]
          exact lt_of_le_of_lt (aux_lem_5146 (le_of_valuation_lem_65 w' δ' b 0)) h_step_5664

end

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

lemma aux_eq_lem_9367 {x y : Γ} (h : L x = L y) : aux_sym_6360 x = aux_sym_6360 y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (aux_iff_lem_1531.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (aux_iff_lem_1531.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [auxDef_903, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma aux_eq_lem_13094 (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    aux_sym_78 a ζ (i, !s) = aux_sym_648 (aux_sym_78 a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [aux_sym_78, aux_sym_389, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [aux_eq_lem_1238]

lemma aux_sym_1970 (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_648 b) k = aux_sym_3 D δ b (σ k) := by
  fin_cases k <;> simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_648, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma eq_of_valuation_lem_466 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    aux_sym_9735 D w δ (aux_sym_648 b) = aux_sym_9735 D w δ b := by
  have e : ∀ k, aux_sym_6281 D w δ (aux_sym_648 b) k = aux_sym_6281 D w δ b (σ k) := by
    intro k; unfold aux_sym_6281; rw [aux_sym_1970, aux_sym_1973]
  unfold aux_sym_9735
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact le_of_valuation_lem_65 w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← aux_sym_1322 k, ← e]; exact le_of_valuation_lem_65 w δ (aux_sym_648 b) _

lemma eq_of_valuation_lem_420 (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_6 D w (aux_sym_648 b) = aux_sym_6 D w b := by
  unfold aux_sym_6; rw [aux_sym_1973, aux_eq_lem_7552, aux_eq_lem_7552, max_comm]; rfl

lemma eq_of_valuation_lem_256 (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    aux_sym_5 w (aux_sym_648 b) = aux_sym_5 w b := by
  unfold aux_sym_5; rw [aux_sym_1973]
  congr 2
  unfold aux_sym_246
  simp only [aux_eq_lem_9602]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma of_valuation_lem_30 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : aux_sym_644 D w δ b) (hem : ¬ aux_sym w b < 1) :
    aux_sym_644 D w δ (aux_sym_648 b) := by
  unfold aux_sym_644 at R ⊢
  rw [if_neg hem] at R
  obtain ⟨aux_sym_6612, r1, r2, aux_sym_1252⟩ := R
  rw [if_neg (by rw [aux_sym_6612]; exact lt_irrefl 1), aux_eq_lem_1238, eq_of_valuation_lem_256 w b hb, eq_of_valuation_lem_420,
    eq_of_valuation_lem_145, eq_of_valuation_lem_466]
  exact ⟨le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp hem), r1, r2, aux_sym_1252⟩

lemma aux_ne_zero_lem_888 (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b) : aux_sym_6 D w b ≠ 0 := by
  unfold aux_sym_6
  refine div_ne_zero ?_ (pow_ne_zero _ (ne_zero_of_valuation_lem_12 w b hs.ne))
  intro h
  have := le_max_left (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.aux_sym_8187 0 1 (by decide) this

lemma ne_zero_of_valuation_lem_3 (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b) : aux_sym_2030 D w b ≠ 0 := by
  unfold aux_sym_2030
  refine div_ne_zero ?_ (pow_ne_zero _ (ne_zero_of_valuation_lem_12 w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.aux_sym_8187 0 1 (by decide)

lemma ne_zero_of_valuation_lem_24 (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b) : aux_sym_2 D w b ≠ 0 := by
  intro h
  have := aux_lem_31275 (D := D) w b (ne_zero_of_valuation_lem_12 w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.aux_sym_8187 0 1 (by decide) this

lemma ne_zero_of_valuation_lem_32 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : aux_sym_9970 D b) :
    aux_sym_2658 D w δ b ≠ 0 := by
  have h : (aux_sym_6 D w b * aux_sym_2 D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (aux_ne_zero_lem_888 w b hs) (ne_zero_of_valuation_lem_24 w b hs))
  have hle : (aux_sym_6 D w b * aux_sym_2 D w b) ^ 2 ≤ aux_sym_2658 D w δ b := by
    unfold aux_sym_2658; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma ne_zero_of_valuation_lem_13 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : aux_sym_9970 D a)
    (hs : ∀ q, aux_sym_9970 D (aux_sym_78 a ζ q)) : aux_sym_5675 D w δ a ζ ≠ 0 := by
  unfold aux_sym_5675
  split_ifs with h1 h2
  · exact ne_zero_of_valuation_lem_32 w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (ne_zero_of_valuation_lem_3 w _ (hs _)) (ne_zero_of_valuation_lem_24 w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 w a ha)

end

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

def AuxNs2684 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → aux_sym_9970 D a → AuxNs297 → Choice →
  aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) → aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) →
  aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) q) < aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) ^ 8 →
  aux_sym_6360 (aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) =
    aux_sym_6360 (aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))

def auxDef_10232 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → aux_sym_9970 D a → AuxNs297 → Choice →
  (¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) →
  aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))

theorem reduce (hI : AuxNs2684) (hO : auxDef_10232) : auxDef_6589 := by
  intro aux_sym_9300 hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ d g, L (S.w d g) = L (S.aux_sym_6643 g) := fun d g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : ∀ d, S.w d 2 < 1 := fun d => aux_lt_lem_378 (by
    rw [H d, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  have aux_sym_9176 := hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h2 S.aux_sym_1668 hζ ha
  have h_step_41877 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (h_step_38452 d) (S.ap d) hζ ha
  have hs : ∀ q, aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := fun q => (aux_sym_9176 q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨ne_zero_of_valuation_lem_13 _ _ a _ ha hs, fun d => ⟨ne_zero_of_valuation_lem_13 _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) →
        aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) →
        aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) =
          aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
      intro q aux_sym_6612 aux_sym_3555
      rw [((h_step_41877 d) q).2 aux_sym_3555 |>.1, (aux_sym_9176 q).2 aux_sym_6612 |>.1]
      by_cases hnb :
          aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) q) < aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha aux_sym_9300 hC aux_sym_6612 aux_sym_3555 hnb
      · have h_step_53090 :
            ¬ aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply aux_lt_lem_378
          rw [eq_of_valuation_lem_481 _ _ (H d), map_pow, eq_of_valuation_lem_215 _ _ (H d), ← map_pow]
          exact aux_lt_lem_85 (aux_lem_3073 _ aux_sym_5944 _) (aux_lem_16052 (aux_lem_9581 _ aux_sym_5944 _) 8) h
        apply aux_eq_lem_9367
        unfold aux_sym_2658
        rw [if_neg hnb, if_neg h_step_53090]
        simp only [aux_eq_lem_4190, map_pow, map_mul, map_zero, eq_of_valuation_lem_374 _ _ (H d), eq_of_valuation_lem_156 _ _ (H d),
          eq_of_valuation_lem_36 _ _ (H d)]
    by_cases hR : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases aux_sym_8855 S.aux_sym_6643 (S.w d) S.δ0 (S.δ d) φ aux_sym_5944 (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, !s)) := by
          rw [aux_eq_lem_13094]; exact of_valuation_lem_30 _ _ _ (hs _).eq hq hem
        have h_step_48525 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, !s)) := by
          rw [aux_eq_lem_13094]; exact h1
        exact key _ hq' h_step_48525
    · exact hO K F D S a z d hz ha aux_sym_9300 hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases aux_sym_8855 S.aux_sym_6643 (S.w d) S.δ0 (S.δ d) φ aux_sym_5944 (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [aux_eq_lem_13094]; exact h1⟩

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

def auxDef_9579 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → aux_sym_9970 D a → AuxNs297 → Choice →
  (¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) →
  (∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) →
  aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))

def auxDef_98 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → aux_sym_9970 D a → AuxNs297 → Choice →
  (¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) →
  (¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) →
  (∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) →
  aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma eq_of_valuation_lem_384 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : aux_sym_4 w a ≠ 0) : max (aux_sym_2 D w a) (aux_sym_9735 D w δ' a) = max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) := by
  have h_step_21241 : w 8 ≤ 1 := (lt_of_valuation_lem_19 w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * aux_sym_2 D w a) → max (aux_sym_2 D w a) x ≤ max (aux_sym_2 D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le h_step_21241) (le_max_left _ _)
  exact le_antisymm (hle _ _ (le_of_valuation_lem_407 w δ δ' φ hc a hn)) (hle _ _ (le_of_valuation_lem_407 w δ' δ (-φ) hc' a hn))

end

theorem aux_lem_9236 (hR : auxDef_9579) (hC : auxDef_98) : auxDef_10232 := by
  intro K F _ _ _ _ _ D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408
  by_cases h_step_29834 : ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834
  by_cases h_step_24047 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_24047
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h_step_4308 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply h_step_24047
    refine ⟨q, aux_lt_lem_378 ?_⟩
    rw [eq_of_valuation_lem_215 _ _ H, map_one]
    simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 hq
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold aux_sym_5675
  rw [dif_neg h_step_29834, dif_neg h_step_24047, dif_neg h_step_12408, dif_neg h_step_4308]
  apply aux_eq_lem_9367
  rw [map_pow, map_pow, aux_eq_lem_4190, aux_eq_lem_4190, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_127 _ _ H, ← aux_eq_lem_4190, ← aux_eq_lem_4190,
    eq_of_valuation_lem_384 S.aux_sym_6643 S.δ0 (S.δ d) φ hc h2 a (ne_zero_of_valuation_lem_12 _ a ha.ne)]

theorem aux_lem_16672 (hI : AuxNs2684) (hR : auxDef_9579) (hC : auxDef_98) : auxDef_6589 := reduce hI (aux_lem_9236 hR hC)

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma aux_sym_992 (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma eq_of_valuation_lem_266 (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (aux_sym_3161 w b 0) (aux_sym_3161 w b 1)) (max_le (aux_sym_3161 w b 2) (aux_sym_3161 w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma eq_of_valuation_lem_272 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    aux_sym_4 w (aux_sym_78 a ζ q) = aux_sym_4 w a := by
  have h1 := aux_sym_992 w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [eq_of_valuation_lem_266, eq_of_valuation_lem_266]
  fin_cases i <;> cases s <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, h1, max_comm, max_left_comm]

lemma iff_of_valuation_lem_23 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : aux_sym_4 w a ≠ 0)
    (q : Fin 3 × Bool) :
    aux_sym w (aux_sym_78 a ζ q) < 1 ↔ w (a (P q).1) < aux_sym_4 w a ∧ w (a (P q).2) < aux_sym_4 w a := by
  have h1 := aux_sym_992 w ζ hζ
  unfold aux_sym
  rw [eq_of_valuation_lem_272 w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, h1, P]

lemma aux_eq_lem_13296 (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma aux_sym_162 (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : aux_sym_4 w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < aux_sym_4 w a) (h2 : w (a j) < aux_sym_4 w a) (h3 : w (a k) < aux_sym_4 w a) : False := by
  have hl : ∃ l, w (a l) = aux_sym_4 w a ∧ ∀ m, m ≠ l → w (a m) < aux_sym_4 w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := aux_eq_lem_13296 i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < aux_sym_4 w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have h_step_42574 : w (a l ^ 8) = aux_sym_4 w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at h_step_42574
    rw [← e, h_step_42574] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at h_step_42574
    rw [← e, h_step_42574] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_step_42574
    rw [← e, h_step_42574] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_step_42574
    rw [← e, h_step_42574] at this; exact lt_irrefl _ this

lemma eq_of_valuation_lem_407 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_4 w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : aux_sym w (aux_sym_78 a ζ q) < 1) (h' : aux_sym w (aux_sym_78 a ζ q') < 1) : q = q' := by
  rw [iff_of_valuation_lem_23 w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (aux_sym_162 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (aux_sym_162 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma eq_of_valuation_lem_70 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (aux_sym_68 D (aux_sym_78 a ζ (2, false)) 0 1) = w (aux_sym_68 D a 0 3) := by
  have e : aux_sym_68 D (aux_sym_78 a ζ (2, false)) 0 1 = ζ * aux_sym_68 D a 0 3 := by
    simp [aux_sym_68, aux_sym_78, aux_sym_389, aux_sym_425, Derivation.leibniz, hD]; ring
  rw [e, map_mul, aux_sym_992 w ζ hζ, one_mul]

lemma eq_of_valuation_lem_462 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (aux_sym_68 D (aux_sym_78 a ζ (2, true)) 0 1) = w (aux_sym_68 D a 2 1) := by
  have e : aux_sym_68 D (aux_sym_78 a ζ (2, true)) 0 1 = ζ * aux_sym_68 D a 2 1 := by
    simp [aux_sym_68, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Derivation.leibniz, hD]; ring
  rw [e, map_mul, aux_sym_992 w ζ hζ, one_mul]

lemma eq_of_valuation_lem_333 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (aux_sym_68 D (aux_sym_78 a ζ q) 0 1) = w (aux_sym_68 D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [aux_sym_68, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, P]; done)
    | exact eq_of_valuation_lem_70 w a ζ hζ hD
    | exact eq_of_valuation_lem_462 w a ζ hζ hD

lemma le_of_valuation_lem_306 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : aux_sym_4 w a ≠ 0) (q : Fin 3 × Bool) : aux_sym_2030 D w (aux_sym_78 a ζ q) ≤ aux_sym_2 D w a := by
  unfold aux_sym_2030
  rw [eq_of_valuation_lem_272 w a ζ hζ, eq_of_valuation_lem_333 w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact aux_lem_31275 w a hn _ _

lemma aux_eq_lem_7162 {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma of_valuation_lem_22 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : aux_sym_4 w a ≠ 0) (q : Fin 3 × Bool)
    (hs : aux_sym_9970 D (aux_sym_78 a ζ q)) (he : aux_sym w (aux_sym_78 a ζ q) < 1) (hR : ¬ aux_sym_644 D w δ (aux_sym_78 a ζ q)) :
    max (aux_sym_2030 D w (aux_sym_78 a ζ q) * aux_sym_2 D w a) (aux_sym_6281 D w δ' (aux_sym_78 a ζ q) 2 ^ 2) =
      max (aux_sym_2030 D w (aux_sym_78 a ζ q) * aux_sym_2 D w a) (aux_sym_6281 D w δ (aux_sym_78 a ζ q) 2 ^ 2) := by
  set c := aux_sym_78 a ζ q
  have hnc : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := le_of_valuation_lem_37 w δ δ' φ hc c hnc
  have e2 := le_of_valuation_lem_37 w δ' δ (-φ) hc' c hnc
  have h_step_21241 := lt_of_valuation_lem_19 w h2
  unfold aux_sym_644 at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (aux_sym w c * aux_sym_2 D w c) (aux_sym_2030 D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine aux_eq_lem_7162 e1 e2 ?_
    calc (w 8 * aux_sym_2030 D w c) ^ 2 ≤ aux_sym_2030 D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le h_step_21241.le) 2
      _ = aux_sym_2030 D w c * aux_sym_2030 D w c := sq _
      _ ≤ aux_sym_2030 D w c * aux_sym_2 D w a := mul_le_mul_right (le_of_valuation_lem_306 w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < aux_sym w c * aux_sym_2 D w c := lt_of_le_of_lt zero_le hB
    have hm0 : aux_sym w c * aux_sym_2 D w c ≤ aux_sym_6281 D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (aux_sym w c * aux_sym_2 D w c) < aux_sym_6281 D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos h_step_21241) hm0
    have hle : aux_sym_6281 D w δ c 2 ≤ aux_sym_6281 D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have aux_sym_1561 : aux_sym_6281 D w δ' c 2 ≤ aux_sym_6281 D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm aux_sym_1561 hle]

end

lemma of_valuation_derivation_lem_57 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (aux_sym_2030 D w' c * aux_sym_2 D w' a) (aux_sym_6281 D w' δ c 2 ^ 2) ^ 2) =
      L (max (aux_sym_2030 D w c * aux_sym_2 D w a) (aux_sym_6281 D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, aux_eq_lem_4190, map_mul, eq_of_valuation_lem_173 w w' H, eq_of_valuation_lem_156 w w' H, eq_of_valuation_lem_421 w w' H]

def auxDef_58 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → aux_sym_9970 D a → AuxNs297 → Choice →
  (¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) →
  (¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) →
  (¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) →
  (∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) →
  aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z))

theorem aux_lem_29771 (hV : auxDef_58) : auxDef_98 := by
  intro K F _ _ _ _ _ D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_24047
  by_cases h_step_4308 : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_4308 h_step_24047
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  have hs : ∀ q, aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := fun q =>
    (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have aux_sym_2439 := h_step_4308.choose_spec
  have h_step_8192 := h_step_24047.choose_spec
  have h_step_36552 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) h_step_4308.choose) < 1 := by
    apply aux_lt_lem_378
    rw [eq_of_valuation_lem_215 _ _ H, map_one]
    simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 aux_sym_2439
  have heq : h_step_24047.choose = h_step_4308.choose :=
    eq_of_valuation_lem_407 (S.w d) a _ hζ ha.eq (ne_zero_of_valuation_lem_12 _ a ha.ne) _ _ h_step_8192 h_step_36552
  unfold aux_sym_5675
  rw [dif_neg h_step_29834, dif_pos h_step_24047, dif_neg h_step_12408, dif_pos h_step_4308, heq]
  apply aux_eq_lem_9367
  rw [of_valuation_derivation_lem_57 S.aux_sym_6643 (S.w d) H,
    of_valuation_lem_22 S.aux_sym_6643 S.δ0 (S.δ d) φ hc h2 a _ hζ hD (ne_zero_of_valuation_lem_12 _ a ha.ne) _ (hs _) aux_sym_2439
    (fun h => h_step_12408 ⟨_, h⟩)]

theorem aux_lem_21567 (hI : AuxNs2684) (hR : auxDef_9579) (hV : auxDef_58) : auxDef_6589 := aux_lem_16672 hI hR (aux_lem_29771 hV)

end AuxNs979

namespace AuxNs979

local notation "L" => auxDef_903

lemma eq_of_valuation_derivation_lem_115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c)
    (hnb : aux_sym_5 w c < aux_sym w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = aux_sym_4 w c := by
  have hN := ne_zero_of_valuation_lem_12 w c hs.ne
  have h_step_16365 : 0 < aux_sym_4 w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_6539 : w (aux_sym_246 c) < aux_sym_4 w c ^ 8 := by
    have h1 : aux_sym_5 w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (le_of_valuation_lem_471 w c))
    unfold aux_sym_5 at h1; rwa [div_lt_one₀ h_step_16365] at h1
  have aux_sym_3145 : w (c 0) = w (c 1) := by
    by_contra aux_sym_8036
    have key : w (aux_sym_246 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold aux_sym_246
      rcases lt_or_gt_of_ne aux_sym_8036 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : aux_sym_5 w c = aux_sym w c ^ 8 := by unfold aux_sym_5 aux_sym; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    unfold aux_sym_644 at hr
    split_ifs at hr with hem
    · have h4 := eq_of_valuation_lem_266 w c
      have hlt : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by
        unfold aux_sym at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (aux_sym_3161 w c 2) (aux_sym_3161 w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold aux_sym at h1
      rw [aux_sym_1973, div_eq_one_iff_eq hN] at h1
      simpa [aux_sym_648] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra aux_sym_8036
    have e : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by unfold aux_sym_246; linear_combination hs.eq
    have key : w (aux_sym_246 c) = aux_sym_4 w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne aux_sym_8036 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt h_step_6539)
  refine ⟨aux_sym_3145, ?_⟩
  rw [← hm, h23, max_self]

lemma of_derivation_lem_148 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : aux_sym_246 c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    aux_sym_2142 D δ' c - aux_sym_2142 D δ c =
      aux_sym_246 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (aux_sym_68 D c 3 1 / p) ^ 2 *
        ((δ' (aux_sym_246 c / c 3 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) - φ * D (aux_sym_246 c / c 3 ^ 8)) /
          (2 * (aux_sym_246 c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (aux_sym_246 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (aux_sym_68 D c 3 1 / p) ^ 2 -
          aux_sym_68 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (aux_sym_68 D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have h_step_21241 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have h_step_44809 : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_step_2627 : D (aux_sym_246 c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold aux_sym_246; rw [map_sub, h_step_21241, h_step_21241]
  have h_step_30293 : D (aux_sym_246 c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      aux_sym_246 c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [h_step_2627, h_step_21241]
    field_simp
  unfold aux_sym_2142 symbol lam
  rw [h_step_30293, h_step_44809]
  generalize δ' (aux_sym_246 c / c 3 ^ 8) = x1
  generalize δ (aux_sym_246 c / c 3 ^ 8) = aux_sym_9368
  generalize δ' (c 1 / c 3) = aux_sym_9616
  generalize δ (c 1 / c 3) = aux_sym_647
  have h_step_41068 : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold aux_sym_246 aux_sym_68
  field_simp
  ring

theorem of_derivation_lem_270 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c)
    (hnb : aux_sym_5 w c < aux_sym w c ^ 8) :
    w (aux_sym_2142 D δ' c - aux_sym_2142 D δ c) ^ 2 ≤ max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c) := by
  by_cases h_step_41701 : (2 : F) = 0
  · have e : ∀ d : F → F, aux_sym_2142 D d c = 0 := fun d => by simp [aux_sym_2142, h_step_41701]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have aux_sym_8036 := hs.ne
  have hbe : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨aux_sym_3145, h3⟩ := eq_of_valuation_derivation_lem_115 D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (aux_sym_68 D c q.1 q.2))
  have h_step_15199 : ∀ i j, w (aux_sym_68 D c i j) ≤ w (aux_sym_68 D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := aux_sym_68 D c q.1 q.2 with h_step_12248
  have h_step_45025 : w (aux_sym_68 D c 0 1) ≠ 0 := hw0 (hs.aux_sym_8187 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := h_step_15199 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact h_step_45025 this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) := by
    rcases le_total (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have h_step_16297 : w (aux_sym_68 D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at h_step_16297
    exact h_step_45025 h_step_16297
  have hem : aux_sym w c = w (c 1 / c 3) := by unfold aux_sym; rw [aux_sym_3145, max_self, map_div₀, h3]
  have h_step_28821 : aux_sym_5 w c = w (aux_sym_246 c / c 3 ^ 8) := by unfold aux_sym_5; rw [map_div₀, map_pow, h3]
  have h_step_46342 : aux_sym_2 D w c = w (p / c 3 ^ 2) := by unfold aux_sym_2; rw [hq, map_div₀, map_pow, h3]
  have h_step_12194 : aux_sym_6 D w c = w (r / c 3 ^ 2) := by unfold aux_sym_6; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with h_step_53407
  set B := aux_sym_246 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with h_step_18648
  have h_step_33405 : w 8 ≤ 1 := (lt_of_valuation_lem_19 w h2).le
  have hs1 : w (aux_sym_68 D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact h_step_15199 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (aux_sym_8036 3)), h3]; exact aux_sym_3161 w c 1
  have aux_sym_799 : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (aux_sym_68 D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, aux_sym_3145, div_self (hw0 (aux_sym_8036 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact h_step_16297)
      _ = 1 := one_mul 1
  have hG : aux_sym_246 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (aux_sym_8036 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have hu1 : w ((δ' (aux_sym_246 c / c 3 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) - φ * D (aux_sym_246 c / c 3 ^ 8)) /
      (2 * (aux_sym_246 c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_step_41701 hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_step_41701 hH)), map_mul]; exact hc _
  have hBs : w (B * (aux_sym_68 D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (aux_sym_68 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (aux_sym_68 D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 aux_sym_799) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (aux_sym_2142 D δ' c - aux_sym_2142 D δ c) ≤ max (w A) (w B) := by
    rw [of_derivation_lem_148 D δ δ' φ c p r aux_sym_8036 hbe h_step_41701 hp0 hr0, ← h_step_18648, ← h_step_53407]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have aux_sym_7472 : w (B * (aux_sym_68 D c 3 1 / p) ^ 2 -
          aux_sym_68 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (aux_sym_68 D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' h_step_33405 hu2) aux_sym_7472
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have h_step_16991 : aux_sym w c ≠ 0 := by rw [hem]; exact hw0 hH
  have h_step_53090 : aux_sym_5 w c ≠ 0 := by rw [h_step_28821]; exact hw0 hG
  have h_step_3163 : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 / (aux_sym w c ^ 4 * aux_sym w c ^ 8) ≤ aux_sym_7 D w c := by
    unfold aux_sym_7
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h_step_16991)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_53090) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * aux_sym w c ^ 8 ≤ 1 * aux_sym w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = aux_sym w c ^ 8 := one_mul _
  have h_step_22759 : w B ^ 2 = aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 / (aux_sym w c ^ 4 * aux_sym w c ^ 8) := by
    rw [h_step_46342, h_step_28821, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (aux_sym_246 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [h_step_18648]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have h_step_25880 : w A = aux_sym_6 D w c * aux_sym_2 D w c := by rw [h_step_12194, h_step_46342, h_step_53407, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, h_step_22759] at hsq
    exact le_trans hsq (le_trans h_step_3163 (le_max_right _ _))
  · rw [max_eq_left h, h_step_25880] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma le_of_valuation_lem_49 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma le_of_valuation_lem_211 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := le_of_valuation_lem_49 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma le_of_valuation_lem_101 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := le_of_valuation_lem_211 w δ hap h2 x (δ x) (by simp)
  have s2 := le_of_valuation_lem_211 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have aux_sym_7098 := le_of_valuation_lem_211 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have aux_sym_7858 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, aux_sym_7858] at aux_sym_7098
  exact aux_sym_7098

lemma lt_of_valuation_lem_174 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_step_21241 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have aux_sym_838 : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have aux_sym_2364 : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, aux_sym_838, one_mul]
  have aux_sym_7726 : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ aux_sym_2364
  have aux_sym_8279 : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, aux_sym_2364, aux_sym_7726, one_mul]
  rw [aux_sym_8279] at h_step_21241
  exact lt_irrefl _ h_step_21241

lemma le_of_valuation_derivation_lem_405 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_step_45589 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := lt_of_valuation_lem_174 w h2 A hA h_step_45589
  have aux_sym_5848 : w 2 ≤ 1 := h2.le
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' aux_sym_5848 aux_sym_5848
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have h_step_10293 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_step_6700 := hR A hA1
  have h_step_11574 := le_of_valuation_lem_101 w δ hap h2 h
  set G := A ^ 8 - 1 with h_step_15761
  have aux_sym_4939 : w G ≤ 1 := h_step_45589.le
  have h_step_32089 := le_of_valuation_lem_49 w δ hap (h ^ 8) G
  have aux_sym_769 := le_of_valuation_lem_49 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_step_15761, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have aux_sym_8433 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, aux_sym_8433]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = aux_sym_7858 at aux_sym_769
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_step_6700
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_step_11574
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at h_step_32089
  have r1 : w (4 * A ^ 7 * aux_sym_7858 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_step_10293, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w aux_sym_7858 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_step_18870 aux_sym_769
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' aux_sym_5848 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_step_6700 (max_le ?_ (max_le h_step_18870 aux_sym_4939))
      rw [map_mul]
      exact mul_le_one' aux_sym_5848 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have aux_sym_1252 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_step_41701 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' aux_sym_4939 h_step_11574
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := h_step_32089
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl aux_sym_4939)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have h_step_24145 : w (-(4 * A ^ 7 * aux_sym_7858 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) aux_sym_1252
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) h_step_24145
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem le_of_derivation_lem_76 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (aux_sym_9300 : AuxNs297)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c) (hem : aux_sym w c < 1)
    (hnb : aux_sym_5 w c < aux_sym w c ^ 8) :
    w (aux_sym_2142 D δ c) ^ 2 ≤ max (max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c)) ((aux_sym w c * aux_sym_2 D w c) ^ 4) := by
  have hn : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have hnp : 0 < aux_sym_4 w c := zero_lt_iff.mpr hn
  have h_step_41701 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h_step_54988 : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by
    have := hem; unfold aux_sym at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (aux_sym_246 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold aux_sym_5 aux_sym at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have aux_sym_3145 : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (aux_sym_246 c) = w (c 1) ^ 8 := by
        unfold aux_sym_246
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (aux_sym_246 c) = w (c 0) ^ 8 := by
        unfold aux_sym_246
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = aux_sym_4 w c := by
    apply le_antisymm (aux_sym_3161 w c 3)
    by_contra h_step_54981
    have hlt := not_le.mp h_step_54981
    have aux_sym_755 := eq_of_valuation_lem_266 w c
    have h2n : w (c 2) = aux_sym_4 w c := by
      apply le_antisymm (aux_sym_3161 w c 2)
      by_contra h2'
      have := max_lt h_step_54988 (max_lt (not_le.mp h2') hlt)
      rw [← aux_sym_755] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(aux_sym_246 c) := by unfold aux_sym_246; linear_combination hs.eq
    have aux_sym_6589 : w (c 3 ^ 8 - c 2 ^ 8) = aux_sym_4 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at aux_sym_6589
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < aux_sym_4 w c ^ 8 := pow_lt_pow_left₀ h_step_54988 zero_le (by norm_num)
    rw [aux_sym_6589] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, h_step_23650⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_step_34578 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [h_step_23650, mul_zero])
  obtain ⟨A, h_step_37854⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have h_step_16362 : w (c 1) = w (c 3) * w h := by rw [h_step_23650, map_mul]
  have h_step_7172 : aux_sym w c = w h := by
    unfold aux_sym; rw [aux_sym_3145, max_self, ← h3, h_step_16362, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := aux_sym_3145
      rw [h_step_37854, h_step_23650, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_step_34578)) e
  have h_step_8698 : A ^ 8 - 1 = aux_sym_246 c / (c 3 * h) ^ 8 := by
    unfold aux_sym_246; rw [h_step_37854, h_step_23650]; field_simp
  have h_step_41509 : A ^ 8 - 1 ≠ 0 := by
    rw [h_step_8698]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_step_34578))
    unfold aux_sym_246; exact sub_ne_zero.mpr hs.off.1
  have h_step_45589 : w (A ^ 8 - 1) < 1 := by
    rw [h_step_8698, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 h_step_34578)))), ← h_step_23650]
    rwa [aux_sym_3145, max_self] at hbe
  have h_step_20143 : aux_sym_2142 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : aux_sym_246 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold aux_sym_246; rw [h_step_37854, h_step_23650]; field_simp
    have hq : c 1 / c 3 = h := by rw [h_step_23650]; field_simp
    unfold aux_sym_2142 symbol lam aux_sym_68
    rw [hg, hq]
    unfold aux_sym_246
    rw [h_step_37854, h_step_23650, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have h_step_3470 := hr
  unfold aux_sym_644 at h_step_3470
  rw [if_pos hem] at h_step_3470
  have hmn := h_step_3470.2
  have hT : w (D h) ≤ aux_sym_2 D w c := by
    have e : aux_sym_68 D c 3 1 = c 3 ^ 2 * D h := by
      unfold aux_sym_68; rw [h_step_23650, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := aux_lem_31275 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (aux_sym_2 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_step_73 : w (D (h * A)) ≤ aux_sym_2 D w c := by
    have e : aux_sym_68 D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold aux_sym_68; rw [h_step_37854, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := aux_lem_31275 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (aux_sym_2 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * aux_sym_2 D w c := by
    have h_step_14144 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(aux_sym_3 D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold aux_sym_3
      rw [aux_eq_lem_2520]
      simp only [Function.comp_apply]
      unfold aux_sym_68
      rw [h_step_37854, h_step_23650, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (aux_sym_3 D δ c 2) ≤ w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
      have e : w (aux_sym_3 D δ c 2) = aux_sym_6281 D w δ c 2 * aux_sym_4 w c ^ 3 := by
        unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← h_step_7172]; exact mul_le_mul' le_rfl hmn.le
    have aux_sym_755 := le_of_valuation_lem_49 w δ hap (c 3) (h * A)
    have aux_sym_6595 := le_of_valuation_lem_49 w δ hap (c 3) h
    have aux_sym_5848 : w 2 ≤ 1 := h2.le
    have h_step_18870 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' aux_sym_5848 aux_sym_5848
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at aux_sym_755
    have h_step_12352 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
      rw [map_mul, map_mul, map_pow]
      have aux_sym_7472 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * aux_sym_2 D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' aux_sym_755 hT
        · rw [map_mul]; exact mul_le_mul' aux_sym_6595 h_step_73
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * aux_sym_2 D w c) :=
            mul_le_mul' (mul_le_mul' h_step_18870 le_rfl) (le_trans aux_sym_7472
              (mul_le_mul' (mul_le_mul' aux_sym_5848 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have aux_sym_3246 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
      rw [h_step_14144]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_step_12352
    rw [map_mul, map_pow] at aux_sym_3246
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp aux_sym_3246
  have hbound := le_of_valuation_derivation_lem_405 D w δ hap h2 h_step_41701 ((aux_sym_9300 K F w δ h2 hap).2) h A h_step_34578 hA h_step_45589
    (aux_sym_2 D w c) hT hY
  rw [← h_step_20143, ← h_step_7172] at hbound
  calc w (aux_sym_2142 D δ c) ^ 2 ≤ ((aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (aux_sym w c * aux_sym_2 D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma aux_le_lem_8163 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (aux_lt_lem_85 hy hx (not_le.mp h')))

lemma eq_of_valuation_derivation_lem_268 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : aux_sym_4 w c = aux_sym_4 w a) (hp : ∀ i j, w (aux_sym_68 D c i j) = w (aux_sym_68 D a (π i) (π j))) :
    aux_sym_2 D w c = aux_sym_2 D w a := by
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma eq_of_valuation_derivation_lem_169 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (aux_sym_68 D (fun k => u k * a (π k)) i j) = w (aux_sym_68 D a (π i) (π j)) := by
  have e : aux_sym_68 D (fun k => u k * a (π k)) i j = u i * u j * aux_sym_68 D a (π i) (π j) := by
    simp only [aux_sym_68, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma eq_of_valuation_derivation_lem_267 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  have h1 := aux_sym_992 w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ aux_sym_78 a ζ q = fun k => u k * a (π k) := by
    have aux_sym_9003 : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have aux_sym_6212 : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have aux_sym_7014 : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have aux_sym_619 : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, aux_sym_9003, aux_sym_6212, by
        funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, aux_sym_9003, aux_sym_6212, by
        funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, aux_sym_9003, aux_sym_6212, by
        funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, aux_sym_9003, aux_sym_6212, by
        funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, aux_sym_7014, aux_sym_619, by
        funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, aux_sym_7014, aux_sym_619, by
        funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  obtain ⟨u, π, hπ, hu, h_step_32482, hc⟩ := key
  refine eq_of_valuation_derivation_lem_268 w a _ π hπ (eq_of_valuation_lem_272 w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact eq_of_valuation_derivation_lem_169 w a u π hu h_step_32482 i j

lemma eq_of_derivation_lem_454 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * aux_sym_68 D b 2 3 = b 3 * b 1 ^ 7 * aux_sym_68 D b 0 1 + aux_sym_246 b * aux_sym_68 D b 0 3 ∧
    b 1 * b 3 ^ 7 * aux_sym_68 D b 2 3 = b 2 * b 0 ^ 7 * aux_sym_68 D b 0 1 + aux_sym_246 b * aux_sym_68 D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    linear_combination hd
  constructor
  · unfold aux_sym_68 aux_sym_246; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold aux_sym_68 aux_sym_246; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma le_of_valuation_derivation_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b)
    (he : aux_sym w b < 1) : aux_sym_6 D w b ≤ max (aux_sym_2030 D w b) (aux_sym w b * aux_sym_2 D w b) := by
  have hn : aux_sym_4 w b ≠ 0 := ne_zero_of_valuation_lem_12 w b hs.ne
  have aux_sym_1930 : 0 < aux_sym_4 w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (aux_sym_68 D b i j) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 2 := aux_lem_31275 w b hn
  have hpn : w (aux_sym_68 D b 0 1) = aux_sym_2030 D w b * aux_sym_4 w b ^ 2 := by
    unfold aux_sym_2030; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_step_5714 : aux_sym w b * aux_sym_4 w b = max (w (b 0)) (w (b 1)) := by
    unfold aux_sym; rw [div_mul_cancel₀ _ hn]
  have aux_sym_1982 : max (w (b 0)) (w (b 1)) < aux_sym_4 w b := by
    have := he; unfold aux_sym at this; rwa [div_lt_one₀ aux_sym_1930] at this
  have hbe : w (aux_sym_246 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (aux_sym_246 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := aux_sym_4 w b with h_step_53776
  set M := max (aux_sym_2030 D w b) (aux_sym w b * aux_sym_2 D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) aux_sym_1982
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) aux_sym_1982
  have h2 : w (b 2) = n := le_antisymm (aux_sym_3161 w b 2) (not_lt.mp fun h =>
    aux_sym_162 w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (aux_sym_3161 w b 3) (not_lt.mp fun h =>
    aux_sym_162 w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (aux_sym_68 D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_1982.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (aux_sym_68 D b 0 1)) (t ^ 8 * y) →
      y ≤ aux_sym_2 D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (aux_sym_68 D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (aux_sym_2 D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (aux_sym w b * n) * (aux_sym_2 D w b * n ^ 2) := by
          rw [h_step_5714, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((aux_sym w b * aux_sym_2 D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro h_step_51736
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, h_step_51736, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have aux_sym_9449 : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := eq_of_derivation_lem_454 (D := D) b hs.eq
  have h_step_9652 : w (aux_sym_68 D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ aux_sym_9449
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have aux_sym_8993 : t = w (b 0) := max_eq_left h
      apply key _ (w (aux_sym_68 D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (aux_sym_68 D b 2 3) = w (b 0 * b 2 ^ 7 * aux_sym_68 D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, aux_sym_8993]
        _ = w (b 3 * b 1 ^ 7 * aux_sym_68 D b 0 1 + aux_sym_246 b * aux_sym_68 D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * aux_sym_68 D b 0 1)) (w (aux_sym_246 b * aux_sym_68 D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have aux_sym_8993 : t = w (b 1) := max_eq_right h
      apply key _ (w (aux_sym_68 D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (aux_sym_68 D b 2 3) = w (b 1 * b 3 ^ 7 * aux_sym_68 D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, aux_sym_8993]
        _ = w (b 2 * b 0 ^ 7 * aux_sym_68 D b 0 1 + aux_sym_246 b * aux_sym_68 D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * aux_sym_68 D b 0 1)) (w (aux_sym_246 b * aux_sym_68 D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold aux_sym_6
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 h_step_9652

lemma le_of_valuation_lem_180 {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) : aux_sym_5 w b ≤ aux_sym w b ^ 8 := by
  unfold aux_sym_5 aux_sym
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (aux_sym_246 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma le_of_valuation_derivation_lem_233 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : aux_sym_4 w b ≠ 0) :
    aux_sym_7 D w b ≤ (aux_sym w b * aux_sym_2 D w b) ^ 4 := by
  unfold aux_sym_7
  set E := aux_sym w b
  set P := aux_sym_2 D w b
  set N := aux_sym_5 w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := le_of_valuation_lem_180 w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem eq_of_derivation_lem_516 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → aux_sym_49 2 w δ → aux_sym_9970 D c →
      aux_sym_644 D w δ c → aux_sym w c < 1 → aux_sym_5 w c < aux_sym w c ^ 8 →
      w (aux_sym_2142 D δ c) ^ 2 ≤ max (max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c)) ((aux_sym w c * aux_sym_2 D w c) ^ 4))
    (h_step_4308 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hp : ¬ aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  have hs : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have hn : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  have hnc : aux_sym_4 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ≠ 0 := ne_zero_of_valuation_lem_12 _ _ hs.ne
  have hxd : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) =
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) :=
    ((h_step_24630 K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ ha q).2 h_step_29834).1
  have h_step_44856 : ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 := ⟨q, h_step_4308⟩
  have hch : h_step_44856.choose = q := eq_of_valuation_lem_407 S.aux_sym_6643 a _ hζ ha.eq hn _ _ h_step_44856.choose_spec h_step_4308
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 a)
        (aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold aux_sym_5675; rw [dif_neg h_step_12408, dif_pos h_step_44856, hch]
  have h_step_24047 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 := aux_lt_lem_378 (by
    rw [eq_of_valuation_lem_215 _ _ H, map_one]; simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 h_step_4308)
  have h_step_47027 := h_step_29834
  unfold aux_sym_644 at h_step_47027
  rw [if_pos h_step_24047] at h_step_47027
  obtain ⟨r1, r2⟩ := h_step_47027
  set c := aux_sym_78 a (algebraMap K F z) q with h_step_47321
  set E := aux_sym S.aux_sym_6643 c with h_step_41183
  set P := aux_sym_2 D S.aux_sym_6643 c with h_step_45036
  have h_step_50670 : Z (E * P) := aux_lem_30670 (aux_lem_9581 _ aux_sym_5944 _) (aux_lem_12159 _ aux_sym_5944 _)
  have hP : aux_sym_2 D S.aux_sym_6643 a = P := (eq_of_valuation_derivation_lem_267 S.aux_sym_6643 a _ hζ hD q).symm
  have hpn : aux_sym_2030 D S.aux_sym_6643 c = E * P := by
    refine le_antisymm (aux_le_lem_8163 (aux_lem_5472 _ aux_sym_5944 _) h_step_50670 ?_) (not_lt.mp hp)
    have := aux_lem_5146 r1.le
    rwa [eq_of_valuation_lem_173 _ _ H, map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H, ← map_mul] at this
  have hm : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ≤ E * P := by
    have h_step_23904 : aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 ≤ E * P := by
      refine aux_le_lem_8163 (aux_lem_26225 _ aux_sym_5944 _ _ _) h_step_50670 ?_
      have := aux_lem_5146 r2.le
      rwa [eq_of_valuation_lem_421 _ _ H, map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H, ← map_mul] at this
    have := le_of_valuation_lem_37 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le h_step_23904 (mul_le_of_le_one_left zero_le (lt_of_valuation_lem_19 _ h2).le))
  have hN : aux_sym_6 D S.aux_sym_6643 c = E * P := by
    refine le_antisymm ?_ (hpn ▸ le_of_valuation_lem_172 _ _)
    have := le_of_valuation_derivation_lem_42 S.aux_sym_6643 c hs h_step_4308
    rwa [hpn, max_self] at this
  have aux_sym_4735 : E ≤ 1 := le_of_valuation_lem_471 _ _
  have h_step_11403 : E * P ≤ P := mul_le_of_le_one_left zero_le aux_sym_4735
  set T := (aux_sym_6 D S.aux_sym_6643 c * P) ^ 2 with hT
  have h_step_54353 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl h_step_11403
  have h_step_7333 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl h_step_11403) 2
  have hpos : aux_sym_7 D S.aux_sym_6643 c ≤ T := le_trans (le_of_valuation_derivation_lem_233 S.aux_sym_6643 c hnc) h_step_7333
  have hA : L (max ((aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) (aux_sym_7 D (S.w d) c)) = L T := by
    rw [aux_eq_lem_4190, map_pow, map_mul, eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_36 _ _ H, ← map_mul, ← map_pow,
      ← aux_eq_lem_4190, max_eq_left hpos]
  rw [hxd, h_step_54353]
  apply aux_eq_lem_9367
  unfold aux_sym_2658
  split_ifs with h_step_9380
  · have hb := hB (S.w d) (S.δ d) c h_step_38452 (S.ap d) hs h_step_29834 h_step_24047 h_step_9380
    have hb' : L (S.w d (aux_sym_2142 D (S.δ d) c) ^ 2) ≤ L T := by
      have := aux_lem_5146 hb
      have aux_sym_755 : L ((aux_sym (S.w d) c * aux_sym_2 D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H]
      rw [aux_eq_lem_4190, hA, aux_sym_755, ← aux_eq_lem_4190, max_eq_left h_step_7333] at this
      exact this
    rw [aux_eq_lem_4190, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma aux_ne_zero_lem_1153 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma eq_of_derivation_lem_413 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * aux_sym_68 D a 2 3 = a 1 ^ 7 * aux_sym_68 D a 3 1 - a 0 ^ 7 * aux_sym_68 D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h_step_21241 := aux_ne_zero_lem_1153 (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h_step_21241
    · exact h'
  unfold aux_sym_68
  linear_combination a 3 * hD - D (a 3) * ha

lemma lt_of_valuation_lem_193 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma le_of_valuation_lem_453 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma le_of_valuation_lem_459 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := le_of_valuation_lem_453 w δ hm h2 x (δ x) (by simp)
  have h3 := le_of_valuation_lem_453 w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := le_of_valuation_lem_453 w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma aux_le_lem_3722 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma aux_lt_lem_260 {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma lt_of_valuation_lem_37 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_4 w a ≠ 0) (hem : aux_sym w a < 1) :
    w (a 0) < aux_sym_4 w a ∧ w (a 1) < aux_sym_4 w a ∧ w (a 2) = aux_sym_4 w a ∧ w (a 3) = aux_sym_4 w a := by
  have aux_sym_3145 : max (w (a 0)) (w (a 1)) < aux_sym_4 w a := by
    unfold aux_sym at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) aux_sym_3145
  have h1 := lt_of_le_of_lt (le_max_right _ _) aux_sym_3145
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact aux_sym_162 w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (aux_sym_3161 w a 2) h)
  · by_contra h
    exact aux_sym_162 w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (aux_sym_3161 w a 3) h)

lemma eq_of_valuation_lem_342 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : aux_sym_5 w a < aux_sym w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold aux_sym_5 aux_sym
  rw [div_pow]
  congr 1
  unfold aux_sym_246
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma eq_of_valuation_derivation_lem_230 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (aux_sym_68 D a j i) = w (aux_sym_68 D a i j) := by
  rw [show aux_sym_68 D a j i = -aux_sym_68 D a i j by unfold aux_sym_68; ring, Valuation.map_neg]

lemma eq_of_valuation_derivation_lem_9 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_4 w a ≠ 0)
    (aux_sym_3145 : w (a 0) = w (a 1)) (hm : w (a 1) < aux_sym_4 w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = aux_sym_4 w a) (h3 : w (a 3) = aux_sym_4 w a)
    (hp : w (aux_sym_68 D a 0 1) * aux_sym_4 w a < w (a 1) * (aux_sym_2 D w a * aux_sym_4 w a ^ 2)) :
    w (aux_sym_68 D a 3 1) = aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
  set N := aux_sym_4 w a with hN
  set m := w (a 1) with h_step_20199
  set P := aux_sym_2 D w a * N ^ 2 with h_step_45036
  have h_step_16365 : 0 < N := zero_lt_iff.mpr hn
  have h_step_39703 : ∀ i j, w (aux_sym_68 D a i j) ≤ P := fun i j => aux_lem_31275 w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra aux_sym_8036
  have h_step_41408 : w (aux_sym_68 D a 3 1) < P := lt_of_le_of_ne (h_step_39703 3 1) aux_sym_8036
  have h_step_22122 : w (aux_sym_68 D a 1 3) < P := by rw [eq_of_valuation_derivation_lem_230]; exact h_step_41408
  have aux_sym_5877 : w (aux_sym_68 D a 0 1) < P := by
    refine aux_lt_lem_260 (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have h_step_38937 : w (aux_sym_68 D a 0 3) < P := by
    have e : a 1 * aux_sym_68 D a 0 3 = -(a 0 * aux_sym_68 D a 3 1 + a 3 * aux_sym_68 D a 1 0) := by unfold aux_sym_68; ring
    have hb : w (a 1 * aux_sym_68 D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, aux_sym_3145]; exact mul_lt_mul_of_pos_left h_step_41408 hm0
      · rw [map_mul, h3, eq_of_valuation_derivation_lem_230, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_step_49662 : w (aux_sym_68 D a 2 3) < P := by
    have e := eq_of_derivation_lem_413 D a ha
    have hb : w (a 2 ^ 7 * aux_sym_68 D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left h_step_41408 (pow_pos hm0 7)
      · rw [map_mul, map_pow, aux_sym_3145, eq_of_valuation_derivation_lem_230]
        exact mul_lt_mul_of_pos_left h_step_38937 (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (aux_sym_68 D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have h_step_29969 : w (aux_sym_68 D a 0 2) < P := by
    have e : a 3 * aux_sym_68 D a 0 2 = -(a 0 * aux_sym_68 D a 2 3 + a 2 * aux_sym_68 D a 3 0) := by unfold aux_sym_68; ring
    have hb : w (a 3 * aux_sym_68 D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, aux_sym_3145]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_step_49662 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, eq_of_valuation_derivation_lem_230]; exact mul_lt_mul_of_pos_left h_step_38937 h_step_16365
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_step_49911 : w (aux_sym_68 D a 1 2) < P := by
    have e : a 3 * aux_sym_68 D a 1 2 = -(a 1 * aux_sym_68 D a 2 3 + a 2 * aux_sym_68 D a 3 1) := by unfold aux_sym_68; ring
    have hb : w (a 3 * aux_sym_68 D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_step_49662 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left h_step_41408 h_step_16365
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have aux_sym_3246 : ∀ q : Fin 4 × Fin 4, w (aux_sym_68 D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [aux_sym_68]; exact hPp)
      | exact aux_sym_5877 | exact h_step_29969 | exact h_step_38937 | exact h_step_49911 | exact h_step_22122 | exact h_step_49662
      | (rw [eq_of_valuation_derivation_lem_230]; exact aux_sym_5877) | (rw [eq_of_valuation_derivation_lem_230]; exact h_step_29969)
      | (rw [eq_of_valuation_derivation_lem_230]; exact h_step_38937) | (rw [eq_of_valuation_derivation_lem_230]; exact h_step_49911)
      | (rw [eq_of_valuation_derivation_lem_230]; exact h_step_22122) | (rw [eq_of_valuation_derivation_lem_230]; exact h_step_49662)
  have hsup : aux_sym_2 D w a * N ^ 2 < P := by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => aux_sym_3246 q
  exact lt_irrefl _ hsup

lemma of_derivation_lem_122 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : aux_sym_246 a / a 3 ^ 8 = b ^ 8 * G) (h_step_41509 : G ≠ 0) (h_step_24062 : D b ≠ 0)
    (aux_sym_7039 : aux_sym_68 D a 3 1 = D b * a 3 ^ 2) (h_step_15702 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have h_step_41068 : aux_sym_246 a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold aux_sym_2142 lam symbol
  rw [hg, ← hb, h_step_41068, aux_sym_7039]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = aux_sym_4528 at h_step_24062 ⊢
  subst hb
  field_simp

lemma aux_ne_zero_lem_54 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma le_of_valuation_derivation_lem_83 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D a) (hem : aux_sym w a < 1)
    (hpn : aux_sym_2030 D w a < aux_sym w a * aux_sym_2 D w a) (hmn : aux_sym w a * aux_sym_2 D w a ≤ aux_sym_6281 D w δ a 2)
    (hnb : aux_sym_5 w a < aux_sym w a ^ 8) :
    (aux_sym w a * aux_sym_2 D w a) ^ 2 ≤ w (aux_sym_2142 D δ a) := by
  have hn : aux_sym_4 w a ≠ 0 := ne_zero_of_valuation_lem_12 w a hs.ne
  obtain ⟨-, h1l, hN2, aux_sym_4271⟩ := lt_of_valuation_lem_37 w a hs.eq hn hem
  have aux_sym_3145 := eq_of_valuation_lem_342 w a hnb
  have aux_sym_8036 : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 1))
  have h_step_41701 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (aux_ne_zero_lem_54 (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr h_step_41701
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, h_step_3918⟩ : ∃ N, N = aux_sym_4 w a := ⟨_, rfl⟩
  obtain ⟨m, h_step_23904⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← h_step_3918] at hn hN2 aux_sym_4271 h1l
  rw [← h_step_23904] at aux_sym_3145 hm0 h1l
  have h_step_16365 : 0 < N := zero_lt_iff.mpr hn
  have h_step_7172 : aux_sym w a = m / N := by unfold aux_sym; rw [aux_sym_3145, ← h_step_23904, max_self, h_step_3918]
  have aux_sym_7858 : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (aux_sym_68 D a 0 1) * N < m * (aux_sym_2 D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos h_step_16365 3)
    unfold aux_sym_2030 at this
    rw [h_step_7172, ← h_step_3918] at this
    calc w (aux_sym_68 D a 0 1) * N = w (aux_sym_68 D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [aux_sym_7858, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * aux_sym_2 D w a * N ^ 3 := this
      _ = m * (aux_sym_2 D w a * N ^ 2) := by
          rw [aux_sym_7858, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have h_step_19122 : w (aux_sym_68 D a 3 1) = aux_sym_2 D w a * N ^ 2 := by
    subst h_step_3918 h_step_23904; exact eq_of_valuation_derivation_lem_9 D w a hs.eq hn aux_sym_3145 h1l hm0 hN2 aux_sym_4271 hp
  obtain ⟨P, h_step_28935⟩ : ∃ P, P = aux_sym_2 D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← h_step_28935] at hp h_step_19122
  have h_step_20981 : aux_sym_2 D w a ≠ 0 := ne_zero_of_valuation_lem_24 w a hs
  have hPp : 0 < P := by
    rw [h_step_28935]; exact zero_lt_iff.mpr (mul_ne_zero h_step_20981 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (aux_sym_14 D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold aux_sym_6281 aux_sym_3 at this
    rw [h_step_7172, ← h_step_3918, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * aux_sym_2 D w a * N ^ 3 := by
          rw [h_step_28935, aux_sym_7858, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have h_step_4910 : w A = 1 := by rw [hA, Valuation.map_div, aux_sym_3145, ← h_step_23904, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← h_step_23904, aux_sym_4271]
  have h_step_13798 : aux_sym w a = w b := by rw [h_step_7172, hbw]
  have h_step_20824 : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have aux_sym_989 : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_step_20824; exact hm0.ne' h_step_20824.symm
  have hbe : aux_sym_246 a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold aux_sym_246; have := aux_sym_8036 1; field_simp
  have h_step_41509 : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold aux_sym_246 at this; exact sub_eq_zero.mp this
  have h_step_40205 : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos h_step_16365 8)
    unfold aux_sym_5 at this
    rw [h_step_7172, ← h_step_3918, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← h_step_23904] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have aux_sym_9466 : w (A ^ 4 - 1) < 1 := lt_of_valuation_lem_193 w h2 (A ^ 4) (by rw [← pow_mul]; exact h_step_40205)
  have hA2 : w (A ^ 2 - 1) < 1 := lt_of_valuation_lem_193 w h2 (A ^ 2) (by rw [← pow_mul]; exact aux_sym_9466)
  have hA1 : w (A - 1) < 1 := lt_of_valuation_lem_193 w h2 A hA2
  have hR := (aux_sym_9300 K F w δ h2 hap).2 A hA1
  have h_step_43066 : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ h_step_40205))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have h_step_46571 : D b = aux_sym_68 D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold aux_sym_68; simp only [smul_eq_mul]
    have := aux_sym_8036 3; field_simp
  have hDA : D A = aux_sym_68 D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold aux_sym_68; simp only [smul_eq_mul]
    have := aux_sym_8036 1; field_simp
  have h_step_19562 : w (D b) = aux_sym_2 D w a := by
    rw [h_step_46571, Valuation.map_div, map_pow, aux_sym_4271, h_step_19122, h_step_28935,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have h_step_24062 : D b ≠ 0 := fun h => h_step_20981 (by rw [← h_step_19562, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := aux_sym_8036 1; field_simp
    rwa [e, h_step_4910, one_mul, ← h_step_23904] at this
  have aux_sym_7719 : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := aux_sym_8036 3; field_simp
    rwa [e, aux_sym_4271, h_step_20824] at this
  have aux_sym_8671 : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * aux_sym_14 D a (δ ∘ a) 2) +
      (a 3 * aux_sym_68 D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * aux_sym_68 D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [aux_eq_lem_2520, h_step_46571, hDA]
    simp only [Function.comp_apply]
    have h1 := aux_sym_8036 1; have h3 := aux_sym_8036 3
    subst hA hb; unfold aux_sym_68; field_simp; ring
  have h_step_51364 : w (aux_sym_14 D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have aux_sym_5944 : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (aux_sym_14 D a (δ ∘ a) 2) := by
    have h := congrArg w aux_sym_8671
    rw [map_mul, map_mul, map_pow, map_pow, aux_sym_4271, ← h_step_23904] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← h_step_23904]
    rw [Valuation.map_neg, map_mul, ← h_step_23904]
    have hE : m * P * (w 2 * m) < m * w (aux_sym_14 D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (aux_sym_14 D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (aux_sym_14 D a (δ ∘ a) 2)) := by rw [aux_sym_1230]; ac_rfl
        _ < m * w (aux_sym_14 D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr h_step_51364)) (lt_of_valuation_lem_19 w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, aux_sym_4271, eq_of_valuation_derivation_lem_230 D w a 0 1]
      calc N * w (aux_sym_68 D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (aux_sym_68 D a 0 1) * (w 2 * m) := mul_le_mul_right aux_sym_7719 _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← h_step_23904, h_step_19122]
      exact mul_le_mul_right he _

  have h_step_30293 : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_step_34964 : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have h_step_15702 : (2 : F) ≠ 0 := aux_ne_zero_lem_54 (K := K)
    rw [h_step_30293]; field_simp; ring
  have hk : w 2 * aux_sym_2 D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine aux_le_lem_3722 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * aux_sym_2 D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [h_step_28935, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (aux_sym_14 D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [aux_sym_5944, aux_sym_1230]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have h_step_49964 : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, h_step_4910, one_pow, mul_one, h_step_19562,
      le_div_iff₀ (zero_lt_iff.mpr h_step_20981)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [h_step_34964, Valuation.map_add_eq_of_lt_left]
    · exact h_step_49964
    · refine lt_of_lt_of_le ?_ h_step_49964
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt aux_sym_9466 h_step_43066))
  have h_step_38512 := le_of_valuation_lem_459 w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have h_step_5815 : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_step_16250 : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [h_step_5815]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [h_step_16250, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr aux_sym_989) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx h_step_40205 :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right h_step_38512 _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : aux_sym_246 a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := aux_sym_8036 3; field_simp
  have h_step_26354 := of_derivation_lem_122 D δ a b (A ^ 8 - 1) hb (aux_sym_8036 1) (aux_sym_8036 3) hg h_step_41509 h_step_24062
    (by rw [h_step_46571]; have := aux_sym_8036 3; field_simp) (aux_ne_zero_lem_54 (K := K))
  have hw := congrArg w h_step_26354
  simp only [map_mul, map_pow] at hw
  rw [aux_sym_4271, h_step_19562, ← h_step_23904] at hw
  rw [h_step_13798]
  refine aux_le_lem_3722 (mul_ne_zero h_step_41701 (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * aux_sym_2 D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * aux_sym_2 D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← h_step_20824, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma le_of_valuation_derivation_lem_86 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : aux_sym_9970 D a)
    (hem : aux_sym w a < 1) : aux_sym_6 D w a ≤ max (aux_sym_2030 D w a) (aux_sym w a ^ 7 * aux_sym_2 D w a) := by
  have hn := ne_zero_of_valuation_lem_12 w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := lt_of_valuation_lem_37 w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ aux_sym w a * aux_sym_4 w a := by
    intro i hi; unfold aux_sym; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (aux_sym_68 D a 2 3) ≤ aux_sym w a ^ 7 * aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
    have e := eq_of_derivation_lem_413 D a hs.eq
    have hb : w (a 2 ^ 7 * aux_sym_68 D a 2 3) ≤ (aux_sym w a * aux_sym_4 w a) ^ 7 * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (aux_lem_31275 w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply aux_le_lem_3722 (pow_ne_zero 7 hn)
    calc w (aux_sym_68 D a 2 3) * aux_sym_4 w a ^ 7 = aux_sym_4 w a ^ 7 * w (aux_sym_68 D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold aux_sym_6 aux_sym_2030
  exact aux_le_lem_2428 (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma le_of_valuation_lem_3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_5 w a ≤ aux_sym w a ^ 8 := by
  unfold aux_sym_5 aux_sym; rw [div_pow]
  apply aux_le_lem_7957
  unfold aux_sym_246
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma le_of_valuation_derivation_lem_133 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_7 D w a ≤ (aux_sym w a * aux_sym_2 D w a) ^ 4 := by
  have hnb := le_of_valuation_lem_3 w a
  unfold aux_sym_7
  by_cases hY : aux_sym w a ^ 4 * max (aux_sym_5 w a) (w 4 * aux_sym w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc aux_sym_2 D w a ^ 4 * aux_sym_5 w a ^ 2
      ≤ aux_sym_2 D w a ^ 4 * (aux_sym w a ^ 8 * max (aux_sym_5 w a) (w 4 * aux_sym w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (aux_sym w a * aux_sym_2 D w a) ^ 4 * (aux_sym w a ^ 4 * max (aux_sym_5 w a) (w 4 * aux_sym w a ^ 8)) := by
        rw [mul_pow, show aux_sym w a ^ 8 = aux_sym w a ^ 4 * aux_sym w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma eq_of_valuation_derivation_lem_214 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : aux_sym w a ≠ 0)
    (ht : aux_sym_5 w a = aux_sym w a ^ 8) : aux_sym_7 D w a = (aux_sym w a * aux_sym_2 D w a) ^ 4 := by
  unfold aux_sym_7
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (aux_sym w a ^ 4), mul_assoc, ← pow_add]

lemma aux_eq_lem_3896 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, aux_sym_78 a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

lemma eq_of_valuation_derivation_lem_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := aux_eq_lem_3896 a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact aux_sym_992 w ζ hζ
  have h_step_32482 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D (aux_sym_78 a ζ q) i j) = w (aux_sym_68 D a (π i) (π j)) := by
    intro i j
    have e : aux_sym_68 D (aux_sym_78 a ζ q) i j = u i * u j * aux_sym_68 D a (π i) (π j) := by
      unfold aux_sym_68; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, h_step_32482 i, h_step_32482 j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold aux_sym_2; rw [eq_of_valuation_lem_272 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [aux_sym_7039]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (aux_sym_68 D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (aux_sym_68 D a r.1 r.2) = w (aux_sym_68 D (aux_sym_78 a ζ q) i j) := by rw [aux_sym_7039, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_78 a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma aux_le_lem_3285 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (aux_lt_lem_85 hy hx (not_le.mp h')))

lemma of_valuation_lem_39 {F : Type} [Field F] (aux_sym_6643 w' : Valuation F Γ) (aux_sym_5944 : ∀ g, Z (aux_sym_6643 g))
    (H : ∀ g, L (w' g) = L (aux_sym_6643 g)) (δ : F → F) (hap : aux_sym_49 2 w' δ) : aux_sym_49 2 aux_sym_6643 δ where
  add g h := aux_le_lem_3285 (aux_sym_5944 _) (aux_lem_30670 (aux_sym_5944 _) (aux_lem_22288 (aux_sym_5944 _) (aux_sym_5944 _))) (by
    have := aux_lem_5146 (hap.add g h); simp only [map_mul, aux_eq_lem_4190, H] at this
    simpa only [map_mul, aux_eq_lem_4190] using this)
  mul g h := aux_le_lem_3285 (aux_sym_5944 _) (aux_lem_30670 (aux_sym_5944 _) (aux_lem_30670 (aux_sym_5944 _) (aux_sym_5944 _))) (by
    have := aux_lem_5146 (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := aux_le_lem_3285 (aux_sym_5944 _) (aux_lem_30670 (aux_sym_5944 _) (aux_sym_5944 _)) (by
    have := aux_lem_5146 hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem eq_of_derivation_lem_797 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → aux_sym_49 2 w δ → aux_sym_9970 D c →
      aux_sym_644 D w δ c → aux_sym w c < 1 → aux_sym_5 w c < aux_sym w c ^ 8 →
      w (aux_sym_2142 D δ c) ^ 2 ≤ max (max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c)) ((aux_sym w c * aux_sym_2 D w c) ^ 4))
    (h_step_4308 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (hp : aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, h_step_2941⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← h_step_2941] at h_step_12408 h_step_29834 h_step_4308 hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [h_step_2941, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [h_step_2941]; exact D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a ζ q) := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a ζ h2 S.aux_sym_1668 hζ ha q).1
  have hxd : aux_sym_5675 D (S.w d) (S.δ d) a ζ = aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ q) :=
    ((h_step_24630 K F D (S.w d) (S.δ d) a ζ h_step_38452 (S.ap d) hζ ha q).2 h_step_29834).1
  have h_step_44856 : ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a ζ q') < 1 := ⟨q, h_step_4308⟩
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ =
      max (aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a ζ q) * aux_sym_2 D S.aux_sym_6643 a) (aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ q) 2 ^ 2) ^ 2 := by
    unfold aux_sym_5675
    rw [dif_neg h_step_12408, dif_pos h_step_44856,
      eq_of_valuation_lem_407 S.aux_sym_6643 a ζ hζ ha.eq (ne_zero_of_valuation_lem_12 _ a ha.ne) _ _ h_step_44856.choose_spec h_step_4308]
  have h_step_45658 : ¬ aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ q) := fun h => h_step_12408 ⟨q, h⟩
  rw [hxd, hx0, ← eq_of_valuation_derivation_lem_116 D S.aux_sym_6643 a ζ hζ hD q]
  generalize aux_sym_78 a ζ q = c at aux_sym_9897 h_step_29834 h_step_4308 hp h_step_45658 ⊢
  have aux_sym_1930 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_zero_of_valuation_lem_12 _ c aux_sym_9897.ne
  have h_step_7327 : aux_sym (S.w d) c < 1 := aux_lt_lem_378 (by
    rw [eq_of_valuation_lem_215 _ _ H, map_one]; simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 h_step_4308)
  have h_step_16991 : aux_sym S.aux_sym_6643 c ≠ 0 := by
    unfold aux_sym
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) aux_sym_1930
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_9897.ne 0))
  have h_step_20981 : aux_sym_2 D S.aux_sym_6643 c ≠ 0 := ne_zero_of_valuation_lem_24 _ c aux_sym_9897
  have hee : 0 < aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := zero_lt_iff.mpr (mul_ne_zero h_step_16991 h_step_20981)
  have h_step_21241 := lt_of_valuation_lem_19 S.aux_sym_6643 h2
  have hmn0 : aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 := by
    have := h_step_45658; unfold aux_sym_644 at this; rw [if_pos h_step_4308, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := le_of_valuation_lem_37 S.aux_sym_6643 S.δ0 (S.δ d) φ hc c aux_sym_1930
  have e2 := le_of_valuation_lem_37 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' c aux_sym_1930
  rw [max_eq_left hp.le] at e1 e2
  have h_step_42781 : aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
    have hr := h_step_29834; unfold aux_sym_644 at hr; rw [if_pos h_step_7327] at hr
    apply aux_le_lem_3285 (aux_lem_26225 _ aux_sym_5944 _ _ _) (aux_lem_30670 (aux_lem_9581 _ aux_sym_5944 _) (aux_lem_12159 _ aux_sym_5944 _))
    have := aux_lem_5146 hr.2.le
    rwa [eq_of_valuation_lem_421 _ _ H, map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H, ← map_mul] at this
  have h_step_30320 : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 = aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c :=
    le_antisymm (le_trans e2 (max_le h_step_42781 (mul_le_of_le_one_left zero_le h_step_21241.le))) hmn0
  have hmn' : aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee h_step_21241)) (lt_irrefl _)
  rw [h_step_30320]
  apply aux_eq_lem_9367
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.aux_sym_6643 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := le_of_valuation_derivation_lem_86 D S.aux_sym_6643 c aux_sym_9897 h_step_4308
  have hpos := le_of_valuation_derivation_lem_133 D S.aux_sym_6643 c
  have h_step_13827 : Z (aux_sym_7 D S.aux_sym_6643 c) :=
    aux_lem_32974 (aux_lem_30670 (aux_lem_16052 (aux_lem_12159 _ aux_sym_5944 _) 4) (aux_lem_16052 (aux_lem_3073 _ aux_sym_5944 _) 2))
      (aux_lem_30670 (aux_lem_16052 (aux_lem_9581 _ aux_sym_5944 _) 4) (aux_lem_22288 (aux_lem_3073 _ aux_sym_5944 _) (aux_lem_30670 (aux_sym_5944 4) (aux_lem_16052 (aux_lem_9581 _ aux_sym_5944 _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (aux_sym_2030 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ((aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have h_step_16054 : (aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc aux_sym S.aux_sym_6643 c ^ 7 * aux_sym_2 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c
          = aux_sym S.aux_sym_6643 c ^ 5 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 := by
            rw [mul_pow, show aux_sym S.aux_sym_6643 c ^ 7 = aux_sym S.aux_sym_6643 c ^ 5 * aux_sym S.aux_sym_6643 c ^ 2 by rw [← pow_add],
              sq (aux_sym_2 D S.aux_sym_6643 c)]
            simp only [mul_assoc]
        _ ≤ 1 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (le_of_valuation_lem_471 _ _)) _
        _ = _ := one_mul _
  have h_step_7123 : (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have h_step_35135 : (aux_sym_2030 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ≤ (aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (le_of_valuation_lem_172 _ _) _) 2
  have hX2 : X ^ 2 = max ((aux_sym_2030 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) ((aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have h_step_46272 : aux_sym_5 S.aux_sym_6643 c < aux_sym S.aux_sym_6643 c ^ 8 → aux_sym_5 (S.w d) c < aux_sym (S.w d) c ^ 8 := fun h =>
    aux_lt_lem_378 (by
      rw [eq_of_valuation_lem_481 _ _ H, map_pow, eq_of_valuation_lem_215 _ _ H, ← map_pow]
      exact aux_lt_lem_85 (aux_lem_3073 _ aux_sym_5944 _) (aux_lem_16052 (aux_lem_9581 _ aux_sym_5944 _) 8) h)
  have h_step_37595 : ¬ aux_sym_5 S.aux_sym_6643 c < aux_sym S.aux_sym_6643 c ^ 8 → aux_sym_7 D S.aux_sym_6643 c = (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4 :=
    fun h => eq_of_valuation_derivation_lem_214 D S.aux_sym_6643 c h4 h_step_16991
      (le_antisymm (le_of_valuation_lem_3 _ _) (not_lt.mp h))
  unfold aux_sym_2658
  by_cases h_step_9380 : aux_sym_5 (S.w d) c < aux_sym (S.w d) c ^ 8
  · rw [if_pos h_step_9380]
    have hL : L (max (max ((aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) (aux_sym_7 D (S.w d) c))
        (S.w d (aux_sym_2142 D (S.δ d) c) ^ 2)) = L (max (max ((aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2)
          (aux_sym_7 D S.aux_sym_6643 c)) (S.aux_sym_6643 (aux_sym_2142 D (S.δ d) c) ^ 2)) := by
      simp only [aux_eq_lem_4190, map_pow, map_mul, eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_36 _ _ H, H]
    rw [hL]
    congr 1
    have aux_sym_10764 : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) c) ^ 2 ≤
        max (max ((aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) (aux_sym_7 D S.aux_sym_6643 c))
          ((aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c h_step_38452 (S.ap d) aux_sym_9897 h_step_29834 h_step_7327 h_step_9380
      apply aux_le_lem_3285 (aux_lem_16052 (aux_sym_5944 _) 2) (aux_lem_22288 (aux_lem_22288 (aux_lem_16052 (aux_lem_30670 (aux_lem_27709 _ aux_sym_5944 _)
        (aux_lem_12159 _ aux_sym_5944 _)) 2) h_step_13827) (aux_lem_16052 (aux_lem_30670 (aux_lem_9581 _ aux_sym_5944 _) (aux_lem_12159 _ aux_sym_5944 _)) 4))
      have := aux_lem_5146 hb
      simp only [aux_eq_lem_4190, map_pow, map_mul, eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_36 _ _ H, eq_of_valuation_lem_215 _ _ H,
        H] at this
      simpa only [aux_eq_lem_4190, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le h_step_16054 (hpos.trans h_step_7123))
        (aux_sym_10764.trans (max_le (max_le h_step_16054 (hpos.trans h_step_7123)) h_step_7123))
    · rw [hX2]
      refine max_le (h_step_35135.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases h_step_53090 : aux_sym_5 S.aux_sym_6643 c < aux_sym S.aux_sym_6643 c ^ 8
      · have aux_sym_8976 := le_of_valuation_derivation_lem_83 D S.aux_sym_6643 (S.δ d) c aux_sym_9300 h2
          (of_valuation_lem_39 S.aux_sym_6643 (S.w d) aux_sym_5944 H (S.δ d) (S.ap d)) aux_sym_9897 h_step_4308 hp hmn' h_step_53090
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le aux_sym_8976 2
      · rw [← h_step_37595 h_step_53090]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg h_step_9380]
    have h_step_53090 : ¬ aux_sym_5 S.aux_sym_6643 c < aux_sym S.aux_sym_6643 c ^ 8 := fun h => h_step_9380 (h_step_46272 h)
    have hL : L (max (max ((aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) (aux_sym_7 D (S.w d) c)) 0) =
        L (max (max ((aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) (aux_sym_7 D S.aux_sym_6643 c)) 0) := by
      simp only [aux_eq_lem_4190, map_pow, map_mul, eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_36 _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, h_step_37595 h_step_53090]
    refine le_antisymm (max_le h_step_16054 h_step_7123) ?_
    rw [hX2]
    exact max_le (h_step_35135.trans (le_max_left _ _)) (le_max_right _ _)


lemma eq_of_valuation_derivation_lem_77 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    aux_sym_2 D w (fun i => s i * a (π i)) = aux_sym_2 D w a := by
  have hnA : aux_sym_4 w (fun i => s i * a (π i)) = aux_sym_4 w a := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D (fun i => s i * a (π i)) i j) = w (aux_sym_68 D a (π i) (π j)) := by
    intro i j
    have e : aux_sym_68 D (fun i => s i * a (π i)) i j = s i * s j * aux_sym_68 D a (π i) (π j) := by
      simp only [aux_sym_68, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold aux_sym_2
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [aux_sym_7039]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (aux_sym_68 D a q.1 q.2) = w (aux_sym_68 D (fun i => s i * a (π i)) i j) := by rw [aux_sym_7039, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma eq_zero_of_valuation_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ aux_sym_78 a ζ q = fun i => s i * a (π i) := by
  have h1 := aux_sym_992 w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have aux_sym_1538 : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, aux_sym_1538, by
      funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, aux_sym_1538, by
      funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, aux_sym_1538, by
      funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, aux_sym_1538, by
      funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

lemma eq_of_valuation_derivation_lem_162 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := eq_zero_of_valuation_derivation_lem_27 (D := D) w a ζ hζ hD q
  rw [e]; exact eq_of_valuation_derivation_lem_77 w a s π hπ hs hDs

lemma le_of_valuation_lem_381 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := aux_sym_992 w ζ hζ
  have aux_sym_1264 := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at aux_sym_1264 hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have aux_sym_10179 : w (δ (-1)) ≤ w 2 := by
    have := aux_sym_1264 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have h_step_21241 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le aux_sym_10179 (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, aux_sym_1230] at h_step_21241
  by_cases h_step_41701 : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h_step_41701, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self h_step_41701, le_div_iff₀ (zero_lt_iff.mpr h_step_41701)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := h_step_21241

lemma le_of_valuation_lem_263 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := aux_sym_992 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (le_of_valuation_lem_381 w δ hap ζ hζ)

lemma aux_sym_4981 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_425 ζ 1 a) k = aux_sym_3 D δ a (![0, 2, 1, 3] k) ∨
      aux_sym_3 D δ (aux_sym_425 ζ 1 a) k = -aux_sym_3 D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]; ring
  · left; simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]
  · left; simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]
  · right; simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]; ring

lemma eq_of_derivation_lem_662 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * aux_sym_3 D δ a (![0, 3, 2, 1] k) +
      4 * aux_sym_14 D (aux_sym_425 ζ 2 a) (fun j => δ (aux_sym_425 ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma le_of_valuation_derivation_lem_272 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : aux_sym_4 w a ≠ 0) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_425 ζ 2 a)) (aux_sym_2 D w a) := by
  have h1 := aux_sym_992 w ζ hζ
  have hch : aux_sym_425 ζ 2 a = aux_sym_78 a ζ (2, false) := by simp [aux_sym_78, aux_sym_389]
  have hnc : aux_sym_4 w (aux_sym_425 ζ 2 a) = aux_sym_4 w a := by rw [hch]; exact eq_of_valuation_lem_272 w a ζ hζ _
  have hep : aux_sym_2 D w (aux_sym_425 ζ 2 a) = aux_sym_2 D w a := by rw [hch]; exact eq_of_valuation_derivation_lem_162 w a ζ hζ hD _
  have h_step_53348 : aux_sym_4 w (aux_sym_425 ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (aux_sym_425 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ aux_sym_4 w a := by
    intro j
    fin_cases j
    · simp [aux_sym_425]
    · simp only [aux_sym_425]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (le_of_valuation_lem_263 w δ h2 hap ζ hζ _) (aux_sym_3161 w a 3)
    · simp [aux_sym_425]
    · simp only [aux_sym_425]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (le_of_valuation_lem_263 w δ h2 hap ζ hζ _) (aux_sym_3161 w a 1)
  have hM : ∀ k, w (4 * aux_sym_14 D (aux_sym_425 ζ 2 a) (fun j => δ (aux_sym_425 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
    intro k
    set E := fun j => δ (aux_sym_425 ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * aux_sym_68 D (aux_sym_425 ζ 2 a) i l) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ aux_sym_4 w a * (aux_sym_2 D w (aux_sym_425 ζ 2 a) * aux_sym_4 w (aux_sym_425 ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (aux_lem_31275 w _ h_step_53348 i l)
        _ = aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [aux_lem_2230]
    have e : 4 * (E (k.succAbove 0) * aux_sym_68 D (aux_sym_425 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * aux_sym_68 D (aux_sym_425 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * aux_sym_68 D (aux_sym_425 ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * aux_sym_68 D (aux_sym_425 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * aux_sym_68 D (aux_sym_425 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * aux_sym_68 D (aux_sym_425 ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, aux_sym_6281 D w δ a (![0, 3, 2, 1] k) ≤ max (aux_sym_6281 D w δ (aux_sym_425 ζ 2 a) k) (aux_sym_2 D w a) := by
    intro k
    unfold aux_sym_6281
    rw [hnc]
    apply aux_le_lem_2428 (pow_ne_zero 3 hn)
    have e := eq_of_derivation_lem_662 (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * aux_sym_3 D δ a (![0, 3, 2, 1] k) =
        aux_sym_3 D δ (aux_sym_425 ζ 2 a) k - 4 * aux_sym_14 D (aux_sym_425 ζ 2 a) (fun j => δ (aux_sym_425 ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (aux_sym_3 D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * aux_sym_3 D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (le_of_valuation_lem_65 w δ _ _) le_rfl)

lemma le_of_valuation_derivation_lem_357 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : aux_sym_4 w a ≠ 0) (q : Fin 3 × Bool) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_78 a ζ q)) (aux_sym_2 D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : aux_sym_9735 D w δ (aux_sym_78 a ζ (i, s)) = aux_sym_9735 D w δ (aux_sym_425 ζ i a) := by
    cases s
    · simp [aux_sym_78, aux_sym_389]
    · simp only [aux_sym_78, aux_sym_389, if_true]; exact eq_of_valuation_lem_466 w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [aux_sym_425]))
  · change aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_425 ζ 1 a)) (aux_sym_2 D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : aux_sym_4 w (aux_sym_425 ζ 1 a) = aux_sym_4 w a := by
      have : aux_sym_425 ζ 1 a = aux_sym_78 a ζ (1, false) := by simp [aux_sym_78, aux_sym_389]
      rw [this]; exact eq_of_valuation_lem_272 w a ζ hζ _
    have hk : ∀ k, aux_sym_6281 D w δ (aux_sym_425 ζ 1 a) k = aux_sym_6281 D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold aux_sym_6281
      rw [hnc]
      rcases aux_sym_4981 (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold aux_sym_9735
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact le_of_valuation_lem_65 w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact le_of_valuation_lem_65 w δ _ _
  · exact le_of_valuation_derivation_lem_272 w δ h2 hap a ζ hζ hD hn

lemma of_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * aux_sym_14 D c e 2 + c 2 ^ 7 * aux_sym_14 D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * aux_sym_68 D c 1 3 ∧
      c 1 ^ 7 * aux_sym_14 D c e 2 + c 2 ^ 7 * aux_sym_14 D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * aux_sym_68 D c 0 3 ∧
      c 3 ^ 7 * aux_sym_14 D c e 2 - c 2 ^ 7 * aux_sym_14 D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * aux_sym_68 D c 0 1 := by
  simp only [aux_sym_14, Matrix.det_fin_three, aux_sym_68]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma le_of_valuation_lem_400 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ aux_sym_4 w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (aux_sym_3161 w c i) n

lemma lt_of_valuation_lem_66 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : aux_sym_4 w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < aux_sym_4 w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < aux_sym_4 w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ aux_sym_4 w c ^ 4 :=
    Valuation.map_sub_le _ (le_of_valuation_lem_400 w c i 4) (le_of_valuation_lem_400 w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < aux_sym_4 w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * aux_sym_4 w c ^ 4 := mul_le_mul_right (le_of_valuation_lem_400 w c j 4) _
      _ < 1 * aux_sym_4 w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = aux_sym_4 w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma le_of_valuation_lem_220 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : aux_sym_4 w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ aux_sym_4 w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < aux_sym_4 w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (aux_sym_9300 K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set aux_sym_448 := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : aux_sym_448 ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + aux_sym_448 * c 3 ^ 4 := by
    simp only [aux_sym_448]; linear_combination (-1 / 2 : F) * hc
  have hS : aux_sym_448 = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [aux_sym_448]; ring
  have h_step_21241 : 0 < aux_sym_4 w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + aux_sym_448 ^ 2 / 2) < aux_sym_4 w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 h_step_21241) (one_mul _))
  have hT : w T ≤ max (w (T + aux_sym_448 ^ 2 / 2)) (w (aux_sym_448 ^ 2 / 2)) := by
    calc w T = w ((T + aux_sym_448 ^ 2 / 2) - aux_sym_448 ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have aux_sym_2364 : ∀ i, w (c i ^ 4) ≤ aux_sym_4 w c ^ 4 := fun i => le_of_valuation_lem_400 w c i 4
  have h_step_27999 : aux_sym_4 w c ^ 8 = aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ aux_sym_4 w c ^ 4 → w y ≤ aux_sym_4 w c ^ 4 →
      w (x * y + aux_sym_448 * c 3 ^ 4) ≤ max (w x) (w aux_sym_448) * aux_sym_4 w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (aux_sym_2364 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ aux_sym_4 w c ^ 4 := Valuation.map_sub_le _ (aux_sym_2364 0) (aux_sym_2364 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ aux_sym_4 w c ^ 4 := Valuation.map_sub_le _ (aux_sym_2364 0) (aux_sym_2364 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ aux_sym_4 w c ^ 4 := Valuation.map_sub_le _ (aux_sym_2364 2) (aux_sym_2364 3)
  have aux_sym_2784 : w aux_sym_448 ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, h_step_27999]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans aux_sym_2784 (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := lt_of_valuation_lem_66 w h2 c hn 0 1 hb
    have aux_sym_1247 := lt_of_valuation_lem_66 w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, h_step_27999]
    have h4 : 0 < aux_sym_4 w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt aux_sym_2784 (max_lt l1 aux_sym_1247))) h4)

lemma le_of_valuation_lem_378 {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma le_of_valuation_derivation_lem_105 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_514 : w (c 2) = aux_sym_4 w c)
    (hlt : aux_sym_2 D w c < aux_sym_9735 D w δ c ∨ (aux_sym_5 w c < 1 ∧ aux_sym_2 D w c ≤ aux_sym_9735 D w δ c)) :
    aux_sym_9735 D w δ c ≤ aux_sym_6281 D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have aux_sym_8118 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have aux_sym_3777 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    linear_combination e
  have hI := of_derivation_lem_45 (D := D) c (δ ∘ c) aux_sym_8118 aux_sym_3777
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with h_step_53689
  have hF := le_of_valuation_lem_220 (K := K) aux_sym_9300 w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * aux_sym_3 D δ c 2 + c 2 ^ 7 * aux_sym_3 D δ c 0 = T * aux_sym_68 D c 1 3 := by
    simp only [aux_sym_3, h_step_53689]; linear_combination 4 * hI.1
  have aux_sym_7635 : c 1 ^ 7 * aux_sym_3 D δ c 2 + c 2 ^ 7 * aux_sym_3 D δ c 1 = T * aux_sym_68 D c 0 3 := by
    simp only [aux_sym_3, h_step_53689]; linear_combination 4 * hI.2.1
  have aux_sym_5959 : c 3 ^ 7 * aux_sym_3 D δ c 2 - c 2 ^ 7 * aux_sym_3 D δ c 3 = T * aux_sym_68 D c 0 1 := by
    simp only [aux_sym_3, h_step_53689]; linear_combination 4 * hI.2.2
  obtain ⟨aux_sym_5270, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (aux_sym_6281 D w δ c)
  have hjm : aux_sym_9735 D w δ c = aux_sym_6281 D w δ c aux_sym_5270 := hk
  by_contra h_step_28252
  rw [not_le] at h_step_28252
  have h3 : 0 < aux_sym_4 w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < aux_sym_4 w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h_step_42554 : 0 < aux_sym_4 w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (aux_sym_3 D δ c k) = aux_sym_6281 D w δ c k * aux_sym_4 w c ^ 3 := fun k => by
    unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_step_28593 : ∀ x : Γ, aux_sym_4 w c ^ 7 * (x * aux_sym_4 w c ^ 3) = x * aux_sym_4 w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have h_step_39791 : ∀ x : Γ, aux_sym_4 w c ^ 8 * (x * aux_sym_4 w c ^ 2) = x * aux_sym_4 w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * aux_sym_68 D c i j) < aux_sym_9735 D w δ c * aux_sym_4 w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := aux_lem_31275 (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (aux_sym_68 D c i j) ≤ aux_sym_4 w c ^ 8 * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := mul_le_mul' hF.1 hp
        _ = aux_sym_2 D w c * aux_sym_4 w c ^ 10 := h_step_39791 _
        _ < aux_sym_9735 D w δ c * aux_sym_4 w c ^ 10 := mul_lt_mul_of_pos_right hA h_step_42554
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 w c ^ 8 := by
        unfold aux_sym_5 aux_sym_246 at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < aux_sym_2 D w c * aux_sym_4 w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (ne_zero_of_valuation_lem_24 w c hs) (pow_ne_zero _ hn))
      calc w T * w (aux_sym_68 D c i j) ≤ w T * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := mul_le_mul_right hp _
        _ < aux_sym_4 w c ^ 8 * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = aux_sym_2 D w c * aux_sym_4 w c ^ 10 := h_step_39791 _
        _ ≤ aux_sym_9735 D w δ c * aux_sym_4 w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * aux_sym_3 D δ c 2) < aux_sym_9735 D w δ c * aux_sym_4 w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (aux_sym_6281 D w δ c 2 * aux_sym_4 w c ^ 3)
        ≤ aux_sym_4 w c ^ 7 * (aux_sym_6281 D w δ c 2 * aux_sym_4 w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (aux_sym_3161 w c k) 7) _
      _ = aux_sym_6281 D w δ c 2 * aux_sym_4 w c ^ 10 := h_step_28593 _
      _ < aux_sym_9735 D w δ c * aux_sym_4 w c ^ 10 := mul_lt_mul_of_pos_right h_step_28252 h_step_42554
  have h_step_53533 : w (c 2 ^ 7 * aux_sym_3 D δ c aux_sym_5270) = aux_sym_9735 D w δ c * aux_sym_4 w c ^ 10 := by
    rw [map_mul, map_pow, aux_sym_514, hmi, ← hjm, h_step_28593]
  have fin : ∀ k i j, (c k ^ 7 * aux_sym_3 D δ c 2 + c 2 ^ 7 * aux_sym_3 D δ c aux_sym_5270 = T * aux_sym_68 D c i j ∨
      c k ^ 7 * aux_sym_3 D δ c 2 - c 2 ^ 7 * aux_sym_3 D δ c aux_sym_5270 = T * aux_sym_68 D c i j) → False := by
    intro k i j h
    have := le_of_valuation_lem_378 w _ _ _ h
    rw [h_step_53533] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases aux_sym_5270
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl aux_sym_7635)
  · exact absurd hjm (ne_of_gt h_step_28252)
  · exact fin 3 0 1 (Or.inr aux_sym_5959)

lemma aux_eq_lem_16348 {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (aux_lt_lem_85 hx hy h))
  · exact h

lemma le_of_valuation_derivation_lem_376 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : aux_sym_6 D w c ≤ aux_sym_2 D w c := by
  unfold aux_sym_6 aux_sym_2
  exact aux_le_lem_7957 (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma le_of_valuation_lem_405 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : aux_sym_4 w c ≠ 0) : aux_sym_5 w c ≤ 1 := by
  unfold aux_sym_5 aux_sym_246
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ aux_sym_4 w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (aux_sym_3161 w c 0) 8)
        (pow_le_pow_left₀ zero_le (aux_sym_3161 w c 1) 8)

def derivationAlgHomDef_14 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → aux_sym_9970 D a → AuxNs297 → Choice →
  (¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)) →
  aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) →
  aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = 1 → aux_sym S.aux_sym_6643 (aux_sym_648 (aux_sym_78 a (algebraMap K F z) q)) = 1 →
  aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 →
  aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 →
  aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) →
  aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) 2 = aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) →
  aux_sym_9735 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) = aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) →
  auxDef_903 (aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 4) ≤
    auxDef_903 (S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2)

theorem alg_hom_of_valuation_derivation_lem_4 (h_step_21980 : derivationAlgHomDef_14) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → aux_sym_49 2 w δ → aux_sym_9970 D c →
      aux_sym_644 D w δ c → aux_sym w c < 1 → aux_sym_5 w c < aux_sym w c ^ 8 →
      w (aux_sym_2142 D δ c) ^ 2 ≤
        max (max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c)) ((aux_sym w c * aux_sym_2 D w c) ^ 4))
    (h_step_4308 : ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (h_step_24047 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) =
      aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := fun q =>
    (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have hna : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  have aux_sym_9022 : ∀ q', aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1 →
      aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q') < 1 := fun q' h =>
    aux_lt_lem_378 (by rw [eq_of_valuation_lem_215 _ _ H, map_one]; simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 h)
  have h_step_44856 : ¬ ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := eq_of_valuation_lem_407 (S.w d) a _ hζ ha.eq (ne_zero_of_valuation_lem_12 _ a ha.ne) q' q (aux_sym_9022 q' h') h_step_24047
    subst e; exact h_step_4308 h'
  have hxd : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) =
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) :=
    (((h_step_24630 K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ ha) q).2 h_step_29834).1
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) =
      max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675; rw [dif_neg h_step_12408, dif_neg h_step_44856]
  have h_step_54425 : aux_sym S.aux_sym_6643 (aux_sym_648 (aux_sym_78 a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [aux_eq_lem_13094]; exact lt_of_le_of_ne (le_of_valuation_lem_471 _ _) hx
    have e := eq_of_valuation_lem_407 (S.w d) a _ hζ ha.eq (ne_zero_of_valuation_lem_12 _ a ha.ne) _ q (aux_sym_9022 _ hx') h_step_24047
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := aux_sym_78 a (algebraMap K F z) q with h_step_47321
  have h_step_48977 : aux_sym S.aux_sym_6643 (aux_sym_648 c) = 1 := h_step_54425
  have aux_sym_9897 : aux_sym_9970 D c := hs q
  have hnc : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_zero_of_valuation_lem_12 _ c aux_sym_9897.ne
  have h_step_19744 : aux_sym_4 (S.w d) c ≠ 0 := ne_zero_of_valuation_lem_12 _ c aux_sym_9897.ne
  have h_step_15944 : aux_sym S.aux_sym_6643 c = 1 := le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp h_step_4308)
  have h_step_33915 : ¬ (aux_sym_5 S.aux_sym_6643 c < 1 ∧ aux_sym_6 D S.aux_sym_6643 c < aux_sym_2 D S.aux_sym_6643 c ∧ aux_sym_9735 D S.aux_sym_6643 S.δ0 c < aux_sym_2 D S.aux_sym_6643 c) := by
    rintro ⟨r1, r2, aux_sym_1252⟩
    apply h_step_12408
    refine ⟨q, ?_⟩
    unfold aux_sym_644; rw [if_neg h_step_4308]; exact ⟨h_step_48977, r1, r2, aux_sym_1252⟩
  have h_step_47027 : aux_sym_6281 D (S.w d) (S.δ d) c 2 < aux_sym (S.w d) c * aux_sym_2 D (S.w d) c := by
    have := h_step_29834; unfold aux_sym_644 at this; rw [if_pos h_step_24047] at this; exact this.2
  have aux_sym_514 : S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c := by
    have hd : S.w d (c 2) = aux_sym_4 (S.w d) c := by
      have hlt := h_step_24047
      unfold aux_sym at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr h_step_19744), max_lt_iff] at hlt
      by_contra aux_sym_8036
      exact aux_sym_162 (S.w d) c aux_sym_9897.eq h_step_19744 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (aux_sym_3161 _ c 2) aux_sym_8036)
    apply aux_eq_lem_16348 (aux_sym_5944 _) (aux_lem_4718 _ aux_sym_5944 c) (aux_sym_3161 _ c 2)
    rw [← H, hd]; exact eq_of_valuation_lem_484 _ _ H c
  have h_step_45864 : ∀ w : Valuation F Γ, aux_sym_2 D w c = aux_sym_2 D w a := fun w =>
    eq_of_valuation_derivation_lem_162 w a _ hζ hD q
  have h_step_21241 := lt_of_valuation_lem_19 S.aux_sym_6643 h2
  have h_step_28261 : 0 < aux_sym_2 D S.aux_sym_6643 c := zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 _ c aux_sym_9897)
  have h_step_41736 : S.aux_sym_6643 8 * max (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) (aux_sym_2030 D S.aux_sym_6643 c) < aux_sym_2 D S.aux_sym_6643 c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (le_of_valuation_lem_471 _ _))
      (le_trans (le_of_valuation_lem_172 _ c) (le_of_valuation_derivation_lem_376 _ c))) _) (mul_lt_of_lt_one_left h_step_28261 h_step_21241)
  have hmn : ∀ x, x ≤ aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 → aux_sym_2 D S.aux_sym_6643 c ≤ x → x ≤ aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 := by
    intro x hx hex
    have e := le_of_valuation_lem_37 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) h_step_41736) (lt_irrefl _)
  have h_step_32079 : L (aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2) ≤ L (aux_sym_2 D S.aux_sym_6643 c) := by
    rw [← eq_of_valuation_lem_421 S.aux_sym_6643 (S.w d) H, ← eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H]
    exact aux_lem_5146 (le_trans h_step_47027.le (mul_le_of_le_one_left zero_le (le_of_valuation_lem_471 _ _)))
  have h_step_21458 : aux_sym_9735 D S.aux_sym_6643 S.δ0 c ≤ aux_sym_2 D S.aux_sym_6643 c := by
    by_contra hlt
    push_neg at hlt
    have hm := le_of_valuation_derivation_lem_105 aux_sym_9300 S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 c aux_sym_9897 aux_sym_514 (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (aux_sym_2 D S.aux_sym_6643 c) < L (aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2) :=
      aux_lt_lem_85 (aux_lem_12159 _ aux_sym_5944 c) (aux_lem_26225 _ aux_sym_5944 _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd h_step_32079 (not_le.mpr h3)
  have h_step_6214 : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a := by
    have := le_of_valuation_derivation_lem_357 S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← h_step_45864 S.aux_sym_6643]; exact h_step_21458
  have h_step_36862 : aux_sym_5 S.aux_sym_6643 c ≤ 1 := le_of_valuation_lem_405 _ c hnc
  have h_step_53090 : aux_sym_5 S.aux_sym_6643 c ≠ 0 := by
    unfold aux_sym_5 aux_sym_246
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr aux_sym_9897.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.aux_sym_6643 4 ≤ 1 := by
    have aux_sym_755 : (4 : F) = 2 * 2 := by norm_num
    rw [aux_sym_755, map_mul]; exact mul_le_one' h2.le h2.le
  have h_step_39270 : aux_sym_7 D S.aux_sym_6643 c ≤ aux_sym_2 D S.aux_sym_6643 c ^ 4 := by
    unfold aux_sym_7
    rw [h_step_15944, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr h_step_53090) (le_max_left _ _))]
    calc aux_sym_2 D S.aux_sym_6643 c ^ 4 * aux_sym_5 S.aux_sym_6643 c ^ 2 ≤ aux_sym_2 D S.aux_sym_6643 c ^ 4 * aux_sym_5 S.aux_sym_6643 c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le h_step_36862) _
      _ ≤ aux_sym_2 D S.aux_sym_6643 c ^ 4 * max (aux_sym_5 S.aux_sym_6643 c) (S.aux_sym_6643 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) = L (aux_sym_2 D S.aux_sym_6643 c ^ 4) := by
    rw [hx0, max_eq_left h_step_6214, h_step_45864]
  apply aux_eq_lem_9367
  rw [hxd, hT]
  have aux_sym_10234 : L ((aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ≤ L (aux_sym_2658 D (S.w d) (S.δ d) c) :=
    aux_lem_5146 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (aux_sym_7 D (S.w d) c) ≤ L (aux_sym_2658 D (S.w d) (S.δ d) c) :=
    aux_lem_5146 (le_trans (le_max_right _ _) (le_max_left _ _))
  have aux_sym_2854 : L (aux_sym_2 D S.aux_sym_6643 c ^ 4) = L (aux_sym_2 D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H]
  apply le_antisymm
  · have e1 : L ((aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ≤ L (aux_sym_2 D S.aux_sym_6643 c ^ 4) := by
      rw [aux_sym_2854]; apply aux_lem_5146
      calc (aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2 ≤ (aux_sym_2 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (le_of_valuation_derivation_lem_376 _ c) _) 2
        _ = aux_sym_2 D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (aux_sym_7 D (S.w d) c) ≤ L (aux_sym_2 D S.aux_sym_6643 c ^ 4) := by
      rw [eq_of_valuation_lem_36 S.aux_sym_6643 (S.w d) H]; exact aux_lem_5146 h_step_39270
    have aux_sym_7858 : L ((aux_sym (S.w d) c * aux_sym_2 D (S.w d) c) ^ 4) ≤ L (aux_sym_2 D S.aux_sym_6643 c ^ 4) := by
      rw [aux_sym_2854]; apply aux_lem_5146
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (le_of_valuation_lem_471 _ _)) 4
    unfold aux_sym_2658
    rw [aux_eq_lem_4190, aux_eq_lem_4190]
    refine max_le (max_le e1 e2) ?_
    split_ifs with h_step_9380
    · have hb := hB (S.w d) (S.δ d) c h_step_38452 (S.ap d) aux_sym_9897 h_step_29834 h_step_24047 h_step_9380
      refine le_trans (aux_lem_5146 hb) ?_
      rw [aux_eq_lem_4190, aux_eq_lem_4190]; exact max_le (max_le e1 e2) aux_sym_7858
    · rw [map_zero]; exact zero_le
  · by_cases hnb : aux_sym_5 S.aux_sym_6643 c < 1
    · by_cases hnn : aux_sym_6 D S.aux_sym_6643 c < aux_sym_2 D S.aux_sym_6643 c
      · have hj : aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_9735 D S.aux_sym_6643 S.δ0 c := by
          by_contra h; exact h_step_33915 ⟨hnb, hnn, not_le.mp h⟩
        have h_step_48016 : aux_sym_9735 D S.aux_sym_6643 S.δ0 c = aux_sym_2 D S.aux_sym_6643 c := le_antisymm h_step_21458 hj
        have hm := le_of_valuation_derivation_lem_105 aux_sym_9300 S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 c aux_sym_9897 aux_sym_514 (Or.inr ⟨hnb, hj⟩)
        have h_step_47120 : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 = aux_sym_2 D S.aux_sym_6643 c :=
          le_antisymm (le_trans (le_of_valuation_lem_65 _ _ c 2) h_step_21458) (le_trans hj hm)
        have h_step_47722 := h_step_21980 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_15944 h_step_48977 h_step_24047 hnb hnn h_step_47120 h_step_48016
        have h_step_9380 : aux_sym_5 (S.w d) c < aux_sym (S.w d) c ^ 8 := aux_lt_lem_378 (by
          rw [eq_of_valuation_lem_481 S.aux_sym_6643 (S.w d) H, map_pow, eq_of_valuation_lem_215 S.aux_sym_6643 (S.w d) H, h_step_15944, map_one, one_pow]
          simpa using aux_lt_lem_85 (aux_lem_3073 _ aux_sym_5944 c) aux_lem_7401 hnb)
        refine le_trans h_step_47722 (aux_lem_5146 ?_)
        unfold aux_sym_2658; rw [if_pos h_step_9380]; exact le_max_right _ _
      · have h_step_14828 : aux_sym_6 D S.aux_sym_6643 c = aux_sym_2 D S.aux_sym_6643 c :=
          le_antisymm (le_of_valuation_derivation_lem_376 _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) aux_sym_10234
        rw [map_pow, map_pow, map_mul, eq_of_valuation_lem_374 S.aux_sym_6643 (S.w d) H, eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H, h_step_14828, ← sq,
          ← pow_mul]
    · have h_step_40231 : aux_sym_5 S.aux_sym_6643 c = 1 := le_antisymm h_step_36862 (not_lt.mp hnb)
      have hp : aux_sym_7 D S.aux_sym_6643 c = aux_sym_2 D S.aux_sym_6643 c ^ 4 := by
        unfold aux_sym_7; rw [h_step_15944, h_step_40231]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [eq_of_valuation_lem_36 S.aux_sym_6643 (S.w d) H, hp]

namespace IntermediateFieldValuationNs4

theorem eq_of_valuation_lem_409 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have h_step_18367 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_step_18367]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h_step_18367] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem eq_of_valuation_lem_96 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [aux_sym_648] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 1)

theorem eq_of_valuation_lem_164 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : aux_sym_4 w c ≠ 0)
    (hem : aux_sym w c = 1) (h_step_48977 : aux_sym w (aux_sym_648 c) = 1) (hnb : aux_sym_5 w c < 1) :
    ∀ i, w (c i) = aux_sym_4 w c := by
  have hp := eq_of_valuation_lem_409 w (c 0) (c 1) (aux_sym_4 w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have h_step_54988 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    have h := (div_eq_one_iff_eq (by rwa [eq_of_valuation_lem_96])).1 h_step_48977
    rw [eq_of_valuation_lem_96] at h
    simpa [aux_sym_648] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
    have h_step_21241 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [h_step_21241]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := eq_of_valuation_lem_409 w (c 2) (c 3) (aux_sym_4 w c) h_step_54988 hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem eq_of_derivation_lem_360 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * aux_sym_68 D c i j = c j * aux_sym_68 D c i k + c i * aux_sym_68 D c k j := by
  unfold aux_sym_68; ring

theorem lt_of_valuation_derivation_lem_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c)
    (hn : aux_sym_4 w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (aux_sym_68 D c i k) < M)
    (h2 : w (aux_sym_68 D c k j) < M) : w (aux_sym_68 D c i j) < M := by
  have h0 : (0 : Γ) < aux_sym_4 w c := zero_lt_iff.mpr hn
  have h := congrArg w (eq_of_derivation_lem_360 D c i j k)
  rw [map_mul, aux_sym_3246] at h
  have hle := Valuation.map_add w (c j * aux_sym_68 D c i k) (c i * aux_sym_68 D c k j)
  rw [← h, map_mul, map_mul, aux_sym_3246, aux_sym_3246, ← mul_max] at hle
  have hlt : aux_sym_4 w c * max (w (aux_sym_68 D c i k)) (w (aux_sym_68 D c k j)) < aux_sym_4 w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem eq_of_valuation_derivation_lem_344 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c)
    (hnn : aux_sym_6 D w c < aux_sym_2 D w c) :
    w (lam D c) = aux_sym_2 D w c := by
  have hn : aux_sym_4 w c ≠ 0 := by
    intro h
    have h0 := aux_sym_3246 0
    rw [h, Valuation.zero_iff] at h0
    exact aux_sym_8036 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) with hM
  have hle : ∀ i j, w (aux_sym_68 D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : aux_sym_2 D w c = M / aux_sym_4 w c ^ 2 := rfl
  have hnn' : aux_sym_6 D w c = max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) / aux_sym_4 w c ^ 2 := rfl
  have hmax : max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : aux_sym_2 D w c ≤ aux_sym_6 D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have aux_sym_3145 : w (aux_sym_68 D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (aux_sym_68 D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (aux_sym_68 D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have aux_sym_7333 : (0 : Γ) < M := lt_of_le_of_lt zero_le aux_sym_3145
    have hsym : ∀ i j, w (aux_sym_68 D c i j) < M → w (aux_sym_68 D c j i) < M := by
      intro i j hij
      have e : aux_sym_68 D c j i = - aux_sym_68 D c i j := by unfold aux_sym_68; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (aux_sym_68 D c i i) < M := by
      intro i
      have e : aux_sym_68 D c i i = 0 := by unfold aux_sym_68; ring
      rw [e, map_zero]
      exact aux_sym_7333
    have aux_sym_9805 := lt_of_valuation_derivation_lem_85 D w c aux_sym_3246 hn M
    have h13 := hsym _ _ h
    have h_step_12017 := aux_sym_9805 0 3 1 aux_sym_3145 h13
    have h21 := aux_sym_9805 2 1 3 h23 h
    have h_step_32407 := aux_sym_9805 0 2 3 h_step_12017 (hsym _ _ h23)
    have h_step_42554 := hsym _ _ aux_sym_3145
    have h32 := hsym _ _ h23
    have h_step_38790 := hsym _ _ h_step_12017
    have h12 := hsym _ _ h21
    have h_step_41701 := hsym _ _ h_step_32407
    have h_step_41736 : ∀ q : Fin 4 × Fin 4, w (aux_sym_68 D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le aux_sym_7333)).mpr (fun q _ => h_step_41736 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, aux_sym_3246, aux_sym_3246, h31, hep, sq]

theorem of_derivation_lem_69 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    aux_sym_3 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * aux_sym_68 D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          aux_sym_68 D c 1 0 := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold aux_sym_3 aux_sym_14 symbol aux_sym_68
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_392 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    w (aux_sym_3 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
  have hN : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c aux_sym_8036
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have aux_sym_4735 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (aux_sym_8036 1)] at this
  have aux_sym_2947 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (aux_sym_8036 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (aux_sym_8036 1), map_one, mul_one]
  have h_step_21241 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : aux_sym_4 w c ^ 3 = aux_sym_4 w c ^ 2 * aux_sym_4 w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ aux_sym_4 w c := aux_sym_3161 w c
  have hp : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := aux_lem_31275 w c hN
  rw [of_derivation_lem_69 D δ c aux_sym_8036]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * aux_sym_4 w c) * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans aux_sym_4735 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by rw [h_step_21241, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * aux_sym_4 w c * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl aux_sym_2947) (hc 3)) (hp 1 0)
      _ = w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by rw [h_step_21241, hn3]; ac_rfl

theorem eq_of_derivation_lem_638 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    aux_sym_246 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    aux_sym_2142 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (aux_sym_246 c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (aux_sym_246 c / c 3 ^ 8)) := by
  have aux_sym_8036 := hs.ne
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have hb : aux_sym_246 c ≠ 0 := by unfold aux_sym_246; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam aux_sym_68
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold aux_sym_246
    field_simp
  · have hG : aux_sym_246 c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold aux_sym_2142 symbol
    rw [hl]
    generalize hX : δ (aux_sym_246 c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (aux_sym_246 c / c 3 ^ 8) = Q
    have hbe : aux_sym_246 c = c 3 ^ 8 * (aux_sym_246 c / c 3 ^ 8) := by field_simp
    generalize hg : aux_sym_246 c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem le_of_valuation_lem_412 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem le_of_valuation_derivation_lem_351 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := le_of_valuation_lem_412 w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem le_of_valuation_derivation_lem_378 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with h_step_7004
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, h_step_7004]
    unfold symbol
    field_simp
    ring
  have hr := (aux_sym_9300 K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem lt_of_valuation_lem_159 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have aux_sym_1264 : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra aux_sym_1561
    rw [not_lt] at aux_sym_1561
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, aux_sym_1264 _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A aux_sym_1561
    have h4 := up (A ^ 2) h2'
    have h_step_21241 := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at h_step_21241
    exact absurd hA (not_lt.mpr h_step_21241)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem eq_of_derivation_lem_303 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    aux_sym_2142 D δ' c - aux_sym_2142 D δ c = aux_sym_246 c * lam D c *
      ((δ' (aux_sym_246 c / c 3 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) - φ * D (aux_sym_246 c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (aux_sym_246 c / c 3 ^ 8)) /
      (aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold aux_sym_2142 symbol
  ring

theorem eq_of_derivation_lem_198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = aux_sym_68 D c 3 1 / c 3 ^ 2 := by
  have h3 := aux_sym_8036 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, aux_sym_68]
  field_simp

theorem eq_of_derivation_lem_155 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    D (aux_sym_246 c / c 3 ^ 8) = 8 * (c 0 ^ 7 * aux_sym_68 D c 3 0 - c 1 ^ 7 * aux_sym_68 D c 3 1) / c 3 ^ 9 := by
  have h3 := aux_sym_8036 3
  rw [Derivation.leibniz_div]
  simp only [aux_sym_246, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, aux_sym_68]
  field_simp
  ring

theorem lt_of_valuation_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c) (hnb : aux_sym_5 w c < 1) :
    w (aux_sym_2142 D δ' c - aux_sym_2142 D δ c) < aux_sym_2 D w c ^ 2 := by
  have aux_sym_8036 := hs.ne
  have hN : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c aux_sym_8036
  have hN2 : 0 < aux_sym_4 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : aux_sym_2 D w c ≠ 0 := ne_zero_of_valuation_lem_24 w c hs
  have aux_sym_4786 : 0 < aux_sym_2 D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have h_step_21241 := lt_of_valuation_lem_19 w h2
  rw [eq_of_derivation_lem_303 D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact aux_sym_4786
  have aux_sym_2416 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have aux_sym_1808 : w (c 1 / c 3) = 1 := by rw [map_div₀, aux_sym_3246, aux_sym_3246, div_self hN]
  have h_step_3209 : w (aux_sym_246 c) = aux_sym_5 w c * aux_sym_4 w c ^ 8 := by
    unfold aux_sym_5; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have aux_sym_3521 : w (aux_sym_246 c / c 3 ^ 8) = aux_sym_5 w c := by
    rw [map_div₀, map_pow, aux_sym_3246]; rfl
  have h_step_48267 : w (lam D c) ≤ aux_sym_2 D w c := by
    unfold lam
    rw [map_div₀, map_mul, aux_sym_3246, aux_sym_3246, ← sq, div_le_iff₀ hN2]
    exact aux_lem_31275 w c hN 3 1
  have h_step_40593 : w (D (c 1 / c 3)) ≤ aux_sym_2 D w c := by
    rw [eq_of_derivation_lem_198 D c aux_sym_8036, map_div₀, map_pow, aux_sym_3246, div_le_iff₀ hN2]
    exact aux_lem_31275 w c hN 3 1
  have h_step_30944 : w (D (aux_sym_246 c / c 3 ^ 8)) ≤ w 8 * aux_sym_2 D w c := by
    rw [eq_of_derivation_lem_155 D c aux_sym_8036, map_div₀, map_mul, map_pow, aux_sym_3246,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * aux_sym_68 D c 3 0 - c 1 ^ 7 * aux_sym_68 D c 3 1) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, aux_sym_3246]
      · calc aux_sym_4 w c ^ 7 * w (aux_sym_68 D c 3 0) ≤ aux_sym_4 w c ^ 7 * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) :=
              mul_le_mul_right (aux_lem_31275 w c hN 3 0) _
          _ = aux_sym_2 D w c * aux_sym_4 w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc aux_sym_4 w c ^ 7 * w (aux_sym_68 D c 3 1) ≤ aux_sym_4 w c ^ 7 * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) :=
              mul_le_mul_right (aux_lem_31275 w c hN 3 1) _
          _ = aux_sym_2 D w c * aux_sym_4 w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * aux_sym_68 D c 3 0 - c 1 ^ 7 * aux_sym_68 D c 3 1)
        ≤ w 8 * (aux_sym_2 D w c * aux_sym_4 w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * aux_sym_2 D w c * aux_sym_4 w c ^ 9 := by ac_rfl
  have h_step_19313 : w (δ' (aux_sym_246 c / c 3 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) - φ * D (aux_sym_246 c / c 3 ^ 8)) ≤
      w 2 * aux_sym_5 w c := by
    rw [← aux_sym_3521]; exact hc _
  have h_step_41660 : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [aux_sym_1808] using hc (c 1 / c 3)
  have h_step_26348 : w ((δ' (aux_sym_246 c / c 3 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) - φ * D (aux_sym_246 c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (aux_sym_246 c / c 3 ^ 8)) ≤ w 2 * (max (aux_sym_5 w c) (w 8) * aux_sym_2 D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * aux_sym_5 w c * aux_sym_2 D w c := mul_le_mul' h_step_19313 h_step_40593
        _ ≤ w 2 * (max (aux_sym_5 w c) (w 8) * aux_sym_2 D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * aux_sym_2 D w c) := mul_le_mul' h_step_41660 h_step_30944
        _ ≤ w 2 * (max (aux_sym_5 w c) (w 8) * aux_sym_2 D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (aux_sym_5 w c * aux_sym_4 w c ^ 8) := by
    simp only [map_mul, map_pow, aux_sym_3521, aux_sym_1808, aux_sym_3246, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have aux_sym_7333 : aux_sym_5 w c * aux_sym_4 w c ^ 8 ≠ 0 := by
    rw [← h_step_3209]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (aux_sym_5 w c * aux_sym_4 w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero aux_sym_2416 aux_sym_7333)
  rw [map_div₀, hden, map_mul, map_mul, h_step_3209, div_lt_iff₀ hpos]
  have hm : max (aux_sym_5 w c) (w 8) * aux_sym_2 D w c ^ 2 < aux_sym_2 D w c ^ 2 :=
    mul_lt_of_lt_one_left aux_sym_4786 (max_lt hnb h_step_21241)
  calc aux_sym_5 w c * aux_sym_4 w c ^ 8 * w (lam D c) * w _
      ≤ aux_sym_5 w c * aux_sym_4 w c ^ 8 * aux_sym_2 D w c * (w 2 * (max (aux_sym_5 w c) (w 8) * aux_sym_2 D w c)) :=
        mul_le_mul' (mul_le_mul_right h_step_48267 _) h_step_26348
    _ = max (aux_sym_5 w c) (w 8) * aux_sym_2 D w c ^ 2 * (w 2 * (aux_sym_5 w c * aux_sym_4 w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < aux_sym_2 D w c ^ 2 * (w 2 * (aux_sym_5 w c * aux_sym_4 w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem le_of_valuation_derivation_lem_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c) (hnb : aux_sym_5 w c < 1) (hnn : aux_sym_6 D w c < aux_sym_2 D w c)
    (hmn : aux_sym_6281 D w δ c 2 = aux_sym_2 D w c) :
    aux_sym_2 D w c ^ 2 ≤ w (aux_sym_2142 D δ c) := by
  have aux_sym_8036 := hs.ne
  have hN : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c aux_sym_8036
  have aux_sym_4786 : 0 < aux_sym_2 D w c := zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 w c hs)
  have aux_sym_6804 : 0 < aux_sym_4 w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have aux_sym_2416 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, aux_sym_3246, aux_sym_3246, div_self hN]
  obtain ⟨hl, hg, he⟩ := eq_of_derivation_lem_638 D δ c hs
  have aux_sym_6910 := eq_of_valuation_derivation_lem_344 D w c aux_sym_8036 aux_sym_3246 hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have hmi : w (aux_sym_3 D δ c 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
    unfold aux_sym_6281 at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := le_of_valuation_derivation_lem_392 D w δ hap c aux_sym_8036
  have h_step_21241 := lt_of_valuation_lem_19 w h2
  have hlt : w (aux_sym_3 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (aux_sym_3 D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos aux_sym_4786 (pow_pos aux_sym_6804 3)) h_step_21241
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (aux_sym_3 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          aux_sym_3 D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = aux_sym_2 D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, aux_sym_3246, aux_sym_3246, aux_sym_3246] at hX
    have aux_sym_7858 : aux_sym_4 w c * aux_sym_4 w c * aux_sym_4 w c = aux_sym_4 w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [aux_sym_7858, mul_comm (aux_sym_2 D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have h_step_43837 : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = aux_sym_2 D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, aux_sym_6910, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have h_step_45589 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = aux_sym_246 c / c 1 ^ 8 := by
      unfold aux_sym_246; field_simp [aux_sym_8036 1]
    rw [e, map_div₀, map_pow, aux_sym_3246]; unfold aux_sym_5 at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := lt_of_valuation_lem_159 w h2 _ h_step_45589
  have hE := le_of_valuation_derivation_lem_351 D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := le_of_valuation_derivation_lem_378 D aux_sym_9300 w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, aux_sym_6910, wr, one_pow, one_mul] at hE
  rw [← hl, aux_sym_6910] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [aux_sym_8036 1, aux_sym_8036 3]; ring
  have key : aux_sym_2142 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, aux_sym_3246, aux_sym_3246, div_mul_eq_mul_div,
      mul_comm (aux_sym_4 w c ^ 4) (w 2), div_self (mul_ne_zero aux_sym_2416 (pow_ne_zero 4 hN))]
  have h_step_40784 : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (aux_sym_2142 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < aux_sym_2 D w c ^ 2 := by
    rw [key, map_mul, map_mul, aux_sym_6910]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right h_step_40784 _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * aux_sym_2 D w c * (w 2 * (aux_sym_2 D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (aux_sym_2 D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (aux_sym_2 D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos aux_sym_4786 2) hm
  have e : aux_sym_2142 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (aux_sym_2142 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_step_43837]; exact hdiff), h_step_43837]

theorem aux_lem_22456 : derivationAlgHomDef_14 := by
  intro K F _ _ _ _ _ D S a z d q hz ha aux_sym_9300 h_step_24630 _ _ hem h_step_48977 _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have hnc : aux_sym_4 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ≠ 0 := ne_zero_of_valuation_lem_12 _ _ aux_sym_9897.ne
  have aux_sym_3246 := eq_of_valuation_lem_164 S.aux_sym_6643 _ aux_sym_9897.eq hnc hem h_step_48977 hnb
  have aux_sym_8976 := le_of_valuation_derivation_lem_10 D aux_sym_9300 S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 _ aux_sym_9897 aux_sym_3246 hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := lt_of_valuation_derivation_lem_90 D S.aux_sym_6643 S.δ0 (S.δ d) φ h2 hc _ aux_sym_9897 aux_sym_3246 hnb
  have heq : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) =
      S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q)) := by
    have e : aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q) = aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q) +
        (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q) - aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch aux_sym_8976)]
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow auxDef_903 (S.w d _), H, ← map_pow, heq]
  apply aux_lem_5146
  rw [show aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 4 =
    (aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le aux_sym_8976 2

end IntermediateFieldValuationNs4

theorem eq_of_derivation_lem_615 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → aux_sym_49 2 w δ → aux_sym_9970 D c →
      aux_sym_644 D w δ c → aux_sym w c < 1 → aux_sym_5 w c < aux_sym w c ^ 8 →
      w (aux_sym_2142 D δ c) ^ 2 ≤ max (max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c)) ((aux_sym w c * aux_sym_2 D w c) ^ 4))
    (h_step_4308 : ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) (h_step_24047 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  exact alg_hom_of_valuation_derivation_lem_4 IntermediateFieldValuationNs4.aux_lem_22456 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 hB h_step_4308 h_step_24047


lemma aux_lem_20255 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T h_step_1254 h_step_40569 h_step_49921 h_step_40101 h_step_54618 h_step_30654 e1 e2 aux_sym_7858 : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w aux_sym_7858 = 1)
    (E : e1 * C ^ 7 * h_step_49921 + e2 * S ^ 7 * h_step_1254 + aux_sym_7858 * T ^ 7 * h_step_40101 = 0)
    (L1 : C * h_step_40101 = A * h_step_40569 + T * h_step_49921) (L2 : A * h_step_54618 = C * h_step_1254 - S * h_step_49921)
    (aux_sym_6390 : A * h_step_30654 = S * h_step_40101 - T * h_step_1254) :
    w h_step_49921 ≤ max (w h_step_1254) (w h_step_40569) ∧ w h_step_40101 ≤ max (w h_step_1254) (w h_step_40569) ∧
      w h_step_54618 ≤ max (w h_step_1254) (w h_step_40569) ∧ w h_step_30654 ≤ max (w h_step_1254) (w h_step_40569) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have aux_sym_5336 : w h_step_40101 ≤ max (w h_step_40569) (w h_step_49921) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w h_step_40101 = w (C * h_step_40101) := by rw [map_mul, hC]
      _ = w (A * h_step_40569 + T * h_step_49921) := by rw [L1]
      _ ≤ max (w (A * h_step_40569)) (w (T * h_step_49921)) := Valuation.map_add _ _ _
      _ ≤ N * max (w h_step_40569) (w h_step_49921) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have aux_sym_5555 : w h_step_49921 ≤ max (w h_step_1254) (w h_step_40569) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w h_step_49921 := lt_of_le_of_lt zero_le hlt
    have h_step_4202 : w h_step_40101 ≤ w h_step_49921 := aux_sym_5336.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * h_step_49921 = -(e2 * S ^ 7 * h_step_1254 + aux_sym_7858 * T ^ 7 * h_step_40101) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * h_step_49921) = N ^ 7 * w h_step_49921 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * h_step_1254) < N ^ 7 * w h_step_49921 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (aux_sym_7858 * T ^ 7 * h_step_40101) < N ^ 7 * w h_step_49921 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right h_step_4202 _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * h_step_49921) = w (e2 * S ^ 7 * h_step_1254 + aux_sym_7858 * T ^ 7 * h_step_40101) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have aux_sym_3657 : w h_step_40101 ≤ max (w h_step_1254) (w h_step_40569) := aux_sym_5336.trans (max_le (le_max_right _ _) aux_sym_5555)
  refine ⟨aux_sym_5555, aux_sym_3657, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_step_54618 = w (A * h_step_54618) := by rw [map_mul, hA]
      _ = w (C * h_step_1254 - S * h_step_49921) := by rw [L2]
      _ ≤ max (w (C * h_step_1254)) (w (S * h_step_49921)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_step_1254) (w h_step_40569) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le aux_sym_5555)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_step_30654 = w (A * h_step_30654) := by rw [map_mul, hA]
      _ = w (S * h_step_40101 - T * h_step_1254) := by rw [aux_sym_6390]
      _ ≤ max (w (S * h_step_40101)) (w (T * h_step_1254)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_step_1254) (w h_step_40569) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le aux_sym_3657)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma le_of_valuation_derivation_lem_132 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (aux_sym_10729 s aux_sym_7296 t : Fin 4) (e1 e2 aux_sym_7858 : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w aux_sym_7858 = 1)
    (E : e1 * b aux_sym_7296 ^ 7 * aux_sym_68 D b aux_sym_10729 aux_sym_7296 + e2 * b s ^ 7 * aux_sym_68 D b aux_sym_10729 s +
      aux_sym_7858 * b t ^ 7 * aux_sym_68 D b aux_sym_10729 t = 0)
    (hA : w (b aux_sym_10729) = aux_sym_4 w b) (hC : w (b aux_sym_7296) = aux_sym_4 w b) (hS : w (b s) < aux_sym_4 w b)
    (hT : w (b t) < aux_sym_4 w b) :
    w (aux_sym_68 D b aux_sym_10729 aux_sym_7296) ≤ max (w (aux_sym_68 D b aux_sym_10729 s)) (w (aux_sym_68 D b aux_sym_7296 t)) ∧
      w (aux_sym_68 D b aux_sym_10729 t) ≤ max (w (aux_sym_68 D b aux_sym_10729 s)) (w (aux_sym_68 D b aux_sym_7296 t)) ∧
      w (aux_sym_68 D b aux_sym_7296 s) ≤ max (w (aux_sym_68 D b aux_sym_10729 s)) (w (aux_sym_68 D b aux_sym_7296 t)) ∧
      w (aux_sym_68 D b s t) ≤ max (w (aux_sym_68 D b aux_sym_10729 s)) (w (aux_sym_68 D b aux_sym_7296 t)) :=
  aux_lem_20255 w _ _ _ _ _ _ _ _ _ _ _ e1 e2 aux_sym_7858 hA hC hS hT h1 h2 h3 E
    (by simp only [aux_sym_68]; ring) (by simp only [aux_sym_68]; ring) (by simp only [aux_sym_68]; ring)

lemma eq_of_valuation_derivation_lem_264 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (aux_sym_68 D b l k) = w (aux_sym_68 D b k l) := by
  rw [show aux_sym_68 D b l k = -aux_sym_68 D b k l by simp only [aux_sym_68]; ring, Valuation.map_neg]

lemma le_of_valuation_derivation_lem_238 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (aux_sym_3145 : w (aux_sym_68 D b 0 1) ≤ Y)
    (h_step_32407 : w (aux_sym_68 D b 0 2) ≤ Y) (h_step_12017 : w (aux_sym_68 D b 0 3) ≤ Y) (h12 : w (aux_sym_68 D b 1 2) ≤ Y)
    (h13 : w (aux_sym_68 D b 1 3) ≤ Y) (h23 : w (aux_sym_68 D b 2 3) ≤ Y) : aux_sym_2 D w b ≤ Y / aux_sym_4 w b ^ 2 := by
  unfold aux_sym_2
  refine aux_le_lem_7957 (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (aux_sym_68 D b k k) ≤ Y := fun k => by simp [aux_sym_68]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [eq_of_valuation_derivation_lem_264]

lemma le_of_valuation_derivation_lem_127 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : aux_sym_9970 D b) (h_step_21241 : (8 : F) ≠ 0)
    (aux_sym_3145 : max (w (b 0)) (w (b 1)) = aux_sym_4 w b) (h23 : max (w (b 2)) (w (b 3)) = aux_sym_4 w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < aux_sym_4 w b) (hj : w (b j) < aux_sym_4 w b) :
    aux_sym_2 D w b ≤ aux_sym_6 D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have aux_sym_2511 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h_step_21241
    · exact h
  have aux_sym_395 : ∀ x y : Γ, max x y = aux_sym_4 w b → x < aux_sym_4 w b → y = aux_sym_4 w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have h_step_42554 : max (w (b 1)) (w (b 0)) = aux_sym_4 w b := by rw [max_comm]; exact aux_sym_3145
  have h32 : max (w (b 3)) (w (b 2)) = aux_sym_4 w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have h_step_26474 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < aux_sym_4 w b →
      w (b t) < aux_sym_4 w b → aux_sym_2 D w b ≤ aux_sym_6 D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold aux_sym_6
    · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := le_of_valuation_derivation_lem_132 (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 h_step_26474
        (by simp only [aux_sym_68]; linear_combination b 1 * aux_sym_2511 - D (b 1) * heq)
        (aux_sym_395 _ _ aux_sym_3145 hs') (aux_sym_395 _ _ h23 ht') hs' ht'
      rw [eq_of_valuation_derivation_lem_264 w b 0 1, eq_of_valuation_derivation_lem_264 w b 2 3] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
      exact le_of_valuation_derivation_lem_238 w b _ (le_max_left _ _) aux_sym_9236
        (by rw [← eq_of_valuation_derivation_lem_264]; exact aux_sym_3657) aux_sym_5555 aux_sym_5336 (le_max_right _ _)
    · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := le_of_valuation_derivation_lem_132 (D := D) w b 1 0 2 3 (-1) 1 1 h_step_26474 e1 e1
        (by simp only [aux_sym_68]; linear_combination b 1 * aux_sym_2511 - D (b 1) * heq)
        (aux_sym_395 _ _ aux_sym_3145 hs') (aux_sym_395 _ _ h32 ht') hs' ht'
      rw [eq_of_valuation_derivation_lem_264 w b 0 1] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
      exact le_of_valuation_derivation_lem_238 w b _ (le_max_left _ _)
        (by rw [← eq_of_valuation_derivation_lem_264]; exact aux_sym_3657) aux_sym_9236 aux_sym_5336 aux_sym_5555 (le_max_right _ _)
    · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := le_of_valuation_derivation_lem_132 (D := D) w b 0 1 3 2 1 (-1) (-1) e1 h_step_26474 h_step_26474
        (by simp only [aux_sym_68]; linear_combination b 0 * aux_sym_2511 - D (b 0) * heq)
        (aux_sym_395 _ _ h_step_42554 hs') (aux_sym_395 _ _ h23 ht') hs' ht'
      rw [eq_of_valuation_derivation_lem_264 w b 2 3] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
      exact le_of_valuation_derivation_lem_238 w b _ (le_max_left _ _) aux_sym_5555 aux_sym_5336 aux_sym_9236
        (by rw [← eq_of_valuation_derivation_lem_264]; exact aux_sym_3657) (le_max_right _ _)
    · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := le_of_valuation_derivation_lem_132 (D := D) w b 0 1 2 3 (-1) (-1) 1 h_step_26474 h_step_26474 e1
        (by simp only [aux_sym_68]; linear_combination b 0 * aux_sym_2511 - D (b 0) * heq)
        (aux_sym_395 _ _ h_step_42554 hs') (aux_sym_395 _ _ h32 ht') hs' ht'
      exact le_of_valuation_derivation_lem_238 w b _ (le_max_left _ _) aux_sym_5336 aux_sym_5555
        (by rw [← eq_of_valuation_derivation_lem_264]; exact aux_sym_3657) aux_sym_9236 (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd aux_sym_3145 (ne_of_lt (max_lt hi hj))
    | exact absurd aux_sym_3145 (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma le_of_valuation_derivation_lem_286 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_21241 : (8 : F) ≠ 0)
    (hn : aux_sym_4 w a ≠ 0) (q q' : Fin 3 × Bool) (hs : aux_sym_9970 D (aux_sym_78 a ζ q))
    (aux_sym_3145 : aux_sym w (aux_sym_78 a ζ q) = 1) (h23 : aux_sym w (aux_sym_648 (aux_sym_78 a ζ q)) = 1)
    (h' : aux_sym w (aux_sym_78 a ζ q') < 1) : aux_sym_2 D w (aux_sym_78 a ζ q) ≤ aux_sym_6 D w (aux_sym_78 a ζ q) := by
  have h1 := aux_sym_992 w ζ hζ
  have hnc : aux_sym_4 w (aux_sym_78 a ζ q) = aux_sym_4 w a := eq_of_valuation_lem_272 w a ζ hζ q
  have hnz : aux_sym_4 w (aux_sym_78 a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [iff_of_valuation_lem_23 w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (aux_sym_78 a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have h_step_39727 : max (w (aux_sym_78 a ζ q 0)) (w (aux_sym_78 a ζ q 1)) = aux_sym_4 w (aux_sym_78 a ζ q) :=
    (div_eq_one_iff_eq hnz).mp aux_sym_3145
  have h_step_23490 : max (w (aux_sym_78 a ζ q 2)) (w (aux_sym_78 a ζ q 3)) = aux_sym_4 w (aux_sym_78 a ζ q) := by
    unfold aux_sym at h23
    rw [aux_sym_1973] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact le_of_valuation_derivation_lem_127 w _ hs h_step_21241 h_step_39727 h_step_23490 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma eq_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    aux_sym_2 D w b = aux_sym_2 D w a := by
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D b i j) = w (aux_sym_68 D a (π i) (π j)) := by
    intro i j
    have e : aux_sym_68 D b i j = u i * u j * aux_sym_68 D a (π i) (π j) := by
      simp only [aux_sym_68, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : aux_sym_4 w b = aux_sym_4 w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact aux_sym_3161 w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := aux_sym_3161 w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold aux_sym_2
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [aux_sym_7039]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [aux_sym_7039 (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma eq_of_valuation_derivation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  have h1 := aux_sym_992 w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact eq_of_valuation_derivation_lem w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [aux_sym_78, aux_sym_389, aux_sym_425]) (fun _ => by simp) (fun _ => by simp)
  · exact eq_of_valuation_derivation_lem w a _ 1 σ σ aux_sym_1322
      (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact eq_of_valuation_derivation_lem w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]) (fun _ => by simp) (fun _ => by simp)
  · exact eq_of_valuation_derivation_lem w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]) (fun _ => by simp)
      (fun _ => by simp)
  · exact eq_of_valuation_derivation_lem w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact eq_of_valuation_derivation_lem w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma le_of_valuation_lem_481 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma le_of_valuation_lem_487 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := le_of_valuation_lem_481 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma le_of_valuation_lem_157 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := le_of_valuation_lem_487 w δ hap h2 x (δ x) (by simp)
  have s2 := le_of_valuation_lem_487 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have aux_sym_7098 := le_of_valuation_lem_487 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have aux_sym_7858 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, aux_sym_7858] at aux_sym_7098
  exact aux_sym_7098

lemma lt_of_valuation_lem_30 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_step_21241 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have aux_sym_838 : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have aux_sym_2364 : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, aux_sym_838, one_mul]
  have aux_sym_7726 : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ aux_sym_2364
  have aux_sym_8279 : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, aux_sym_2364, aux_sym_7726, one_mul]
  rw [aux_sym_8279] at h_step_21241
  exact lt_irrefl _ h_step_21241

lemma le_of_valuation_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_step_45589 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := lt_of_valuation_lem_30 w h2 A hA h_step_45589
  have aux_sym_5848 : w 2 ≤ 1 := h2.le
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' aux_sym_5848 aux_sym_5848
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have h_step_10293 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_step_6700 := hR A hA1
  have h_step_11574 := le_of_valuation_lem_157 w δ hap h2 h
  set G := A ^ 8 - 1 with h_step_15761
  have aux_sym_4939 : w G ≤ 1 := h_step_45589.le
  have h_step_32089 := le_of_valuation_lem_481 w δ hap (h ^ 8) G
  have aux_sym_769 := le_of_valuation_lem_481 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_step_15761, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have aux_sym_8433 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, aux_sym_8433]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = aux_sym_7858 at aux_sym_769
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_step_6700
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_step_11574
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at h_step_32089
  have r1 : w (4 * A ^ 7 * aux_sym_7858 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_step_10293, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w aux_sym_7858 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_step_18870 aux_sym_769
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' aux_sym_5848 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_step_6700 (max_le ?_ (max_le h_step_18870 aux_sym_4939))
      rw [map_mul]
      exact mul_le_one' aux_sym_5848 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have aux_sym_1252 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_step_41701 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' aux_sym_4939 h_step_11574
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := h_step_32089
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl aux_sym_4939)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have h_step_24145 : w (-(4 * A ^ 7 * aux_sym_7858 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) aux_sym_1252
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) h_step_24145
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace IntermediateFieldValuationNs3

theorem le_of_valuation_lem_213 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_step_41701 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_step_12910 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h_step_41701
  have aux_sym_5848 : w 2 ≤ 1 := h2.le
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' aux_sym_5848 aux_sym_5848
  have hζ1 : w ζ = 1 := aux_sym_992 w ζ hζ
  have h_step_18011 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have h_step_42453 : w (ζ - 1) < 1 :=
    lt_of_valuation_lem_30 w h2 ζ hζ1 (by rw [h_step_18011, Valuation.map_neg]; exact h2)
  have hR := (aux_sym_9300 K F w δ h2 hap).2 ζ h_step_42453
  rw [h_step_18011] at hR
  have aux_sym_5406 : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have h_step_14298 : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [aux_sym_5406, map_one, max_self])
  have h_step_33797 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le h_step_18870 ?_)
    · rw [map_mul]; exact mul_le_one' aux_sym_5848 (h_step_14298 2)
    · rw [Valuation.map_neg]; exact aux_sym_5848
  have aux_sym_669 := le_of_valuation_lem_481 w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at aux_sym_669
  have aux_sym_6035 : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm aux_sym_669 zero_le)
  have aux_sym_629 := le_of_valuation_lem_481 w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at aux_sym_629
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, aux_sym_6035, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) aux_sym_629)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have aux_sym_5488 : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl aux_sym_5848
      _ = w 2 := mul_one _
  have mm := le_of_valuation_lem_481 w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have h_step_22075 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl aux_sym_5848
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact aux_sym_5488
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' aux_sym_5848 hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_step_12910]; exact h_step_22075
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR h_step_33797))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (h_step_14298 4))
  rwa [mul_right_comm, map_mul, aux_sym_5406, mul_one] at hfin

theorem eq_of_valuation_derivation_lem_182 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    aux_sym_9735 D w δ (aux_sym_425 ζ 1 a) = aux_sym_9735 D w δ a := by
  have hmi : ∀ k, w (aux_sym_3 D δ (aux_sym_425 ζ 1 a) k) = w (aux_sym_3 D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : aux_sym_3 D δ (aux_sym_425 ζ 1 a) 0 = -aux_sym_3 D δ a 0 := by
        simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]; ring
      show w (aux_sym_3 D δ (aux_sym_425 ζ 1 a) 0) = w (aux_sym_3 D δ a 0)
      rw [this, Valuation.map_neg]
    · have : aux_sym_3 D δ (aux_sym_425 ζ 1 a) 1 = aux_sym_3 D δ a 2 := by
        simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]
      simp only [this]; rfl
    · have : aux_sym_3 D δ (aux_sym_425 ζ 1 a) 2 = aux_sym_3 D δ a 1 := by
        simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]
      simp only [this]; rfl
    · have : aux_sym_3 D δ (aux_sym_425 ζ 1 a) 3 = -aux_sym_3 D δ a 3 := by
        simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove]; ring
      show w (aux_sym_3 D δ (aux_sym_425 ζ 1 a) 3) = w (aux_sym_3 D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : aux_sym_4 w (aux_sym_425 ζ 1 a) = aux_sym_4 w a := by
    rw [eq_of_valuation_lem_266, eq_of_valuation_lem_266]
    simp only [aux_sym_425, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, aux_sym_6281 D w δ (aux_sym_425 ζ 1 a) k = aux_sym_6281 D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold aux_sym_6281; rw [hmi, hn]
  unfold aux_sym_9735
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact le_of_valuation_lem_65 w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : aux_sym_6281 D w δ a k = aux_sym_6281 D w δ (aux_sym_425 ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact le_of_valuation_lem_65 w δ (aux_sym_425 ζ 1 a) _

theorem le_of_valuation_lem_111 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := aux_sym_992 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have h_step_18870 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' h_step_18870 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem of_derivation_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    aux_sym_3 D δ (aux_sym_425 ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        aux_sym_3 D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * aux_sym_14 D (aux_sym_425 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_425, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem le_of_valuation_derivation_lem_210 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : aux_sym_4 w a ≠ 0) (i j : Fin 4) :
    w (aux_sym_68 D (aux_sym_425 ζ 2 a) i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
  have h1 := aux_sym_992 w ζ hζ
  have hb : ∀ i, aux_sym_425 ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [aux_sym_425]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : aux_sym_68 D (aux_sym_425 ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      aux_sym_68 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [aux_sym_68, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact aux_lem_31275 w a hn _ _

theorem le_of_valuation_derivation_lem_429 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : aux_sym_4 w a ≠ 0) (k : Fin 4) :
    w (4 * aux_sym_14 D (aux_sym_425 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have aux_sym_5070 : ∀ i, w (4 * e i) ≤ aux_sym_4 w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (le_of_valuation_lem_111 w δ ζ (a 3) h2 hap hζ h4) (aux_sym_3161 w a 3)
    · simp [he]
    · exact le_trans (le_of_valuation_lem_111 w δ ζ (a 1) h2 hap hζ h4) (aux_sym_3161 w a 1)
  have hb : ∀ i j l, w (4 * (e i * aux_sym_68 D (aux_sym_425 ζ 2 a) j l)) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ aux_sym_4 w a * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) :=
          mul_le_mul' (aux_sym_5070 i) (le_of_valuation_derivation_lem_210 D w a ζ hζ hD hn j l)
      _ = aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [aux_lem_2230]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem le_of_valuation_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : aux_sym_4 w a ≠ 0) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_425 ζ 2 a)) (aux_sym_2 D w a) := by
  have h1 := aux_sym_992 w ζ hζ
  have hnb : aux_sym_4 w (aux_sym_425 ζ 2 a) = aux_sym_4 w a := by
    simpa [aux_sym_78, aux_sym_389] using eq_of_valuation_lem_272 w a ζ hζ (2, false)
  have hk : ∀ k, aux_sym_6281 D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (aux_sym_9735 D w δ (aux_sym_425 ζ 2 a)) (aux_sym_2 D w a) := by
    intro k
    unfold aux_sym_6281
    refine le_trans (aux_le_lem_2428 (y := w (aux_sym_3 D δ (aux_sym_425 ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := of_derivation_lem_236 D δ a ζ hD k
      have hw : w (aux_sym_3 D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * aux_sym_14 D (aux_sym_425 ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            aux_sym_3 D δ (aux_sym_425 ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (le_of_valuation_derivation_lem_429 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact le_of_valuation_lem_65 w δ (aux_sym_425 ζ 2 a) k
  show Finset.univ.sup (aux_sym_6281 D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have h_step_3248 : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [h_step_3248]
  exact hk _

lemma eq_of_valuation_lem_65 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have aux_sym_6589 : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le aux_sym_6589 with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem eq_of_valuation_derivation_lem_258 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c)
    (hem : ¬ aux_sym w c < 1) : ∀ i, w (c i) = aux_sym_4 w c := by
  have hn : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have h_step_3470 := hr
  unfold aux_sym_644 at h_step_3470
  rw [if_neg hem] at h_step_3470
  obtain ⟨h_step_30052, hnb, _, _⟩ := h_step_3470
  have h_step_15944 : aux_sym w c = 1 := le_antisymm (le_of_valuation_lem_471 w c) (not_lt.mp hem)
  have h_step_39727 : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := (div_eq_one_iff_eq hn).mp h_step_15944
  have h_step_23490 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    unfold aux_sym at h_step_30052
    rw [aux_sym_1973] at h_step_30052
    exact (div_eq_one_iff_eq hn).mp h_step_30052
  have hb : w (aux_sym_246 c) < aux_sym_4 w c ^ 8 := by
    unfold aux_sym_5 at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 w c ^ 8 := hb
  have h_step_48799 : w (c 3 ^ 8 - c 2 ^ 8) < aux_sym_4 w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := eq_of_valuation_lem_65 w _ _ _ h_step_39727 hb01
  obtain ⟨h3, h2⟩ := eq_of_valuation_lem_65 w _ _ _ (by rw [max_comm]; exact h_step_23490) h_step_48799
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem le_of_valuation_derivation_lem_225 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D c)
    (aux_sym_2965 : ∀ i, w (c i) = aux_sym_4 w c) (hnb : aux_sym_5 w c < 1) (hmn : aux_sym_6281 D w δ c 2 < aux_sym_2 D w c) :
    w (aux_sym_2142 D δ c) ≤ aux_sym_2 D w c ^ 2 := by
  have hn : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have hnp : 0 < aux_sym_4 w c := zero_lt_iff.mpr hn
  have h_step_41701 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = aux_sym_4 w c := aux_sym_2965 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, h_step_23650⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_step_34578 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [h_step_23650, mul_zero])
  obtain ⟨A, h_step_37854⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have h_step_16362 : w (c 1) = w (c 3) * w h := by rw [h_step_23650, map_mul]
  have h_step_22799 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← h_step_16362, mul_one, aux_sym_2965 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [aux_sym_2965 0, aux_sym_2965 1]
      rw [h_step_37854, h_step_23650, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_step_34578)) e
  have h_step_8698 : A ^ 8 - 1 = aux_sym_246 c / (c 3 * h) ^ 8 := by
    unfold aux_sym_246; rw [h_step_37854, h_step_23650]; field_simp
  have h_step_41509 : A ^ 8 - 1 ≠ 0 := by
    rw [h_step_8698]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_step_34578))
    unfold aux_sym_246; exact sub_ne_zero.mpr hs.off.1
  have h_step_45589 : w (A ^ 8 - 1) < 1 := by
    have h_step_53955 := hnb
    unfold aux_sym_5 at h_step_53955
    rw [h_step_8698, map_div₀, map_pow, ← h_step_23650, aux_sym_2965 1]
    exact h_step_53955
  have h_step_20143 : aux_sym_2142 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : aux_sym_246 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold aux_sym_246; rw [h_step_37854, h_step_23650]; field_simp
    have hq : c 1 / c 3 = h := by rw [h_step_23650]; field_simp
    unfold aux_sym_2142 symbol lam aux_sym_68
    rw [hg, hq]
    unfold aux_sym_246
    rw [h_step_37854, h_step_23650, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ aux_sym_2 D w c := by
    have e : aux_sym_68 D c 3 1 = c 3 ^ 2 * D h := by
      unfold aux_sym_68; rw [h_step_23650, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := aux_lem_31275 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (aux_sym_2 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_step_73 : w (D (h * A)) ≤ aux_sym_2 D w c := by
    have e : aux_sym_68 D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold aux_sym_68; rw [h_step_37854, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := aux_lem_31275 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (aux_sym_2 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * aux_sym_2 D w c := by
    have h_step_14144 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(aux_sym_3 D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold aux_sym_3
      rw [aux_eq_lem_2520]
      simp only [Function.comp_apply]
      unfold aux_sym_68
      rw [h_step_37854, h_step_23650, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (aux_sym_3 D δ c 2) ≤ w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
      have e : w (aux_sym_3 D δ c 2) = aux_sym_6281 D w δ c 2 * aux_sym_4 w c ^ 3 := by
        unfold aux_sym_6281; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, h_step_22799, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have aux_sym_755 := le_of_valuation_lem_481 w δ hap (c 3) (h * A)
    have aux_sym_6595 := le_of_valuation_lem_481 w δ hap (c 3) h
    have aux_sym_5848 : w 2 ≤ 1 := h2.le
    have h_step_18870 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' aux_sym_5848 aux_sym_5848
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at aux_sym_755
    have h_step_12352 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
      rw [map_mul, map_mul, map_pow]
      have aux_sym_7472 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * aux_sym_2 D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' aux_sym_755 hT
        · rw [map_mul]; exact mul_le_mul' aux_sym_6595 h_step_73
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * aux_sym_2 D w c) :=
            mul_le_mul' (mul_le_mul' h_step_18870 le_rfl) (le_trans aux_sym_7472
              (mul_le_mul' (mul_le_mul' aux_sym_5848 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have aux_sym_3246 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * aux_sym_2 D w c) := by
      rw [h_step_14144]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_step_12352
    rw [map_mul, map_pow] at aux_sym_3246
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp aux_sym_3246
  have hbound := le_of_valuation_derivation_lem_5 D w δ hap h2 h_step_41701 ((aux_sym_9300 K F w δ h2 hap).2) h A h_step_34578 hA h_step_45589
    (aux_sym_2 D w c) hT hY
  rw [← h_step_20143, h_step_22799, one_mul] at hbound
  exact hbound

lemma le_of_valuation_derivation_lem_224 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : aux_sym_4 w a ≠ 0) (q : Fin 3 × Bool) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_78 a ζ q)) (aux_sym_2 D w a) := by
  obtain ⟨i, s⟩ := q
  have h_step_51285 : aux_sym_9735 D w δ (aux_sym_78 a ζ (i, s)) = aux_sym_9735 D w δ (aux_sym_425 ζ i a) := by
    cases s
    · simp only [aux_sym_78, aux_sym_389, Bool.false_eq_true, ite_false]
    · simp only [aux_sym_78, aux_sym_389, ite_true]
      exact eq_of_valuation_lem_466 w δ _
  rw [h_step_51285]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, eq_of_valuation_derivation_lem_182 D w δ a ζ]
    exact le_max_left _ _
  · exact le_of_valuation_derivation_lem_2 D w δ a ζ h2 hap hζ hD (le_of_valuation_lem_213 K F w δ ζ aux_sym_9300 h2 hap hζ) hn

lemma le_of_valuation_derivation_lem_256 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D c) (hr : aux_sym_644 D w δ c)
    (hem : ¬ aux_sym w c < 1) :
    w (aux_sym_2142 D δ c) ^ 2 ≤ max (max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c)) (aux_sym_2 D w c ^ 4) := by
  have aux_sym_2965 := eq_of_valuation_derivation_lem_258 D w δ c hs hr hem
  have h_step_3470 := hr
  unfold aux_sym_644 at h_step_3470
  rw [if_neg hem] at h_step_3470
  obtain ⟨_, hnb, _, hjm⟩ := h_step_3470
  have hmn : aux_sym_6281 D w δ c 2 < aux_sym_2 D w c := lt_of_le_of_lt (le_of_valuation_lem_65 w δ c 2) hjm
  have hE := le_of_valuation_derivation_lem_225 K F D w δ c aux_sym_9300 h2 hap hs aux_sym_2965 hnb hmn
  calc w (aux_sym_2142 D δ c) ^ 2 ≤ (aux_sym_2 D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = aux_sym_2 D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end IntermediateFieldValuationNs3


theorem eq_of_derivation_lem_182 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (h_step_24047 : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) (hn : ¬ aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_step_21241 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := aux_sym_78 a (algebraMap K F z) q with h_step_47321
  have hs : aux_sym_9970 D c := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have hnA : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  have hnc : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_zero_of_valuation_lem_12 _ _ hs.ne
  have hxd : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = aux_sym_2658 D (S.w d) (S.δ d) c :=
    ((h_step_24630 K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ ha q).2 h_step_29834).1
  have h_step_7327 : aux_sym (S.w d) c = 1 := le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp h_step_24047)
  have h_step_47027 := h_step_29834
  unfold aux_sym_644 at h_step_47027
  rw [if_neg h_step_24047] at h_step_47027
  obtain ⟨h_step_55669, h_step_9380, h_step_51996, h_step_18843⟩ := h_step_47027
  have h_step_4308 : ¬ ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have h_step_32437 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q') < 1 := aux_lt_lem_378 (by
      rw [eq_of_valuation_lem_215 _ _ H, map_one]; simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 hq')
    exact absurd (le_of_valuation_derivation_lem_286 (S.w d) a _ hζ h_step_21241 (ne_zero_of_valuation_lem_12 _ a ha.ne) q q' hs h_step_7327 h_step_55669 h_step_32437)
      (not_le.mpr h_step_51996)
  have h_step_16991 : aux_sym S.aux_sym_6643 c = 1 := by
    refine le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp fun h => ?_)
    have := aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 h
    rw [← eq_of_valuation_lem_215 _ _ H, h_step_7327] at this; exact lt_irrefl _ this
  have h_step_53090 : aux_sym_5 S.aux_sym_6643 c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := aux_lt_lem_85 aux_lem_7401 (aux_lem_3073 _ aux_sym_5944 _) h
    have h3 := aux_lem_5146 h_step_9380.le
    rw [eq_of_valuation_lem_481 _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.aux_sym_6643 4 ≤ 1 := by
    have aux_sym_755 : (4 : F) = 2 * 2 := by norm_num
    rw [aux_sym_755, map_mul]; exact mul_le_one' h2.le h2.le
  have h_step_39270 : aux_sym_7 D S.aux_sym_6643 c = aux_sym_2 D S.aux_sym_6643 c ^ 4 := by
    unfold aux_sym_7
    rw [h_step_53090, h_step_16991]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := eq_of_valuation_derivation_lem_30 (D := D) S.aux_sym_6643 a _ hζ hD q
  have h_step_26744 : L (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ≤ L (aux_sym_2 D S.aux_sym_6643 a) := by
    have e1 := IntermediateFieldValuationNs3.le_of_valuation_derivation_lem_224 K F D S.aux_sym_6643 S.δ0 a _ aux_sym_9300 h2 S.aux_sym_1668 hζ hD hnA q
    have e2 := le_of_valuation_lem_407 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' c hnc
    have aux_sym_7858 : L (aux_sym_9735 D S.aux_sym_6643 (S.δ d) c) ≤ L (aux_sym_2 D S.aux_sym_6643 c) := by
      rw [← eq_of_valuation_lem_127 _ _ H, ← eq_of_valuation_lem_156 _ _ H]; exact aux_lem_5146 h_step_18843.le
    rw [hep] at e2 aux_sym_7858
    have h_step_46257 : S.aux_sym_6643 8 ≤ 1 := (lt_of_valuation_lem_19 _ h2).le
    refine le_trans (aux_lem_5146 e1) ?_
    rw [aux_eq_lem_4190]; refine max_le ?_ le_rfl
    refine le_trans (aux_lem_5146 e2) ?_
    rw [aux_eq_lem_4190]; exact max_le aux_sym_7858 (aux_lem_5146 (mul_le_of_le_one_left zero_le h_step_46257))
  have aux_sym_9959 := IntermediateFieldValuationNs3.le_of_valuation_derivation_lem_256 K F D (S.w d) (S.δ d) c aux_sym_9300 h_step_38452 (S.ap d) hs h_step_29834 h_step_24047
  have aux_sym_4384 : L (aux_sym_2 D (S.w d) c ^ 4) = L (aux_sym_2 D S.aux_sym_6643 a) ^ 4 := by
    rw [map_pow, eq_of_valuation_lem_156 _ _ H, hep]
  have hB : L (aux_sym_7 D (S.w d) c) = L (aux_sym_2 D S.aux_sym_6643 a) ^ 4 := by
    rw [eq_of_valuation_lem_36 _ _ H, h_step_39270, map_pow, hep]
  have hA : L ((aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ≤ L (aux_sym_2 D S.aux_sym_6643 a) ^ 4 := by
    have e := aux_lem_5146 h_step_51996.le
    rw [eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, hep] at e
    rw [map_pow, map_mul, eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, hep]
    calc (L (aux_sym_6 D S.aux_sym_6643 c) * L (aux_sym_2 D S.aux_sym_6643 a)) ^ 2 ≤ (L (aux_sym_2 D S.aux_sym_6643 a) * L (aux_sym_2 D S.aux_sym_6643 a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (aux_sym_2 D S.aux_sym_6643 a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (aux_sym_2142 D (S.δ d) c) ^ 2) ≤ L (aux_sym_2 D S.aux_sym_6643 a) ^ 4 := by
    refine le_trans (aux_lem_5146 aux_sym_9959) ?_
    rw [aux_eq_lem_4190, aux_eq_lem_4190, hB, aux_sym_4384]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold aux_sym_5675
  rw [dif_neg h_step_12408, dif_neg h_step_4308]
  apply aux_eq_lem_9367
  rw [map_pow, aux_eq_lem_4190, max_eq_left h_step_26744]
  unfold aux_sym_2658
  rw [if_pos (by rw [h_step_7327, one_pow]; exact h_step_9380), aux_eq_lem_4190, aux_eq_lem_4190, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma eq_zero_of_valuation_lem_5 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma le_of_valuation_lem_454 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma le_of_valuation_lem_72 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, eq_zero_of_valuation_lem_5 w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_valuation_lem_454 w δ hap))
  rw [Valuation.map_neg]; exact h

lemma le_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_of_valuation_lem_72 w δ hap) (le_max_right _ _)

lemma le_of_valuation_lem_9 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma le_of_valuation_lem_205 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_step_41701 : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := le_of_valuation_lem_9 w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, aux_sym_992 w ζ hζ, one_pow, mul_one] at hp
  have h_step_21241 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_valuation_lem_72 w δ hap) hp)
  rw [map_mul, map_mul, map_pow, aux_sym_992 w ζ hζ, one_pow, mul_one, aux_sym_1230] at h_step_21241
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := h_step_21241
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr h_step_41701)

lemma le_of_valuation_lem_439 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (u v : F) (aux_sym_6589 : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u aux_sym_6589] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr aux_sym_6589))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma le_of_valuation_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : aux_sym_4 w c ≠ 0) (hu : ∀ i, w (c i) = aux_sym_4 w c)
    (i j k : Fin 4) : w (aux_sym_68 D c i j / c k ^ 2) ≤ aux_sym_2 D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact aux_lem_31275 w c hN i j

lemma le_of_valuation_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : w 2 ≤ 1) (h_step_41701 : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hu : ∀ i, w (c i) = aux_sym_4 w c) :
    w (aux_sym_2142 D δ c) ≤ aux_sym_2 D w c * max (aux_sym_6281 D w δ c 2) (aux_sym_2 D w c) := by
  have aux_sym_8036 := hs.ne
  have hN : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c aux_sym_8036
  have hbe : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have two : (2 : F) ≠ 0 := fun h => h_step_41701 (by rw [h, map_zero])
  have hG : aux_sym_246 c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [aux_sym_246]; field_simp
  have h_step_12033 : D (c 1 / c 3) = aux_sym_68 D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [aux_sym_68, smul_eq_mul]; field_simp
  have h_step_14152 : D (c 0 / c 3) = aux_sym_68 D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [aux_sym_68, smul_eq_mul]; field_simp
  have h_step_30293 : D (aux_sym_246 c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : aux_sym_2142 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (aux_sym_246 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (aux_sym_246 c / c 3 ^ 8)) := by
    unfold aux_sym_2142 symbol
    generalize δ (aux_sym_246 c / c 3 ^ 8) = aux_sym_3888
    generalize D (aux_sym_246 c / c 3 ^ 8) = finrankDef_59
    generalize δ (c 1 / c 3) = aux_sym_8322
    generalize D (c 1 / c 3) = aux_sym_2073
    field_simp
    try ring
  have aux_sym_4220 : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have aux_sym_10634 : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have aux_sym_4735 : w (δ (aux_sym_246 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := le_of_valuation_lem_9 w δ hap (c 0 / c 3) 7
    have p2 := le_of_valuation_lem_9 w δ hap (c 1 / c 3) 7
    have s := le_of_valuation_lem w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, aux_sym_4220, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, aux_sym_10634, one_pow, mul_one] at p2
    rw [map_pow, map_pow, aux_sym_4220, aux_sym_10634, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have aux_sym_2947 := le_of_valuation_lem_439 w δ hap (c 0) (c 3) h3
  have aux_sym_3652 := le_of_valuation_lem_439 w δ hap (c 1) (c 3) h3
  rw [aux_sym_4220, mul_one] at aux_sym_2947
  rw [aux_sym_10634, mul_one] at aux_sym_3652
  have hQ : δ (aux_sym_246 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (aux_sym_246 c / c 3 ^ 8) =
      (δ (aux_sym_246 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (aux_sym_68 D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (aux_sym_68 D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (aux_sym_68 D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * aux_sym_3 D δ c 2 / c 3 ^ 3 := by
    rw [h_step_30293, h_step_14152, h_step_12033]
    unfold aux_sym_3
    rw [aux_eq_lem_2520]
    simp only [Function.comp, aux_sym_68]
    generalize δ (aux_sym_246 c / c 3 ^ 8) = aux_sym_3888
    generalize δ (c 0 / c 3) = aux_sym_3501
    generalize δ (c 1 / c 3) = aux_sym_8322
    field_simp
    ring
  have h_step_44815 := le_of_valuation_derivation_lem_32 (D := D) w c hN hu 3 1 3
  have h_step_39513 := le_of_valuation_derivation_lem_32 (D := D) w c hN hu 3 0 3
  have h_step_21241 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (aux_sym_6281 D w δ c 2) (aux_sym_2 D w c) with hM
  have h_step_30724 : aux_sym_2 D w c ≤ M := le_max_right _ _
  have hQb : w (δ (aux_sym_246 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (aux_sym_246 c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' aux_sym_4735 (le_trans h_step_44815 h_step_30724)
    · rw [map_mul, map_mul, map_pow, aux_sym_4220, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le h_step_21241) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' aux_sym_2947 (le_trans h_step_44815 h_step_30724)
      · rw [map_mul]; exact mul_le_mul' aux_sym_3652 (le_trans h_step_39513 h_step_30724)
    · rw [map_div₀, map_mul, map_mul, map_pow, aux_sym_4220, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have aux_sym_6910 : w (lam D c) ≤ aux_sym_2 D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact aux_lem_31275 w c hN 3 1
  have hq : w (δ (aux_sym_246 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (aux_sym_246 c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr h_step_41701), mul_comm M]; exact hQb
  exact mul_le_mul' aux_sym_6910 hq

lemma eq_of_valuation_lem_110 {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma eq_of_derivation_lem_404 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (h_step_21322 : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    aux_sym_68 D b i j = t i * t j * aux_sym_68 D a (π i) (π j) := by
  simp only [aux_sym_68, hb, Derivation.leibniz, h_step_21322, smul_eq_mul, mul_zero, add_zero]
  ring

lemma eq_of_valuation_derivation_lem_331 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (h_step_21322 : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : aux_sym_4 w b = aux_sym_4 w a) : aux_sym_2 D w b = aux_sym_2 D w a := by
  have hw : ∀ i j, w (aux_sym_68 D b i j) = w (aux_sym_68 D a (π i) (π j)) := by
    intro i j
    rw [eq_of_derivation_lem_404 a b t π h_step_21322 hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (aux_sym_68 D a q.1 q.2) = w (aux_sym_68 D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma eq_zero_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, aux_sym_425 ζ i a j = t j * a (π j) := by
  have h1 := aux_sym_992 w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [aux_sym_425]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [aux_sym_425]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [aux_sym_425, hD, h1]

lemma eq_of_valuation_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  have hf : aux_sym_2 D w (aux_sym_425 ζ q.1 a) = aux_sym_2 D w a := by
    obtain ⟨t, π, hπ, h_step_21322, hwt, hb⟩ := eq_zero_of_valuation_derivation_lem_14 D w ζ hζ hD a q.1
    refine eq_of_valuation_derivation_lem_331 w a _ t π hπ h_step_21322 hwt hb ?_
    have := eq_of_valuation_lem_272 w a ζ hζ (q.1, false)
    simpa [aux_sym_78, aux_sym_389] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [aux_sym_78, aux_sym_389] using hf
  · simp only [aux_sym_78, aux_sym_389, ite_true]; rw [eq_of_valuation_lem_145]; exact hf

lemma eq_of_derivation_lem_95 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D a (fun j => e j + f j) k = aux_sym_14 D a e k + aux_sym_14 D a f k := by
  rw [aux_lem_2230, aux_lem_2230, aux_lem_2230]; ring

lemma le_of_valuation_lem_191 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
    (h_step_21241 : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [aux_sym_1230, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le h_step_21241
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma le_of_valuation_derivation_lem_343 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : aux_sym_4 w b ≠ 0)
    (hnA : aux_sym_4 w b = aux_sym_4 w a) (hep : aux_sym_2 D w b = aux_sym_2 D w a)
    (aux_sym_2099 : w (aux_sym_14 D b e' k) = w (aux_sym_14 D a (δ ∘ a) k'))
    (h_step_1806 : ∀ j, w (4 * (δ (b j) - e' j)) ≤ aux_sym_4 w b) :
    aux_sym_6281 D w δ a k' ≤ max (aux_sym_6281 D w δ b k) (aux_sym_2 D w a) := by
  have e1 : aux_sym_3 D δ b k = 4 * aux_sym_14 D b e' k + 4 * aux_sym_14 D b (fun j => δ (b j) - e' j) k := by
    unfold aux_sym_3
    rw [← mul_add, ← eq_of_derivation_lem_95]
    congr 2
    funext j
    simp
  have hb : w (4 * aux_sym_14 D b (fun j => δ (b j) - e' j) k) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
    rw [aux_lem_2230]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * aux_sym_68 D b j l) ≤ aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ aux_sym_4 w b * (aux_sym_2 D w b * aux_sym_4 w b ^ 2) := mul_le_mul' (h_step_1806 i) (aux_lem_31275 w b hN j l)
        _ = aux_sym_2 D w b * aux_sym_4 w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (aux_sym_3 D δ a k') ≤ max (w (aux_sym_3 D δ b k)) (aux_sym_2 D w b * aux_sym_4 w b ^ 3) := by
    have e2 : aux_sym_3 D δ a k' = 4 * (aux_sym_14 D a (δ ∘ a) k') := rfl
    have aux_sym_7858 : w (aux_sym_3 D δ a k') = w (aux_sym_3 D δ b k - 4 * aux_sym_14 D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, aux_sym_2099]
    rw [aux_sym_7858]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold aux_sym_6281
  rw [← hnA, ← hep]
  exact aux_le_lem_2428 (pow_ne_zero _ hN) ha

lemma le_of_valuation_derivation_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h_step_21241 : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (h_step_29547 : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : aux_sym_4 w b ≠ 0) (hnA : aux_sym_4 w b = aux_sym_4 w a)
    (hep : aux_sym_2 D w b = aux_sym_2 D w a)
    (aux_sym_2099 : ∀ k, w (aux_sym_14 D b (fun j => t j * δ (a (π j))) (π k)) = w (aux_sym_14 D a (δ ∘ a) k)) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ b) (aux_sym_2 D w a) := by
  refine Finset.sup_le fun k _ => le_trans (le_of_valuation_derivation_lem_343 w δ a b _ (π k) k hN hnA hep
    (aux_sym_2099 k) ?_) (max_le_max (le_of_valuation_lem_65 w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (le_of_valuation_lem_191 w δ hap h_step_21241 (t j) (a (π j)) (hwt j) (h_step_29547 j)) ?_
  rw [hnA]; exact aux_sym_3161 w a _

lemma le_of_valuation_derivation_lem_268 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : w 2 ≤ 1) (h_step_41701 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : aux_sym_4 w a ≠ 0)
    (q : Fin 3 × Bool) : aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_78 a ζ q)) (aux_sym_2 D w a) := by
  have h1 := aux_sym_992 w ζ hζ
  have h_step_21241 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (le_of_valuation_lem_454 w δ hap) _) (by rw [← aux_sym_1230]; exact h_step_21241)
  have h_step_8037 := le_of_valuation_lem_205 w δ hap ζ hζ h_step_41701
  obtain ⟨i, s⟩ := q
  have hnA : aux_sym_4 w (aux_sym_425 ζ i a) = aux_sym_4 w a := by
    have := eq_of_valuation_lem_272 w a ζ hζ (i, false)
    simpa [aux_sym_78, aux_sym_389] using this
  have hep : aux_sym_2 D w (aux_sym_425 ζ i a) = aux_sym_2 D w a := by
    have := eq_of_valuation_derivation_lem_18 (D := D) w a ζ hζ hD (i, false)
    simpa [aux_sym_78, aux_sym_389] using this
  have hN' : aux_sym_4 w (aux_sym_425 ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_425 ζ i a)) (aux_sym_2 D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine le_of_valuation_derivation_lem_66 w δ hap h_step_21241 a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [aux_sym_425]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply eq_of_valuation_lem_110 w _ _ (1) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (-1) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
    · refine le_of_valuation_derivation_lem_66 w δ hap h_step_21241 a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [aux_sym_425]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply eq_of_valuation_lem_110 w _ _ (1) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (-1) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (ζ) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (-ζ) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (ζ ^ 2) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
        | (apply eq_of_valuation_lem_110 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_425, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [aux_sym_78, aux_sym_389] using hf
  · simp only [aux_sym_78, aux_sym_389, ite_true]; rw [eq_of_valuation_lem_466]; exact hf

lemma aux_eq_lem_2564 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (aux_lt_lem_85 hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (aux_lt_lem_85 hy hx h1))

lemma eq_of_valuation_lem_194 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : aux_sym_4 w b ≠ 0) (he : aux_sym w b = 1) (hn : aux_sym_5 w b < 1) :
    w (b 0) = aux_sym_4 w b ∧ w (b 1) = aux_sym_4 w b := by
  unfold aux_sym at he
  unfold aux_sym_5 aux_sym_246 at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have h_step_21241 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have h_step_21241 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem eq_of_derivation_lem_43 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (h_step_24047 : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) (hn : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (ht : ¬ aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_43454 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have hxd : aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) =
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) :=
    ((h_step_24630 K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ ha q).2 h_step_29834).1
  set c := aux_sym_78 a (algebraMap K F z) q with h_step_47321
  have h_step_3918 := ne_zero_of_valuation_lem_12 (S.w d) c hs.ne
  have h_step_47027 := h_step_29834
  unfold aux_sym_644 at h_step_47027
  rw [if_neg h_step_24047] at h_step_47027
  obtain ⟨aux_sym_6612, r1, r2, aux_sym_1252⟩ := h_step_47027
  have e1 : aux_sym (S.w d) c = 1 := le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp h_step_24047)
  have u1 := eq_of_valuation_lem_194 (S.w d) c h_step_3918 e1 r1
  have aux_sym_8753 := eq_of_valuation_lem_194 (S.w d) (aux_sym_648 c) (by rw [aux_sym_1973]; exact h_step_3918) aux_sym_6612
    (by rw [eq_of_valuation_lem_256 _ _ hs.eq]; exact r1)
  rw [aux_sym_1973] at aux_sym_8753
  have hud : ∀ i, S.w d (c i) = aux_sym_4 (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact aux_sym_8753.1
    · exact aux_sym_8753.2
  have hu0 : ∀ i, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c := fun i =>
    aux_eq_lem_2564 (aux_sym_5944 _) (aux_lem_4718 _ aux_sym_5944 c) (by rw [← H, hud, eq_of_valuation_lem_484 _ _ H])
  have hua : ∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := by
    obtain ⟨t, π, hπ, h_step_21322, hwt, hb⟩ := eq_zero_of_valuation_derivation_lem_14 D S.aux_sym_6643 _ hζ hD a q.1
    have hf : ∀ j, S.aux_sym_6643 (aux_sym_425 (algebraMap K F z) q.1 a j) = aux_sym_4 S.aux_sym_6643 a := by
      rw [← eq_of_valuation_lem_272 S.aux_sym_6643 a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [h_step_47321, aux_sym_78, aux_sym_389, ite_true, aux_eq_lem_9602, aux_sym_1322] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have h_step_42566 := ne_zero_of_valuation_lem_12 S.aux_sym_6643 a ha.ne
  have h_step_4308 : ¬ ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [iff_of_valuation_lem_23 S.aux_sym_6643 a _ hζ h_step_42566] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) = max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675
    rw [dif_neg h_step_12408, dif_neg h_step_4308]
  have h_step_28261 : aux_sym_2 D S.aux_sym_6643 c = aux_sym_2 D S.aux_sym_6643 a := eq_of_valuation_derivation_lem_18 S.aux_sym_6643 a _ hζ hD q
  have h_step_50825 : aux_sym_2 D (S.w d) c = aux_sym_2 D (S.w d) a := eq_of_valuation_derivation_lem_18 (S.w d) a _ hζ hD q
  have h_step_12799 : L (aux_sym_2 D (S.w d) c) = L (aux_sym_2 D S.aux_sym_6643 a) := by rw [eq_of_valuation_lem_156 _ _ H, h_step_28261]
  have h_step_25884 : L (aux_sym_6 D (S.w d) c) = L (aux_sym_2 D S.aux_sym_6643 a) := by
    apply le_antisymm
    · rw [← h_step_12799]; exact aux_lem_5146 r2.le
    · rw [eq_of_valuation_lem_374 _ _ H, ← h_step_28261]; exact aux_lem_5146 (not_lt.mp ht)
  have h_step_4516 : aux_sym_9735 D (S.w d) (S.δ d) a ≤ aux_sym_2 D (S.w d) a := by
    refine le_trans (le_of_valuation_derivation_lem_268 (S.w d) (S.δ d) (S.ap d) h_step_38452.le h_step_43454 a _ hζ hD
      (ne_zero_of_valuation_lem_12 _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← h_step_50825]; exact aux_sym_1252.le
  have h_step_5664 : L (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ≤ L (aux_sym_2 D S.aux_sym_6643 a) := by
    have e := le_of_valuation_lem_407 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' a h_step_42566
    have h_step_21241 : S.aux_sym_6643 8 ≤ 1 := (lt_of_valuation_lem_19 S.aux_sym_6643 h2).le
    refine le_trans (aux_lem_5146 e) ?_
    rw [aux_eq_lem_4190]
    refine max_le ?_ (aux_lem_5146 (mul_le_of_le_one_left zero_le h_step_21241))
    rw [← eq_of_valuation_lem_127 _ _ H, ← eq_of_valuation_lem_156 _ _ H]
    exact aux_lem_5146 h_step_4516
  have h_step_11819 : S.w d (aux_sym_2142 D (S.δ d) c) ≤ aux_sym_2 D (S.w d) c * aux_sym_2 D (S.w d) c := by
    refine le_trans (le_of_valuation_derivation_lem_33 (S.w d) (S.δ d) (S.ap d) h_step_38452.le h_step_43454 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (le_of_valuation_lem_65 _ _ _ 2) aux_sym_1252.le) le_rfl) _
  have hzu : aux_sym_2658 D (S.w d) (S.δ d) c ≤ aux_sym_2 D (S.w d) c ^ 4 := by
    have aux_sym_755 : aux_sym_2 D (S.w d) c ^ 4 = (aux_sym_2 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold aux_sym_2658
    refine max_le (max_le ?_ ?_) ?_
    · rw [aux_sym_755]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold aux_sym_7
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (aux_sym_5 (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc aux_sym_5 (S.w d) c ^ 2 = aux_sym_5 (S.w d) c * aux_sym_5 (S.w d) c := sq _
          _ ≤ aux_sym_5 (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = aux_sym_5 (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [aux_sym_755]; exact pow_le_pow_left₀ zero_le h_step_11819 2
      · exact zero_le
  have h_step_8231 : (aux_sym_6 D (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2 ≤ aux_sym_2658 D (S.w d) (S.δ d) c := by
    unfold aux_sym_2658; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply aux_eq_lem_9367
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (aux_lem_5146 hzu) ?_
    rw [map_pow, map_pow, h_step_12799, aux_eq_lem_4190, max_eq_left h_step_5664]
  · refine le_trans ?_ (aux_lem_5146 h_step_8231)
    rw [map_pow, map_pow, aux_eq_lem_4190, max_eq_left h_step_5664, map_mul, h_step_25884, h_step_12799, ← sq, ← pow_mul]

theorem of_valuation_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : aux_sym_49 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : aux_sym_49 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem eq_of_derivation_lem_386 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    aux_sym_68 D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold aux_sym_68; field_simp [hc i, hc j]

theorem eq_of_valuation_derivation_lem_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c)
    (ht : aux_sym_6 D w c < aux_sym_2 D w c) : w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
  set N := aux_sym_4 w c with h_step_50861
  have hN : N ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := aux_sym_2 D w c with hE
  have h_step_4308 : 0 < E := zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [eq_of_derivation_lem_386 D c hs.ne i j, map_mul, map_mul, aux_sym_3246 i, aux_sym_3246 j, sq]
  have small : ∀ i j, w (aux_sym_68 D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← aux_sym_7039, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have aux_sym_7269 : ∀ i j, w (x j - x i) < E → w (aux_sym_68 D c i j) < E * N ^ 2 := by
    intro i j h
    rw [aux_sym_7039, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold aux_sym_6 at this
    rwa [div_lt_iff₀ hN2] at this
  have aux_sym_3145 := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (aux_lem_31275 w c hN 1 3) ?_
  by_contra h_step_14754
  rw [not_le] at h_step_14754
  have h13 := small 1 3 h_step_14754
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact aux_sym_3145) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact h_step_4308
  have h_step_1925 : ∀ i j, w (aux_sym_68 D c i j) < E * N ^ 2 := by
    intro i j
    apply aux_sym_7269
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
  have h_step_42209 : E * N ^ 2 = w (aux_sym_68 D c p.1 p.2) := by
    rw [hE]; unfold aux_sym_2; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (h_step_42209 ▸ h_step_1925 p.1 p.2)

theorem eq_of_derivation_lem_462 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : aux_sym_9970 D c) : aux_sym_246 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold aux_sym_246
  field_simp
  linear_combination hs.eq

theorem lt_of_valuation_lem_141 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem lt_of_valuation_lem_22 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (h_step_21241 : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have aux_sym_4613 : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have aux_sym_9858 : w (B ^ 4 - 1) < 1 := lt_of_valuation_lem_141 w h2 _ (aux_sym_4613 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact h_step_21241)
  have s2 : w (B ^ 2 - 1) < 1 := lt_of_valuation_lem_141 w h2 _ (aux_sym_4613 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact aux_sym_9858)
  have s1 : w (B - 1) < 1 := lt_of_valuation_lem_141 w h2 _ (by simpa using aux_sym_4613 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, aux_sym_9858⟩

theorem eq_of_derivation_lem_691 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (h_step_15702 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← eq_of_derivation_lem_462 D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold aux_sym_246; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with h_step_14542
  set h := c 1 / c 3 with h_step_3438
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have aux_sym_8602 : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_step_3438]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have h_step_5815 : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have aux_sym_6910 : lam D c = D h / h := by
    unfold lam aux_sym_68
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : aux_sym_246 c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← eq_of_derivation_lem_462 D c hs]; field_simp
  unfold aux_sym_2142
  rw [eq_of_derivation_lem_462 D c hs, ← h_step_14542, ← h_step_3438, aux_sym_6910, hbe, hc1]
  unfold symbol
  rw [h_step_5815]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = aux_sym_1602
  generalize δ B = h_step_10505
  generalize D h = aux_sym_5554
  generalize D B = aux_sym_2374
  field_simp
  ring

theorem eq_of_derivation_lem_748 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ c 0 = 4 * (δ (c 1) * aux_sym_68 D c 2 3 - δ (c 2) * aux_sym_68 D c 1 3 + δ (c 3) * aux_sym_68 D c 1 2) ∧
    aux_sym_3 D δ c 1 = 4 * (δ (c 0) * aux_sym_68 D c 2 3 - δ (c 2) * aux_sym_68 D c 0 3 + δ (c 3) * aux_sym_68 D c 0 2) ∧
    aux_sym_3 D δ c 2 = 4 * (δ (c 0) * aux_sym_68 D c 1 3 - δ (c 1) * aux_sym_68 D c 0 3 + δ (c 3) * aux_sym_68 D c 0 1) ∧
    aux_sym_3 D δ c 3 = 4 * (δ (c 0) * aux_sym_68 D c 1 2 - δ (c 1) * aux_sym_68 D c 0 2 + δ (c 2) * aux_sym_68 D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold aux_sym_3; rw [aux_lem_2230]; rfl)

theorem eq_of_derivation_lem_119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = aux_sym_3 D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with h_step_14542
  set h := c 1 / c 3 with h_step_3438
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have aux_sym_8602 : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_step_3438]; field_simp
  have aux_sym_514 : c 2 = B * c 3 := by rw [h_step_14542]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have aux_sym_8433 : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [aux_sym_514, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(eq_of_derivation_lem_748 D δ c).1]
  unfold aux_sym_68
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = aux_sym_7858 at *
  generalize δ h = aux_sym_1602
  generalize δ B = h_step_10505
  rw [hD1, aux_sym_8433]
  clear_value B h
  rw [hc1, aux_sym_514]
  generalize D h = aux_sym_5554
  generalize D B = aux_sym_2374
  generalize D (c 3) = aux_sym_753
  field_simp
  ring

theorem of_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * aux_sym_3 D δ c 1 - c 1 ^ 7 * aux_sym_3 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        aux_sym_68 D c 2 3 := by
  rw [(eq_of_derivation_lem_748 D δ c).1, (eq_of_derivation_lem_748 D δ c).2.1]
  unfold aux_sym_68
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem of_derivation_lem_173 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * aux_sym_3 D δ c 2 + c 2 ^ 7 * aux_sym_3 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        aux_sym_68 D c 1 3 := by
  rw [(eq_of_derivation_lem_748 D δ c).1, (eq_of_derivation_lem_748 D δ c).2.2.1]
  unfold aux_sym_68
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem of_derivation_lem_128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * aux_sym_3 D δ c 3 + c 3 ^ 7 * aux_sym_3 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        aux_sym_68 D c 1 2 := by
  rw [(eq_of_derivation_lem_748 D δ c).1, (eq_of_derivation_lem_748 D δ c).2.2.2]
  unfold aux_sym_68
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem eq_of_derivation_lem_400 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : aux_sym_9970 D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = aux_sym_68 D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold aux_sym_68
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem eq_of_valuation_derivation_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < aux_sym_4 w c ^ 8)
    (hj1 : aux_sym_9735 D w δ c ≤ aux_sym_2 D w c) (hj2 : aux_sym_2 D w c ≤ aux_sym_9735 D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (aux_sym_3 D δ c 0) = aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
  set N := aux_sym_4 w c with h_step_3918
  have hN : N ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have aux_sym_4271 : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have aux_sym_8366 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := aux_sym_2 D w c with h_step_24047
  have hE : 0 < E := zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 w c hs)
  have h_step_29946 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with h_step_15412
  have aux_sym_7842 : w (aux_sym_3 D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (le_of_valuation_lem_65 w δ c 0) hj1
    unfold aux_sym_6281 at this
    rwa [div_le_iff₀ aux_sym_4271] at this
  refine le_antisymm aux_sym_7842 ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * aux_sym_3 D δ c m + s * aux_sym_3 D δ c 0 = σ * aux_sym_68 D c i j → aux_sym_6281 D w δ c m < E := by
    intro m s i j h_step_40547 e
    have h0 : w (c 0 ^ 7 * aux_sym_3 D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * aux_sym_3 D δ c m = σ * aux_sym_68 D c i j - s * aux_sym_3 D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (aux_sym_68 D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (aux_lem_31275 w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ h_step_29946
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, h_step_40547]; exact mul_lt_mul_of_pos_left hlt aux_sym_8366
    rw [map_mul, map_pow, aux_sym_3246 0] at h0
    unfold aux_sym_6281
    rw [div_lt_iff₀ aux_sym_4271]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, aux_sym_3246 1])
    (by rw [← of_derivation_lem_43 D δ c hX hY]; ring)
  have aux_sym_1112 := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, aux_sym_3246 2]) (of_derivation_lem_173 D δ c hX hY)
  have aux_sym_9946 := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, aux_sym_3246 3]) (of_derivation_lem_128 D δ c hX hY)
  have m0 : aux_sym_6281 D w δ c 0 < E := by
    unfold aux_sym_6281; rw [div_lt_iff₀ aux_sym_4271]; exact hlt
  have : aux_sym_9735 D w δ c < E := by
    unfold aux_sym_9735
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact aux_sym_1112
    · exact aux_sym_9946
  exact absurd hj2 (not_le.mpr this)

theorem eq_of_valuation_derivation_lem_103 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (hs : aux_sym_9970 D c)
    (aux_sym_3246 : ∀ i, w (c i) = aux_sym_4 w c) (hnb : aux_sym_5 w c < 1) (ht : aux_sym_6 D w c < aux_sym_2 D w c)
    (hj1 : aux_sym_9735 D w δ c ≤ aux_sym_2 D w c) (hj2 : aux_sym_2 D w c ≤ aux_sym_9735 D w δ c) :
    w (aux_sym_2142 D δ c) = aux_sym_2 D w c ^ 2 := by
  obtain ⟨aux_sym_6736, aux_sym_7689⟩ := aux_sym_9300 K F w δ h2 hap
  have h_step_15702 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_step_21662 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := aux_sym_4 w c with h_step_3918
  have hN : N ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have h_step_16365 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := aux_sym_2 D w c with h_step_24047
  have hE : 0 < E := zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have h_step_32377 : w (c 2 / c 3) = 1 := by rw [map_div₀, aux_sym_3246, aux_sym_3246, div_self hN]
  have h_step_21191 : w (c 1 / c 3) = 1 := by rw [map_div₀, aux_sym_3246, aux_sym_3246, div_self hN]
  have h_step_48128 : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← eq_of_derivation_lem_462 D c hs, map_div₀, map_pow, aux_sym_3246 3]
    exact hnb
  obtain ⟨hB1, aux_sym_5852⟩ := lt_of_valuation_lem_22 w h2 _ h_step_32377 h_step_48128
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (aux_sym_7689 _ hB1) (max_lt ?_ (max_lt h4 h_step_48128))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, h_step_32377, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have h_step_8279 : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, aux_sym_3246]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have aux_sym_2418 : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (h_step_8279 0).le (h_step_8279 1).le)) (not_lt.mp hP')
    have hb : aux_sym_246 c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold aux_sym_246; ring
    have h_step_53852 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [aux_sym_2418, map_mul, h_step_8279]; exact mul_lt_of_lt_one_left (h_step_16365 4) h2
    have : aux_sym_5 w c = 1 := by
      unfold aux_sym_5
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ h_step_53852, aux_sym_2418, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (h_step_8279 0).le (h_step_8279 2).le)
  have h_step_51153 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (h_step_8279 0).le (h_step_8279 3).le)) (h_step_8279 1).le))
      (h_step_8279 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (h_step_16365 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra aux_sym_7719
    have aux_sym_755 := le_antisymm h_step_51153 (not_lt.mp aux_sym_7719)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, aux_sym_755, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (h_step_16365 8) h2)
      rw [map_mul, aux_sym_755, h_step_8279, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ h_step_15702]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, h_step_8279, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (h_step_16365 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := aux_sym_6736 c hs.eq
    rw [← h_step_3918] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (h_step_16365 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have h_step_40315 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, h_step_40315, h_step_40315, h_step_40315, h_step_40315] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h_step_21662
  have hm0 := eq_of_valuation_derivation_lem_90 D w δ c hs aux_sym_3246 hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [eq_of_derivation_lem_400 D c hs 1, map_div₀, map_mul, aux_sym_3246, aux_sym_3246,
      show aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 by unfold aux_sym_68; ring, Valuation.map_neg,
      eq_of_valuation_derivation_lem_246 D w c hs aux_sym_3246 ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_step_55348 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [eq_of_derivation_lem_400 D c hs 2, map_div₀, map_mul, aux_sym_3246, aux_sym_3246, ← sq,
      div_le_iff₀ (h_step_16365 2)]
    exact aux_lem_31275 w c hN 3 2
  have aux_sym_5952 : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [eq_of_derivation_lem_119 D δ c hs]
    have h_step_7688 : w (aux_sym_3 D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, aux_sym_3246, aux_sym_3246, aux_sym_3246, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, h_step_32377, aux_sym_3246, one_mul] at this
    have aux_sym_5187 : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, h_step_21191, aux_sym_3246, one_mul] at this
    have h_step_1806 : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have aux_sym_8407 : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, aux_sym_3246, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have aux_sym_6691 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, aux_sym_3246]
        refine mul_le_mul' ?_ h_step_55348
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact aux_sym_5187
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le aux_sym_8407 aux_sym_6691)) _
        _ = w 8 * E := by rw [aux_sym_1230]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (lt_of_valuation_lem_19 w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (h_step_7688 ▸ h_step_1806), h_step_7688]
  rw [eq_of_derivation_lem_691 D δ c hs h_step_15702]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, h_step_32377, aux_sym_5952, h_step_21191, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, h_step_21191, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt aux_sym_5852 hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem eq_of_derivation_lem_781 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    aux_sym_68 D c i j = u i * u j * aux_sym_68 D a (π i) (π j) := by
  unfold aux_sym_68
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem eq_of_valuation_derivation_lem_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : aux_sym_4 w c = aux_sym_4 w a) : aux_sym_2 D w c = aux_sym_2 D w a := by
  have e : ∀ i j, w (aux_sym_68 D c i j) = w (aux_sym_68 D a (π i) (π j)) := fun i j => by
    rw [eq_of_derivation_lem_781 D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (aux_sym_68 D a p.1 p.2) = w (aux_sym_68 D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem aux_eq_lem_1244 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    aux_sym_425 ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [aux_sym_425]

theorem aux_eq_lem_12436 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    aux_sym_425 ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [aux_sym_425]

theorem eq_of_valuation_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  have h1 := aux_sym_992 w ζ hζ
  have hn : ∀ i, aux_sym_4 w (aux_sym_425 ζ i a) = aux_sym_4 w a := fun i => by
    have := eq_of_valuation_lem_272 w a ζ hζ (i, false)
    simpa [aux_sym_78, aux_sym_389] using this
  have hf : ∀ i, aux_sym_2 D w (aux_sym_425 ζ i a) = aux_sym_2 D w a := by
    intro i
    fin_cases i
    · rfl
    · exact eq_of_valuation_derivation_lem_112 D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (aux_eq_lem_1244 ζ a) (hn 1)
    · refine eq_of_valuation_derivation_lem_112 D w a _ _ _ ?_ ?_ (by decide) (aux_eq_lem_12436 ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [aux_sym_78, aux_sym_389, ite_true]
    rw [eq_of_valuation_lem_145]; exact hf i

theorem eq_of_valuation_lem_438 {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem le_of_valuation_derivation_lem_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    aux_sym_9735 D w δ a ≤ aux_sym_9735 D w δ (aux_sym_425 ζ 1 a) := by
  have hn : aux_sym_4 w (aux_sym_425 ζ 1 a) = aux_sym_4 w a := by
    have := eq_of_valuation_lem_272 w a ζ hζ (1, false)
    simpa [aux_sym_78, aux_sym_389] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = aux_sym_425 ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have aux_sym_10146 : c 3 = a 3 := by rw [hcd]; rfl
  have m := eq_of_derivation_lem_748 D δ a
  have m' := eq_of_derivation_lem_748 D δ c
  have e : ∀ k k' (s : F), w s = 1 → aux_sym_3 D δ c k' = s * aux_sym_3 D δ a k →
      aux_sym_6281 D w δ a k ≤ aux_sym_9735 D w δ c := by
    intro k k' s hs h
    have : aux_sym_6281 D w δ a k = aux_sym_6281 D w δ c k' := by
      unfold aux_sym_6281; rw [eq_of_valuation_lem_438 w _ _ s hs h, hn]
    rw [this]; exact le_of_valuation_lem_65 _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146]; ring)
  have aux_sym_7858 := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact aux_sym_7858

theorem le_of_valuation_lem_214 {F : Type} [Field F] (w : Valuation F Γ) (r1 aux_sym_1252 X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * aux_sym_1252) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + aux_sym_1252 * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + aux_sym_1252 * Y) = (4 * r1) * X + (4 * aux_sym_1252) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr aux_sym_5944
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr aux_sym_5944
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem le_of_valuation_derivation_lem_411 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (h_step_10556 : w (4 * δ ζ) ≤ 1) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_425 ζ 2 a)) (aux_sym_2 D w a) := by
  have hw1 := aux_sym_992 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : aux_sym_4 w (aux_sym_425 ζ 2 a) = aux_sym_4 w a := by
    have := eq_of_valuation_lem_272 w a ζ hζ (2, false)
    simpa [aux_sym_78, aux_sym_389] using this
  have hep : aux_sym_2 D w (aux_sym_425 ζ 2 a) = aux_sym_2 D w a := by
    have := eq_of_valuation_derivation_lem_123 D w a ζ hζ hD (2, false)
    simpa [aux_sym_78, aux_sym_389] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = aux_sym_425 ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := aux_sym_4 w a with h_step_3918
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold aux_sym_6281; rw [← h_step_3918, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have aux_sym_10146 : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le h_step_10556) hx
  have r1 := hr (a 3) (aux_sym_3161 w a 3)
  have aux_sym_1252 := hr (a 1) (aux_sym_3161 w a 1)
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w a * N ^ 2 := fun i j => by
    have := aux_lem_31275 (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have h_step_32831 : ∀ i j, w (-aux_sym_68 D c i j) ≤ aux_sym_2 D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact aux_sym_7039 i j
  have h0 : w (0 : F) ≤ aux_sym_2 D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := eq_of_derivation_lem_748 D δ a
  have m' := eq_of_derivation_lem_748 D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ aux_sym_2 D w a * N ^ 2 → w Y ≤ aux_sym_2 D w a * N ^ 2 →
      aux_sym_3 D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * aux_sym_3 D δ a k → aux_sym_6281 D w δ a k ≤ max (aux_sym_9735 D w δ c) (aux_sym_2 D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (aux_sym_3 D δ a k) ≤ max (w (aux_sym_3 D δ c k')) (aux_sym_2 D w a * N ^ 3) := by
      rw [eq_of_valuation_lem_438 w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (le_of_valuation_lem_214 w _ _ X Y N _ r1 aux_sym_1252 hX hY))
    have := aux_le_lem_2428 (pow_ne_zero 3 hN) hb
    unfold aux_sym_6281
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (aux_sym_3 D δ c k') / N ^ 3 = aux_sym_6281 D w δ c k' := by unfold aux_sym_6281; rw [hn]
    rw [this]; exact le_of_valuation_lem_65 _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (aux_sym_68 D c 2 3) (aux_sym_68 D c 1 2) (by simp [hw1]) (aux_sym_7039 2 3) (aux_sym_7039 1 2)
    (by rw [m.1, m'.1]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146, hDz]; ring)
  have aux_sym_7858 := e 3 1 (-ζ) 0 (aux_sym_68 D c 0 2) (by simp [hw1]) h0 (aux_sym_7039 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-aux_sym_68 D c 0 3) (aux_sym_68 D c 0 1) (by simp [hw1]) (h_step_32831 0 3) (aux_sym_7039 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-aux_sym_68 D c 0 2) 0 (by simp [hw1]) (h_step_32831 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold aux_sym_68; simp only [c0, c1, c2, aux_sym_10146, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact aux_sym_7858

theorem le_of_valuation_lem_482 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (aux_sym_9300 : AuxNs297) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_step_15702 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := aux_sym_992 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have aux_sym_3389 : b 0 = 1 := by rw [hb]; rfl
  have aux_sym_8407 : b 1 = 0 := by rw [hb]; rfl
  have aux_sym_6691 : b 2 = 0 := by rw [hb]; rfl
  have aux_sym_5404 : b 3 = ζ := by rw [hb]; rfl
  have r := (aux_sym_9300 K F w δ h2 hap).1 b (by rw [aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, hζ]; ring)
  have hnb : aux_sym_4 w b = 1 := by
    rw [eq_of_valuation_lem_266, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ h_step_15702] at r
  have aux_sym_1538 : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 aux_sym_1538
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem le_of_valuation_derivation_lem_204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (h_step_10556 : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_78 a ζ q)) (aux_sym_2 D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : aux_sym_9735 D w δ a ≤ max (aux_sym_9735 D w δ (aux_sym_425 ζ i a)) (aux_sym_2 D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (le_of_valuation_derivation_lem_118 D w δ a ζ hζ)
    · exact le_of_valuation_derivation_lem_411 D w δ a ζ hζ hD h2 hap h_step_10556
  cases s
  · simpa [aux_sym_78, aux_sym_389] using hf
  · simp only [aux_sym_78, aux_sym_389, ite_true]
    rw [eq_of_valuation_lem_466]; exact hf

theorem eq_of_valuation_lem_154 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (aux_sym_78 a ζ q i) = aux_sym_4 w a) :
    ∀ j, w (a j) = aux_sym_4 w a := by
  have hw1 := aux_sym_992 w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem eq_of_valuation_lem_27 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem le_of_valuation_derivation_lem_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (he : aux_sym w c = 1) (hnb : aux_sym_5 w c ≤ 1) :
    max ((aux_sym_6 D w c * aux_sym_2 D w c) ^ 2) (aux_sym_7 D w c) ≤ aux_sym_2 D w c ^ 4 := by
  have hN : aux_sym_4 w c ≠ 0 := ne_zero_of_valuation_lem_12 w c hs.ne
  have hnn : aux_sym_6 D w c ≤ aux_sym_2 D w c := by
    unfold aux_sym_6
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (aux_lem_31275 w c hN 0 1) (aux_lem_31275 w c hN 2 3)
  refine max_le ?_ ?_
  · calc (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 ≤ (aux_sym_2 D w c * aux_sym_2 D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = aux_sym_2 D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold aux_sym_7
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (aux_sym_5 w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem eq_of_derivation_lem_134 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (h_step_24047 : ¬ aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1) (hn : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (ht : aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with h_step_2941
  have hζ : ζ ^ 8 = -1 := by rw [h_step_2941, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : aux_sym_9970 D (aux_sym_78 a ζ q) := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a ζ h2 S.aux_sym_1668 hζ ha q).1
  have hxd : aux_sym_5675 D (S.w d) (S.δ d) a ζ = aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ q) :=
    ((h_step_24630 K F D (S.w d) (S.δ d) a ζ h_step_38452 (S.ap d) hζ ha q).2 h_step_29834).1
  set c := aux_sym_78 a ζ q with hcd
  have h_step_27235 : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (aux_lt_lem_85 hy hx h') (not_lt.mpr h)
  have h_step_43583 : aux_sym (S.w d) c = 1 := le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp h_step_24047)
  have aux_sym_6687 := h_step_29834
  unfold aux_sym_644 at aux_sym_6687
  rw [if_neg h_step_24047] at aux_sym_6687
  obtain ⟨aux_sym_10513, h_step_3464, -, h_step_5817⟩ := aux_sym_6687
  have aux_sym_10961 : aux_sym S.aux_sym_6643 c = 1 := le_antisymm (le_of_valuation_lem_471 _ _)
    (h_step_27235 aux_lem_7401 (aux_lem_9581 _ aux_sym_5944 _) (by rw [map_one, ← eq_of_valuation_lem_215 S.aux_sym_6643 (S.w d) H c, h_step_43583, map_one]))
  have h_step_43760 : aux_sym S.aux_sym_6643 (aux_sym_648 c) = 1 := le_antisymm (le_of_valuation_lem_471 _ _)
    (h_step_27235 aux_lem_7401 (aux_lem_9581 _ aux_sym_5944 _) (by rw [map_one, ← eq_of_valuation_lem_215 S.aux_sym_6643 (S.w d) H (aux_sym_648 c), aux_sym_10513, map_one]))
  have hj0 : aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_9735 D S.aux_sym_6643 S.δ0 c := by
    by_contra h
    apply h_step_12408
    refine ⟨q, ?_⟩
    unfold aux_sym_644
    rw [if_neg (by rw [aux_sym_10961]; exact lt_irrefl 1)]
    exact ⟨h_step_43760, hn, ht, not_le.mp h⟩
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_zero_of_valuation_lem_12 _ c hs.ne
  have h_step_20981 : 0 < aux_sym_2 D S.aux_sym_6643 c := zero_lt_iff.mpr (ne_zero_of_valuation_lem_24 _ c hs)
  have h_step_47631 : aux_sym_9735 D S.aux_sym_6643 (S.δ d) c ≤ aux_sym_2 D S.aux_sym_6643 c :=
    h_step_27235 (aux_lem_6503 _ aux_sym_5944 _ _) (aux_lem_12159 _ aux_sym_5944 _)
      (by rw [← eq_of_valuation_lem_127 S.aux_sym_6643 (S.w d) H, ← eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H]; exact aux_lem_5146 h_step_5817.le)
  have h_step_52090 : aux_sym_2 D S.aux_sym_6643 c ≤ aux_sym_9735 D S.aux_sym_6643 (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := le_of_valuation_lem_407 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' c aux_sym_6804
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left h_step_20981 (lt_of_valuation_lem_19 _ h2)))))
  have aux_sym_3246 : ∀ i, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c := by
    have h_step_35356 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym_4 S.aux_sym_6643 c := by
      have := aux_sym_10961; unfold aux_sym at this; exact (div_eq_one_iff_eq aux_sym_6804).mp this
    have h_step_2920 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = aux_sym_4 S.aux_sym_6643 c := by
      have := h_step_43760; unfold aux_sym at this
      rw [aux_sym_1973] at this
      exact (div_eq_one_iff_eq aux_sym_6804).mp this
    have aux_sym_4933 : S.aux_sym_6643 (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
      have := hn; unfold aux_sym_5 aux_sym_246 at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_6804))] at this
    have aux_sym_2387 : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact aux_sym_4933
    obtain ⟨p0, p1⟩ := eq_of_valuation_lem_27 S.aux_sym_6643 _ _ _ h_step_35356 aux_sym_4933
    obtain ⟨p2, aux_sym_838⟩ := eq_of_valuation_lem_27 S.aux_sym_6643 _ _ _ h_step_2920 aux_sym_2387
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact aux_sym_838
  have h_step_19055 : aux_sym_49 2 S.aux_sym_6643 (S.δ d) := of_valuation_derivation_lem_90 D S.aux_sym_6643 S.δ0 (S.δ d) φ S.aux_sym_1668 hc
  have core := eq_of_valuation_derivation_lem_103 K F D S.aux_sym_6643 (S.δ d) c aux_sym_9300 h2 h_step_19055 hs aux_sym_3246 hn ht h_step_47631 h_step_52090
  have hnc : aux_sym_4 S.aux_sym_6643 c = aux_sym_4 S.aux_sym_6643 a := eq_of_valuation_lem_272 S.aux_sym_6643 a ζ hζ q
  have h_step_41409 := eq_of_valuation_lem_154 S.aux_sym_6643 a ζ hζ q (fun i => by rw [← hnc]; exact aux_sym_3246 i)
  have h_step_55367 : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  have h_step_4308 : ¬ ∃ q', aux_sym S.aux_sym_6643 (aux_sym_78 a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [iff_of_valuation_lem_23 S.aux_sym_6643 a ζ hζ h_step_55367] at h
    exact absurd h.1 (by rw [h_step_41409]; exact lt_irrefl _)
  have hx0 : aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ = max (aux_sym_2 D S.aux_sym_6643 a) (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 4 := by
    unfold aux_sym_5675; rw [dif_neg h_step_12408, dif_neg h_step_4308]
  have h_step_45864 : aux_sym_2 D S.aux_sym_6643 c = aux_sym_2 D S.aux_sym_6643 a := eq_of_valuation_derivation_lem_123 D S.aux_sym_6643 a ζ hζ hD q
  have hjc : aux_sym_9735 D S.aux_sym_6643 S.δ0 c ≤ aux_sym_2 D S.aux_sym_6643 c :=
    le_trans (le_of_valuation_lem_407 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' c aux_sym_6804)
      (max_le h_step_47631 (mul_le_of_le_one_left zero_le (lt_of_valuation_lem_19 _ h2).le))
  have h_step_10556 := le_of_valuation_lem_482 K F S.aux_sym_6643 S.δ0 ζ aux_sym_9300 h2 S.aux_sym_1668 hζ
  have h_step_6138 : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a := by
    refine le_trans (le_of_valuation_derivation_lem_204 D S.aux_sym_6643 S.δ0 a ζ hζ hD h2 S.aux_sym_1668 h_step_10556 q) (max_le ?_ le_rfl)
    rw [← h_step_45864]; exact hjc
  apply aux_eq_lem_9367
  rw [hxd, hx0, max_eq_left h_step_6138]
  unfold aux_sym_2658
  rw [if_pos (by rw [h_step_43583, one_pow]; exact h_step_3464)]
  have hle := le_of_valuation_derivation_lem_120 D (S.w d) c hs h_step_43583 h_step_3464.le
  have aux_sym_9403 : L (S.w d (aux_sym_2142 D (S.δ d) c) ^ 2) = L (aux_sym_2 D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H, ← pow_mul]
  rw [aux_eq_lem_4190, aux_sym_9403, max_eq_right (aux_lem_5146 hle), map_pow, map_pow, eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H, h_step_45864]


lemma aux_le_lem_1990 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (aux_lt_lem_85 hy hx h') h

lemma aux_eq_lem_9734 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, aux_sym_78 a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]

lemma eq_of_derivation_lem_383 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : aux_sym_68 D b i j = u i * u j * aux_sym_68 D a (π i) (π j) := by
  simp only [aux_sym_68, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma eq_of_valuation_derivation_lem_113 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : aux_sym_2 D w (aux_sym_78 a ζ q0) = aux_sym_2 D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := aux_eq_lem_9734 a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, aux_sym_992 w ζ hζ]
  have h_step_32482 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (aux_sym_68 D (aux_sym_78 a ζ q0) i j) = w (aux_sym_68 D a (π i) (π j)) := fun i j => by
    rw [eq_of_derivation_lem_383 a _ u π hc h_step_32482, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold aux_sym_2
  rw [eq_of_valuation_lem_272 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (aux_sym_68 D a q.1 q.2) = w (aux_sym_68 D (aux_sym_78 a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_78 a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma le_of_valuation_lem_290 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have aux_sym_1264 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := aux_sym_992 w ζ hζ
  have h_step_31538 : w 2 ≤ 1 := h2.le
  have aux_sym_6035 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have h_step_41054 : w (δ (-1)) ≤ w 2 := by
    have := aux_sym_1264 1 (-1)
    simp only [add_neg_cancel, aux_sym_6035, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have aux_sym_7858 := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have h_step_20334 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [h_step_20334] at aux_sym_7858
  simp only [map_mul, h1, mul_one] at e1 e2 aux_sym_7858
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have aux_sym_5848 : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have aux_sym_4648 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h_step_31538 h_step_31538
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_41054 ?_) ?_) ?_
    · exact aux_sym_7858
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le h_step_31538)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le aux_sym_4648) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at aux_sym_5848
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h_step_41701, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right aux_sym_5848 _
    _ = 1 := inv_mul_cancel₀ h_step_41701

lemma le_of_valuation_derivation_lem_361 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1) (h_step_41701 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : aux_sym_4 w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (aux_sym_3 D δ (aux_sym_78 a ζ q0) 2) ≤ max (aux_sym_9735 D w δ a) (aux_sym_2 D w a) * aux_sym_4 w a ^ 3 := by
  set M := max (aux_sym_9735 D w δ a) (aux_sym_2 D w a) * aux_sym_4 w a ^ 3 with hM
  have h1 := aux_sym_992 w ζ hζ
  have hk : ∀ k, w (aux_sym_3 D δ a k) ≤ M := fun k => by
    have := le_of_valuation_lem_65 (D := D) w δ a k
    unfold aux_sym_6281 at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have h_step_36968 : aux_sym_2 D w a * aux_sym_4 w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ aux_sym_4 w a → w (x * aux_sym_68 D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ h_step_36968
    calc w x * w (aux_sym_68 D a j l) ≤ aux_sym_4 w a * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) :=
          mul_le_mul' hx (aux_lem_31275 w a hn j l)
      _ = aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := le_of_valuation_lem_290 w δ hap h2 h_step_41701 ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * aux_sym_68 D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (aux_sym_3161 w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have h_step_21241 : w 8 ≤ 1 := (lt_of_valuation_lem_19 w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * aux_sym_68 D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ h_step_36968
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (aux_sym_68 D a j l))
          ≤ w 4 * ((w 2 * aux_sym_4 w a) * (aux_sym_2 D w a * aux_sym_4 w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (aux_sym_3161 w a i) _))
              (aux_lem_31275 w a hn j l)) _
        _ = w 8 * (aux_sym_2 D w a * aux_sym_4 w a ^ 3) := by rw [aux_sym_1230, pow_succ' _ 2]; ac_rfl
        _ ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := mul_le_of_le_one_left zero_le h_step_21241
  have hneg : ∀ k, w (-(ζ ^ 2 * aux_sym_3 D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [aux_sym_78, aux_sym_389, aux_sym_425]
  · convert hk 0 using 2
    exact aux_eq_lem_398 δ a
  · convert hk 1 using 2
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_78, aux_sym_389, aux_sym_425, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, Fin.succAbove]
    ring
  · calc w (aux_sym_3 D δ (aux_sym_78 a ζ _) 2) = w (-(ζ ^ 2 * aux_sym_3 D δ a 2) + 4 * δ ζ * (ζ * (a 0 * aux_sym_68 D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * aux_sym_68 D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * aux_sym_68 D a 0 1)))) := by
          congr 1
          simp only [aux_sym_3, aux_eq_lem_2520]
          simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_68, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (aux_sym_3 D δ (aux_sym_78 a ζ _) 2) = w (-(ζ ^ 2 * aux_sym_3 D δ a 0) + 4 * δ ζ * (ζ * (a 2 * aux_sym_68 D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * aux_sym_68 D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * aux_sym_68 D a 2 3)))) := by
          congr 1
          simp only [aux_sym_3, aux_eq_lem_2520]
          simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_68, aux_sym_14, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem eq_of_derivation_lem_120 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (h_step_4308 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (h_step_24047 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (aux_sym_5952 : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_41701 : S.aux_sym_6643 2 ≠ 0 := by
    have h_step_15702 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr h_step_15702
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  have h_step_8192 := h_step_24047.choose_spec
  have he1 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) h_step_24047.choose) = 1 :=
    le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp fun h => h_step_4308 ⟨_, h⟩)
  have hep := eq_of_valuation_derivation_lem_113 S.aux_sym_6643 a _ hζ hD h_step_24047.choose
  have h_step_44942 : ¬ aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) h_step_24047.choose) := fun h => h_step_29834 ⟨_, h⟩
  unfold aux_sym_644 at h_step_44942
  rw [if_pos h_step_8192, not_and_or, not_lt, not_lt] at h_step_44942
  unfold aux_sym_5675
  rw [dif_neg h_step_29834, dif_pos h_step_24047, dif_neg h_step_12408, dif_neg h_step_4308]
  apply aux_eq_lem_9367
  rw [of_valuation_derivation_lem_57 S.aux_sym_6643 (S.w d) H]
  congr 1
  rw [max_eq_left aux_sym_5952]
  set c := aux_sym_78 a (algebraMap K F z) h_step_24047.choose with h_step_47321
  set e := aux_sym_2 D S.aux_sym_6643 a with h_step_43349
  have hnc : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by rw [h_step_47321, eq_of_valuation_lem_272 S.aux_sym_6643 a _ hζ]; exact hn
  have hmn0 : aux_sym_6281 D S.aux_sym_6643 S.δ0 c 2 ≤ e := by
    unfold aux_sym_6281
    rw [h_step_47321, eq_of_valuation_lem_272 S.aux_sym_6643 a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (le_of_valuation_derivation_lem_361 S.aux_sym_6643 S.δ0 S.aux_sym_1668 h2 h_step_41701 a _ hζ hD hn _) ?_
    rw [max_eq_right aux_sym_5952]
  have h_step_42781 : aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 ≤ e := by
    refine le_trans (le_of_valuation_lem_174 S.aux_sym_6643 S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [h_step_47321, hep]
    exact mul_le_of_le_one_left zero_le (lt_of_valuation_lem_19 S.aux_sym_6643 h2).le
  have aux_sym_10764 : max (aux_sym_2030 D S.aux_sym_6643 c * e) (aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le h_step_42781 2)
    rw [sq]
    exact mul_le_mul_left (le_of_valuation_lem_306 S.aux_sym_6643 a _ hζ hD hn _) _
  have aux_sym_8976 : e ^ 2 ≤ max (aux_sym_2030 D S.aux_sym_6643 c * e) (aux_sym_6281 D S.aux_sym_6643 (S.δ d) c 2 ^ 2) := by
    rcases h_step_44942 with h | h
    · have hL := aux_lem_5146 h
      rw [map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_173 _ _ H, he1, map_one, one_mul] at hL
      have h' := aux_le_lem_1990 (aux_lem_12159 _ aux_sym_5944 _) (aux_lem_5472 _ aux_sym_5944 _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := aux_lem_5146 h
      rw [map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_421 _ _ H, he1, map_one, one_mul] at hL
      have h' := aux_le_lem_1990 (aux_lem_12159 _ aux_sym_5944 _) (aux_lem_26225 _ aux_sym_5944 _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm aux_sym_10764 aux_sym_8976, ← pow_mul]

lemma aux_eq_lem_16331 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (aux_lt_lem_85 hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (aux_lt_lem_85 hy hx h'))

lemma aux_le_lem_6900 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := aux_le_lem_7957 (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma aux_ne_lem_251 (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma eq_of_derivation_lem_140 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      aux_sym_3 D δ a i * a j ^ 7 = ε * (aux_sym_3 D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          aux_sym_68 D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma le_of_valuation_lem_269 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : aux_sym_49 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      aux_sym_4 w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (aux_sym_9300 K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ aux_sym_4 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (aux_sym_3161 w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ aux_sym_4 w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ aux_sym_4 w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ aux_sym_4 w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have h_step_20334 : aux_sym_4 w a ^ 4 * aux_sym_4 w a ^ 4 = aux_sym_4 w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ aux_sym_4 w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← h_step_20334]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← h_step_20334]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * aux_sym_4 w a ^ 8 ≤ aux_sym_4 w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma le_of_valuation_lem_29 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : aux_sym_49 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with aux_sym_6589
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have h_step_28378 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (aux_sym_9300 K F w δ h2 hA).1 v h_step_28378
  have h_step_48919 : aux_sym_4 w v = 1 := by
    rw [eq_of_valuation_lem_266, v0, v1, v2, v3, map_one, map_zero, aux_sym_992 w ζ hζ]; simp
  rw [v0, v1, v2, v3, h_step_48919] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have aux_sym_1538 : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have aux_sym_10234 := aux_sym_992 w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' h_step_18870 aux_sym_1538
    · rw [map_pow, aux_sym_10234, one_pow]
  rwa [map_mul, map_pow, aux_sym_10234, one_pow, one_mul] at hb

lemma le_of_valuation_lem_7 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : aux_sym_49 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, aux_sym_992 w ζ hζ, one_mul] at hm
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_step_18870 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma le_of_valuation_derivation_lem_348 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : aux_sym_4 w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ aux_sym_4 w a) (hy : w y ≤ aux_sym_4 w a) :
    w (ζ * (x * aux_sym_68 D a i j - y * aux_sym_68 D a k l)) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
  have e : aux_sym_4 w a * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) = aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, aux_sym_992 w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (aux_lem_31275 w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (aux_lem_31275 w a hn k l)

lemma le_of_valuation_derivation_lem_153 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : aux_sym_4 w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 ∧ aux_sym_3 D δ (aux_sym_78 a ζ q) 2 = u * aux_sym_3 D δ a k + E := by
  have aux_sym_10234 := aux_sym_992 w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ aux_sym_4 w a := fun i =>
    le_trans (le_of_valuation_lem_7 w δ h2 hA ζ hζ h4 (a i)) (aux_sym_3161 w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, aux_sym_10234, one_pow]
  have h0 : w (0 : F) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_eq_lem_398]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * aux_sym_68 D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * aux_sym_68 D a 0 1), hu,
      le_of_valuation_derivation_lem_348 w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * aux_sym_68 D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * aux_sym_68 D a 2 3), hu,
      le_of_valuation_derivation_lem_348 w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_3, aux_sym_14, Matrix.det_fin_three, Fin.succAbove, aux_sym_68,
      Derivation.leibniz, hD] <;> ring

lemma eq_of_valuation_derivation_lem_251 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (aux_sym_9300 : AuxNs297) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : aux_sym_49 2 w δ) (a : Fin 4 → F) (ha : aux_sym_9970 D a) (k : Fin 4)
    (hk : w (a k) = aux_sym_4 w a) (aux_sym_5952 : aux_sym_2 D w a < aux_sym_9735 D w δ a) : aux_sym_6281 D w δ a k = aux_sym_9735 D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : aux_sym_4 w a ≠ 0 := ne_zero_of_valuation_lem_12 w a ha.ne
  have aux_sym_8433 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := le_of_valuation_lem_269 (K := K) aux_sym_9300 w δ h2 hA a ha.eq
  have h_step_5530 : w (a k ^ 7) = aux_sym_4 w a ^ 7 := by rw [map_pow, hk]
  have aux_sym_10327 : aux_sym_4 w a ^ 8 * (aux_sym_2 D w a * aux_sym_4 w a ^ 2) = aux_sym_2 D w a * aux_sym_4 w a ^ 3 * aux_sym_4 w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, aux_sym_6281 D w δ a j ≤ max (aux_sym_6281 D w δ a k) (aux_sym_2 D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := eq_of_derivation_lem_140 δ a ha.eq aux_sym_8433 j k hjk
    have aux_sym_3785 : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (aux_sym_3 D δ a j) * aux_sym_4 w a ^ 7 ≤
        max (w (aux_sym_3 D δ a k)) (aux_sym_2 D w a * aux_sym_4 w a ^ 3) * aux_sym_4 w a ^ 7 := by
      rw [← h_step_5530, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, aux_sym_3785, one_mul, map_mul, h_step_5530, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (aux_sym_3161 w a j) 7)
      · rw [map_mul, h_step_5530]
        refine le_trans (mul_le_mul' hh (aux_lem_31275 w a hn k' l')) ?_
        rw [aux_sym_10327]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact aux_le_lem_2428 (pow_ne_zero 3 hn) (aux_le_lem_6900 (pow_ne_zero 7 hn) hm)
  refine le_antisymm (le_of_valuation_lem_65 w δ a k) ?_
  have hj : aux_sym_9735 D w δ a ≤ max (aux_sym_6281 D w δ a k) (aux_sym_2 D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr aux_sym_5952)

theorem AuxNs4338 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice)
    (h_step_12408 : ¬ ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q))
    (h_step_29834 : ¬ ∃ q, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
    (h_step_4308 : ¬ ∃ q, aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1)
    (h_step_24047 : ∃ q, aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1)
    (aux_sym_5952 : aux_sym_2 D S.aux_sym_6643 a < aux_sym_9735 D S.aux_sym_6643 S.δ0 a) :
    aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z)) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.aux_sym_6643 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : aux_sym_4 S.aux_sym_6643 a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  have hnd : aux_sym_4 (S.w d) a ≠ 0 := ne_zero_of_valuation_lem_12 _ a ha.ne
  unfold aux_sym_5675
  rw [dif_neg h_step_29834, dif_pos h_step_24047, dif_neg h_step_12408, dif_neg h_step_4308]
  set q := h_step_24047.choose with h_step_4024
  have h_step_8192 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 := h_step_24047.choose_spec
  have h_step_6280 := le_of_valuation_lem_29 (K := K) aux_sym_9300 (S.w d) (S.δ d) h_step_38452 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, aux_sym_6640, aux_sym_969, u, E, hu, hE, hmi⟩ :=
    le_of_valuation_derivation_lem_153 (S.w d) (S.δ d) h_step_38452 (S.ap d) a (algebraMap K F z) hζ hD h_step_6280 hnd q
  have hq := (iff_of_valuation_lem_23 (S.w d) a (algebraMap K F z) hζ hnd q).mp h_step_8192
  have aux_sym_5302 : S.w d (a k) = aux_sym_4 (S.w d) a := le_antisymm (aux_sym_3161 _ a k) (not_lt.mp fun h =>
    aux_sym_162 (S.w d) a ha.eq hnd _ _ _ (aux_ne_lem_251 q) aux_sym_6640 aux_sym_969 hq.1 hq.2 h)
  have aux_sym_6142 : S.aux_sym_6643 (a k) = aux_sym_4 S.aux_sym_6643 a :=
    aux_eq_lem_16331 (aux_sym_5944 _) (aux_lem_4718 _ aux_sym_5944 a) (by rw [← H, aux_sym_5302, eq_of_valuation_lem_484 S.aux_sym_6643 (S.w d) H])
  have h_step_20283 := eq_of_valuation_derivation_lem_251 aux_sym_9300 S.aux_sym_6643 S.δ0 h2 S.aux_sym_1668 a ha k aux_sym_6142 aux_sym_5952
  have h_step_31734 : S.aux_sym_6643 8 * aux_sym_2 D S.aux_sym_6643 a < aux_sym_9735 D S.aux_sym_6643 S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (lt_of_valuation_lem_19 S.aux_sym_6643 h2).le) aux_sym_5952
  have e1 := le_of_valuation_lem_174 S.aux_sym_6643 S.δ0 (S.δ d) φ hc a hn k
  have e2 := le_of_valuation_lem_174 S.aux_sym_6643 (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [h_step_20283] at e1 e2
  have h_step_23904 : aux_sym_6281 D S.aux_sym_6643 (S.δ d) a k = aux_sym_9735 D S.aux_sym_6643 S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl h_step_31734.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_step_31734)
  have hnc : aux_sym_4 (S.w d) (aux_sym_78 a (algebraMap K F z) q) = aux_sym_4 (S.w d) a :=
    eq_of_valuation_lem_272 _ a (algebraMap K F z) hζ q
  have aux_sym_8407 : aux_sym_6281 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) 2 ≤
      max (aux_sym_6281 D (S.w d) (S.δ d) a k) (aux_sym_2 D (S.w d) a) := by
    unfold aux_sym_6281
    rw [hnc]
    apply aux_le_lem_2428 (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have aux_sym_6691 : aux_sym_6281 D (S.w d) (S.δ d) a k ≤
      max (aux_sym_6281 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) 2) (aux_sym_2 D (S.w d) a) := by
    unfold aux_sym_6281
    rw [hnc]
    apply aux_le_lem_2428 (pow_ne_zero 3 hnd)
    have e : aux_sym_3 D (S.δ d) a k = u⁻¹ * (aux_sym_3 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (aux_sym_2 D (S.w d) a) < L (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) := by
    rw [eq_of_valuation_lem_156 S.aux_sym_6643 (S.w d) H]; exact aux_lt_lem_85 (aux_lem_12159 _ aux_sym_5944 a) (aux_lem_6503 _ aux_sym_5944 _ a) aux_sym_5952
  have aux_sym_867 : L (aux_sym_6281 D (S.w d) (S.δ d) a k) = L (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) := by
    rw [eq_of_valuation_lem_421 S.aux_sym_6643 (S.w d) H, h_step_23904]
  have aux_sym_2594 : L (aux_sym_6281 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) q) 2) = L (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) := by
    apply le_antisymm
    · have := aux_lem_5146 aux_sym_8407
      rw [aux_eq_lem_4190, aux_sym_867] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := aux_lem_5146 aux_sym_6691
      rw [aux_eq_lem_4190, aux_sym_867] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have aux_sym_7822 : L (aux_sym_2030 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ≤ L (aux_sym_2 D (S.w d) a) :=
    aux_lem_5146 (le_of_valuation_lem_306 _ a (algebraMap K F z) hζ hD hnd q)
  apply aux_eq_lem_9367
  rw [max_eq_right aux_sym_5952.le]
  simp only [map_pow, aux_eq_lem_4190, map_mul, aux_sym_2594]
  have hle : L (aux_sym_2030 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) * L (aux_sym_2 D (S.w d) a) ≤
      L (aux_sym_9735 D S.aux_sym_6643 S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans aux_sym_7822 LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem aux_lem_25713 : AuxNs2684 := by
  intro K F _ _ _ _ _ D S a z d q hz ha aux_sym_9300 h_step_24630 aux_sym_6612 aux_sym_3555 h_step_9380
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_5944 : ∀ g, Z (S.aux_sym_6643 g) := fun g => aux_lem_8546 (S.aux_sym_4058 g)
  have H : ∀ g, L (S.w d g) = L (S.aux_sym_6643 g) := fun g =>
    aux_eq_lem_2431 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.aux_sym_6643 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_38452 : S.w d 2 < 1 := aux_lt_lem_378 (by
    rw [H, map_one]; simpa using aux_lt_lem_85 (aux_sym_5944 2) aux_lem_7401 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha q).1
  have aux_sym_1012 : L (max ((aux_sym_6 D (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2) (aux_sym_7 D (S.w d) (aux_sym_78 a (algebraMap K F z) q))) =
      L (max ((aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) (aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))) := by
    simp only [aux_eq_lem_4190, map_pow, map_mul, eq_of_valuation_lem_374 _ _ H, eq_of_valuation_lem_156 _ _ H, eq_of_valuation_lem_36 _ _ H]
  unfold aux_sym_2658
  rw [if_pos h_step_9380]
  by_cases h_step_53090 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 8
  · rw [if_pos h_step_53090]
    have hA := of_derivation_lem_270 D S.aux_sym_6643 S.δ0 (S.δ d) φ _ h2 hc hs aux_sym_6612 h_step_53090
    apply aux_eq_lem_9367
    have e : L (S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2) = L (S.aux_sym_6643 (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [aux_eq_lem_4190, aux_sym_1012, e, ← aux_eq_lem_4190]
    congr 1
    apply aux_eq_lem_7162 _ _ hA
    · calc S.aux_sym_6643 (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q))
          = S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q) + (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q) - aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.aux_sym_6643.map_add _ _
    · calc S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q))
          = S.aux_sym_6643 (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q) - (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q) - aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.aux_sym_6643.map_sub _ _
  · rw [if_neg h_step_53090, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have h_step_16991 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = 1 := le_antisymm (le_of_valuation_lem_471 _ _) (not_lt.mp h)
      have aux_sym_2837 := aux_sym_6612
      unfold aux_sym_644 at aux_sym_2837
      rw [if_neg h] at aux_sym_2837
      exact h_step_53090 (by rw [he, one_pow]; exact aux_sym_2837.2.1)
    have h_step_7327 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1 := aux_lt_lem_378 (by
      rw [eq_of_valuation_lem_215 _ _ H, map_one]; simpa using aux_lt_lem_85 (aux_lem_9581 _ aux_sym_5944 _) aux_lem_7401 h_step_16991)
    have h_step_14542 := le_of_derivation_lem_76 K F D (S.w d) (S.δ d) _ aux_sym_9300 h_step_38452 (S.ap d) hs aux_sym_3555 h_step_7327 h_step_9380
    have h_step_2177 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp h_step_53090)
      by_contra hlt
      have h1 := aux_lt_lem_85 (aux_lem_16052 (aux_lem_9581 _ aux_sym_5944 _) 8) (aux_lem_3073 _ aux_sym_5944 _) (not_le.mp hlt)
      have h3 : L (aux_sym_5 (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ≤ L (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) ^ 8) := aux_lem_5146 h_step_9380.le
      rw [eq_of_valuation_lem_481 _ _ H, map_pow, eq_of_valuation_lem_215 _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at h_step_2177
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * aux_sym_4 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 8) h_step_2177
        simp only [aux_sym_5, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (ne_zero_of_valuation_lem_12 _ _ hs.ne))] at this)
    have h4 : S.aux_sym_6643 4 ≤ 1 := by
      have aux_sym_755 : (4 : F) = 2 * 2 := by norm_num
      rw [aux_sym_755, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) = (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 4 := by
      unfold aux_sym_7
      rw [h_step_2177, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply aux_eq_lem_9367
    have hle : L (S.w d (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) ^ 2) (aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q))) := by
      have := aux_lem_5146 h_step_14542
      have e2 : L ((aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D (S.w d) (aux_sym_78 a (algebraMap K F z) q)) ^ 4) = L (aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, eq_of_valuation_lem_215 _ _ H, eq_of_valuation_lem_156 _ _ H]
      rw [aux_eq_lem_4190, aux_sym_1012, e2] at this
      exact le_trans this (max_le le_rfl (aux_lem_5146 (le_max_right _ _)))
    rw [aux_eq_lem_4190, aux_sym_1012, max_eq_left hle]

theorem aux_lem_2565 : auxDef_9579 := by
  intro K F _ _ _ _ _ D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834
  obtain ⟨q, hq⟩ := h_step_29834
  have hB := fun w δ c h2 hap hs hr hem hnb => le_of_derivation_lem_76 K F D w δ c aux_sym_9300 h2 hap hs hr hem hnb
  by_cases h_step_4308 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
  · by_cases hp : aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)
    · exact eq_of_derivation_lem_797 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 hq hB h_step_4308 hp
    · exact eq_of_derivation_lem_516 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 hq hB h_step_4308 hp
  · by_cases h_step_24047 : aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) q) < 1
    · exact eq_of_derivation_lem_615 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 hq hB h_step_4308 h_step_24047
    · by_cases hn : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < 1
      · by_cases ht : aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) q)
        · exact eq_of_derivation_lem_134 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 hq h_step_24047 hn ht
        · exact eq_of_derivation_lem_43 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 hq h_step_24047 hn ht
      · exact eq_of_derivation_lem_182 K F D S a z d q hz ha aux_sym_9300 h_step_24630 h_step_12408 hq h_step_24047 hn

theorem aux_lem_25960 : auxDef_58 := by
  intro K F _ _ _ _ _ D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_4308 h_step_24047
  by_cases aux_sym_5952 : aux_sym_9735 D S.aux_sym_6643 S.δ0 a ≤ aux_sym_2 D S.aux_sym_6643 a
  · exact eq_of_derivation_lem_120 K F D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_4308 h_step_24047 aux_sym_5952
  · exact AuxNs4338 K F D S a z d hz ha aux_sym_9300 h_step_24630 h_step_12408 h_step_29834 h_step_4308 h_step_24047 (not_le.mp aux_sym_5952)

end AuxNs979

theorem AuxNs979 : auxDef_6589 := by
  exact AuxNs979.aux_lem_21567 AuxNs979.aux_lem_25713 AuxNs979.aux_lem_2565 AuxNs979.aux_lem_25960

end aux_sym_5167.aux_sym_4461
