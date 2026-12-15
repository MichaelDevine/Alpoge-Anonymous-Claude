import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

def artinGaloisDef_972 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def artinGaloisDef_142 : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' artinGaloisDef_972

def artinGaloisDef_716 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def monoDef_10 : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' artinGaloisDef_716

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142
local notation "O" => monoDef_10

lemma tensor_liouville_le_lem_58 : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma artin_galois_eq_lem_2538 (x y : Γ) : L (max x y) = max (L x) (L y) := tensor_liouville_le_lem_58.map_max

lemma artin_galois_eq_lem_696 {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => artin_galois_eq_lem_2538 x y) (map_zero L)
  exact this

lemma abs_iff_lem_162 {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [artinGaloisDef_142] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma artin_galois_eq_lem_7168 : Z 0 := Or.inl (map_zero O)
lemma artin_galois_eq_lem_2282 : Z 1 := Or.inr (map_one O)
lemma abs_lt_lem_516 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma abs_lt_lem_152 {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma artin_galois_eq_lem_10416 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact abs_lt_lem_516 hx (abs_lt_lem_152 hy)
lemma abs_eq_lem_742 {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_2282
  | succ n ih => rw [pow_succ]; exact abs_lt_lem_516 ih hx
lemma abs_eq_lem_1022 {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma artin_galois_eq_zero_lem_328 {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction artin_galois_eq_lem_7168 (fun _ h1 _ h2 => abs_eq_lem_1022 h1 h2) (fun b _ => h b)

lemma abs_lt_lem_148 {x : Γ} (h : IsPolynomialRingsIffPred48 x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact artin_galois_eq_lem_7168
  | coe u =>
    right
    simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [monoDef_10, WithZero.map'_coe]
    congr 1

lemma abs_lt_lem_28 {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using abs_iff_lem_162.mp h0)
    | coe u =>
      simp only [artinGaloisDef_142, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [monoDef_10] at hx
      rcases hy with hy | hy
      · simp [monoDef_10] at hy
      simp only [monoDef_10, WithZero.map'_coe] at hx hy
      have hx' : artinGaloisDef_716 u = 1 := by exact_mod_cast hx
      have hy' : artinGaloisDef_716 v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma artin_galois_iff_lem_212 {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (tensor_liouville_le_lem_58 (not_lt.mp h')) (not_le.mpr h)

lemma abs_eq_lem_232 {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [artinGaloisDef_142, WithZero.map'_coe]
      congr 1

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_eq_lem_10550 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (norm_le_lem w' a) = L (norm_le_lem w a) := by
  simp only [norm_le_lem, artin_galois_eq_lem_696, H]

lemma artin_galois_eq_lem_3538 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (tensor_liouville_eq_lem D w' a) = L (tensor_liouville_eq_lem D w a) := by
  simp only [tensor_liouville_eq_lem, map_div₀, map_pow, artin_galois_eq_lem_696, H, artin_galois_eq_lem_10550 w w' H]

lemma artin_galois_eq_lem_8082 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (polynomial_rings_eq_lem_2 D w' a) = L (polynomial_rings_eq_lem_2 D w a) := by
  simp only [polynomial_rings_eq_lem_2, map_div₀, map_pow, artin_galois_eq_lem_2538, H, artin_galois_eq_lem_10550 w w' H]

lemma artin_galois_eq_lem_4772 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (IsCoreArithmeticEqPred w' a) = L (IsCoreArithmeticEqPred w a) := by
  simp only [IsCoreArithmeticEqPred, map_div₀, artin_galois_eq_lem_2538, H, artin_galois_eq_lem_10550 w w' H]

lemma artin_galois_eq_lem_10518 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (absDef w' a) = L (absDef w a) := by
  simp only [absDef, map_div₀, map_pow, H, artin_galois_eq_lem_10550 w w' H]

lemma artin_galois_eq_lem_3948 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (suppCoeffSumDef_2 D w' a) = L (suppCoeffSumDef_2 D w a) := by
  simp only [suppCoeffSumDef_2, map_div₀, map_pow, H, artin_galois_eq_lem_10550 w w' H]

lemma artin_galois_eq_lem_988 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (coreArithmeticDef D w' a) = L (coreArithmeticDef D w a) := by
  simp only [coreArithmeticDef, map_div₀, map_mul, map_pow, artin_galois_eq_lem_2538, artin_galois_eq_lem_3538 w w' H, artin_galois_eq_lem_10518 w w' H, artin_galois_eq_lem_4772 w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma artin_galois_eq_lem_1430 (a : Fin 4 → F) : Z (norm_le_lem w a) := artin_galois_eq_zero_lem_328 _ _ fun _ => hw _
lemma artin_galois_eq_lem_3736 (a : Fin 4 → F) : Z (tensor_liouville_eq_lem D w a) :=
  artin_galois_eq_lem_10416 (artin_galois_eq_zero_lem_328 _ _ fun _ => hw _) (abs_eq_lem_742 (artin_galois_eq_lem_1430 w hw a) _)
lemma artin_galois_eq_lem_8774 (a : Fin 4 → F) : Z (polynomial_rings_eq_lem_2 D w a) := artin_galois_eq_lem_10416 (abs_eq_lem_1022 (hw _) (hw _)) (abs_eq_lem_742 (artin_galois_eq_lem_1430 w hw a) _)
lemma artin_galois_eq_lem_2920 (a : Fin 4 → F) : Z (IsCoreArithmeticEqPred w a) := artin_galois_eq_lem_10416 (abs_eq_lem_1022 (hw _) (hw _)) (artin_galois_eq_lem_1430 w hw a)
lemma artin_galois_eq_lem_912 (a : Fin 4 → F) : Z (absDef w a) := artin_galois_eq_lem_10416 (hw _) (abs_eq_lem_742 (artin_galois_eq_lem_1430 w hw a) _)
lemma artin_galois_eq_lem_1706 (a : Fin 4 → F) : Z (suppCoeffSumDef_2 D w a) := artin_galois_eq_lem_10416 (hw _) (abs_eq_lem_742 (artin_galois_eq_lem_1430 w hw a) _)
lemma artin_galois_eq_lem_8268 (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (mvpolyPolySumDef_62 D w δ a k) :=
  artin_galois_eq_lem_10416 (hw _) (abs_eq_lem_742 (artin_galois_eq_lem_1430 w hw a) _)
lemma artin_galois_eq_lem_2020 (δ : F → F) (a : Fin 4 → F) : Z (matrix_linear_ne_zero_lem_760 D w δ a) := artin_galois_eq_zero_lem_328 _ _ fun k => artin_galois_eq_lem_8268 w hw δ a k

end

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_eq_lem_9164 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (mvpolyPolySumDef_62 D w' δ a k) = L (mvpolyPolySumDef_62 D w δ a k) := by
  simp only [mvpolyPolySumDef_62, map_div₀, map_pow, H, artin_galois_eq_lem_10550 w w' H]

lemma artin_galois_eq_lem_3030 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (matrix_linear_ne_zero_lem_760 D w' δ a) = L (matrix_linear_ne_zero_lem_760 D w δ a) := by
  simp only [matrix_linear_ne_zero_lem_760, artin_galois_eq_lem_696, artin_galois_eq_lem_9164 w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma artin_galois_lt_lem_512 (b : Fin 4 → F) (i : Fin 4) : core_arithmetic_prop_lem_170 b i = b (σ i) := by
  fin_cases i <;> rfl

lemma artin_galois_lt_lem_100 (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma artin_galois_lt_lem_60 (b : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
  funext i; rw [artin_galois_lt_lem_512, artin_galois_lt_lem_512, artin_galois_lt_lem_100]

lemma artin_galois_eq_lem_1660 (w : Valuation F Γ) (b : Fin 4 → F) : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [artin_galois_lt_lem_512]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = core_arithmetic_prop_lem_170 b (σ i) := by rw [artin_galois_lt_lem_512, artin_galois_lt_lem_100]
      rw [this]; exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 b i)) (Finset.mem_univ _)

lemma artin_galois_lt_lem_406 (b : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) i j = mvpoly_poly_coeff_ne_zero_lem D b (σ i) (σ j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_lt_lem_512]

lemma artin_galois_eq_lem_3250 (w : Valuation F Γ) (b : Fin 4 → F) : tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = tensor_liouville_eq_lem D w b := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_1660]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [artin_galois_lt_lem_406]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2 = mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) (σ q.1) (σ q.2) := by rw [artin_galois_lt_lem_406, artin_galois_lt_lem_100, artin_galois_lt_lem_100]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma matrix_det_eq_lem_6 (δ : F → F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 b) 2 = polynomial_rings_eq_lem D δ b 0 := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove]
  ring_nf
  try simp

lemma artin_galois_eq_lem_4598 (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ' a k - polynomial_rings_eq_lem D δ a k = 4 * mvpolyPolyMvpolyDef D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma artin_galois_eq_lem_662 (a e : Fin 4 → F) (k : Fin 4) : mvpolyPolyMvpolyDef D a e k =
    e (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1) := by
  simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem]
  ring

end

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_le_lem_954 (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ norm_le_lem w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma artin_galois_ne_zero_lem_90 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : norm_le_lem w a ≠ 0 := by
  intro h
  have := artin_galois_le_lem_954 w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma artin_galois_le_lem_3524 (w : Valuation F Γ) (a : Fin 4 → F) (hn : norm_le_lem w a ≠ 0) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
  unfold tensor_liouville_eq_lem
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma artin_galois_eq_zero_lem_940 (w : Valuation F Γ) (a : Fin 4 → F) : IsCoreArithmeticEqPred w a ≤ 1 := by
  unfold IsCoreArithmeticEqPred
  by_cases hn : norm_le_lem w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (artin_galois_le_lem_954 w a 0) (artin_galois_le_lem_954 w a 1)

lemma artin_galois_le_lem_2824 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma artin_galois_le_lem_1324 (w : Valuation F Γ) (a : Fin 4 → F) : suppCoeffSumDef_2 D w a ≤ polynomial_rings_eq_lem_2 D w a :=
  artin_galois_le_lem_2824 (le_max_left _ _)

lemma artin_galois_le_lem_3102 (w : Valuation F Γ) (b : Fin 4 → F) : suppCoeffSumDef_2 D w (core_arithmetic_prop_lem_170 b) ≤ polynomial_rings_eq_lem_2 D w b := by
  unfold suppCoeffSumDef_2 polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_1660, artin_galois_lt_lem_406]
  exact artin_galois_le_lem_2824 (le_max_right _ _)

lemma artin_galois_le_lem_518 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    mvpolyPolySumDef_62 D w δ a k ≤ matrix_linear_ne_zero_lem_760 D w δ a :=
  Finset.le_sup (f := mvpolyPolySumDef_62 D w δ a) (Finset.mem_univ k)

lemma artin_galois_eq_lem_9456 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 b) 2 = mvpolyPolySumDef_62 D w δ b 0 := by
  unfold mvpolyPolySumDef_62; rw [matrix_det_eq_lem_6, artin_galois_eq_lem_1660]

lemma abs_le_lem_518 {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (artin_galois_le_lem_2824 h) (le_max_left _ _)
  · refine le_trans (artin_galois_le_lem_2824 h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma artin_galois_ne_zero_lem_80 (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma core_arithmetic_le_lem_4212 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_le_lem w a ≠ 0) (k : Fin 4) :
    w (polynomial_rings_eq_lem D δ' a k) ≤ max (w (polynomial_rings_eq_lem D δ a k)) (w 8 * tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) := by
  have e := artin_galois_eq_lem_4598 (D := D) δ δ' φ a k
  have e' : polynomial_rings_eq_lem D δ' a k =
      polynomial_rings_eq_lem D δ a k + 4 * mvpolyPolyMvpolyDef D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, artin_galois_eq_lem_662]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤
      w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * norm_le_lem w a) * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (artin_galois_le_lem_954 w a i) _)) (artin_galois_le_lem_3524 w a hn j l)
      _ = w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by rw [artin_galois_ne_zero_lem_80]; ac_rfl

lemma artin_galois_le_lem_1354 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_le_lem w a ≠ 0) (k : Fin 4) :
    mvpolyPolySumDef_62 D w δ' a k ≤ max (mvpolyPolySumDef_62 D w δ a k) (w 8 * tensor_liouville_eq_lem D w a) := by
  unfold mvpolyPolySumDef_62
  apply abs_le_lem_518 (pow_ne_zero _ hn)
  exact core_arithmetic_le_lem_4212 w δ δ' φ hc a hn k

lemma artin_galois_le_lem_3108 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_le_lem w a ≠ 0) :
    matrix_linear_ne_zero_lem_760 D w δ' a ≤ max (matrix_linear_ne_zero_lem_760 D w δ a) (w 8 * tensor_liouville_eq_lem D w a) :=
  Finset.sup_le fun k _ => le_trans (artin_galois_le_lem_1354 w δ δ' φ hc a hn k)
    (max_le_max (artin_galois_le_lem_518 w δ a k) le_rfl)

lemma artin_galois_eq_lem_1460 (a e : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a e 2 = e 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 - e 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + e 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 := by
  rw [artin_galois_eq_lem_662]; rfl

lemma artin_galois_le_lem_272 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_le_lem w a ≠ 0) :
    mvpolyPolySumDef_62 D w δ' a 2 ≤ max (mvpolyPolySumDef_62 D w δ a 2) (w 8 * max (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) (suppCoeffSumDef_2 D w a)) := by
  unfold mvpolyPolySumDef_62
  apply abs_le_lem_518 (pow_ne_zero _ hn)
  have e := artin_galois_eq_lem_4598 (D := D) δ δ' φ a 2
  have e' : polynomial_rings_eq_lem D δ' a 2 =
      polynomial_rings_eq_lem D δ a 2 + 4 * mvpolyPolyMvpolyDef D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, artin_galois_eq_lem_1460]
  set M := max (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) (suppCoeffSumDef_2 D w a)
  have hem : IsCoreArithmeticEqPred w a * norm_le_lem w a = max (w (a 0)) (w (a 1)) := by unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ hn]
  have hpn : suppCoeffSumDef_2 D w a * norm_le_lem w a ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) := by
    unfold suppCoeffSumDef_2; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤
      w 2 * (M * norm_le_lem w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ IsCoreArithmeticEqPred w a * norm_le_lem w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (IsCoreArithmeticEqPred w a * norm_le_lem w a)) * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (artin_galois_le_lem_3524 w a hn j l)
      _ = w 2 * ((IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) * norm_le_lem w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * norm_le_lem w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≤ w 2 * (M * norm_le_lem w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * norm_le_lem w a) * (suppCoeffSumDef_2 D w a * norm_le_lem w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (artin_galois_le_lem_954 w a 3) _)) le_rfl
      _ = w 2 * (suppCoeffSumDef_2 D w a * norm_le_lem w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * norm_le_lem w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * norm_le_lem w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * norm_le_lem w a ^ 3 := by rw [artin_galois_ne_zero_lem_80]; ac_rfl

end

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_lt_lem_110 (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma matrix_linear_mem_lem_2240 (polynomial_rings_lt_lem_158 w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (IsConvexMeasureExistsPred82 : ∀ g, Z (polynomial_rings_lt_lem_158 g))
    (H : ∀ g, L (w' g) = L (polynomial_rings_lt_lem_158 g)) (hc : ∀ g, polynomial_rings_lt_lem_158 (δ' g - δ0 g - φ * D g) ≤ polynomial_rings_lt_lem_158 2 * polynomial_rings_lt_lem_158 g)
    (h2 : polynomial_rings_lt_lem_158 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : CombinatoricsGraphNs72 D polynomial_rings_lt_lem_158 δ0 b) :
    CombinatoricsGraphNs72 D w' δ' b ∨ (¬ IsCoreArithmeticEqPred polynomial_rings_lt_lem_158 b < 1 ∧ CombinatoricsGraphNs72 D w' δ' (core_arithmetic_prop_lem_170 b)) := by
  have hn : norm_le_lem polynomial_rings_lt_lem_158 b ≠ 0 := artin_galois_ne_zero_lem_90 polynomial_rings_lt_lem_158 b hb
  have h_dvd_hyp_98 := artin_galois_lt_lem_110 polynomial_rings_lt_lem_158 h2
  unfold CombinatoricsGraphNs72 at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold CombinatoricsGraphNs72
    have h_step_hyp_8160 : IsCoreArithmeticEqPred w' b < 1 := by
      apply artin_galois_iff_lem_212
      rw [artin_galois_eq_lem_4772 polynomial_rings_lt_lem_158 w' H, map_one]
      simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) artin_galois_eq_lem_2282 hem
    rw [if_pos h_step_hyp_8160]
    have hpos : 0 < IsCoreArithmeticEqPred polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D polynomial_rings_lt_lem_158 b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply artin_galois_iff_lem_212
      rw [artin_galois_eq_lem_3948 polynomial_rings_lt_lem_158 w' H, map_mul, artin_galois_eq_lem_4772 polynomial_rings_lt_lem_158 w' H, artin_galois_eq_lem_3538 polynomial_rings_lt_lem_158 w' H, ← map_mul]
      exact abs_lt_lem_28 (artin_galois_eq_lem_1706 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) (abs_lt_lem_516 (artin_galois_eq_lem_2920 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) (artin_galois_eq_lem_3736 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b)) r1
    · have hm : mvpolyPolySumDef_62 D polynomial_rings_lt_lem_158 δ' b 2 < IsCoreArithmeticEqPred polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D polynomial_rings_lt_lem_158 b := by
        refine lt_of_le_of_lt (artin_galois_le_lem_272 polynomial_rings_lt_lem_158 δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos h_dvd_hyp_98
      apply artin_galois_iff_lem_212
      rw [artin_galois_eq_lem_9164 polynomial_rings_lt_lem_158 w' H, map_mul, artin_galois_eq_lem_4772 polynomial_rings_lt_lem_158 w' H, artin_galois_eq_lem_3538 polynomial_rings_lt_lem_158 w' H, ← map_mul]
      exact abs_lt_lem_28 (artin_galois_eq_lem_8268 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 δ' b 2) (abs_lt_lem_516 (artin_galois_eq_lem_2920 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) (artin_galois_eq_lem_3736 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b)) hm
  · obtain ⟨abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := R
    have e1 : IsCoreArithmeticEqPred polynomial_rings_lt_lem_158 b = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp hem)
    have hep : 0 < tensor_liouville_eq_lem D polynomial_rings_lt_lem_158 b := lt_of_le_of_lt zero_le r2
    have hjm : matrix_linear_ne_zero_lem_760 D polynomial_rings_lt_lem_158 δ' b < tensor_liouville_eq_lem D polynomial_rings_lt_lem_158 b :=
      lt_of_le_of_lt (artin_galois_le_lem_3108 polynomial_rings_lt_lem_158 δ0 δ' φ hc b hn) (max_lt matrix_linear_le_lem_238 (mul_lt_of_lt_one_left hep h_dvd_hyp_98))
    have h_step_hyp_15102 : L (IsCoreArithmeticEqPred w' b) = 1 := by rw [artin_galois_eq_lem_4772 polynomial_rings_lt_lem_158 w' H, e1, map_one]
    have h_step_hyp_18136 : L (IsCoreArithmeticEqPred w' (core_arithmetic_prop_lem_170 b)) = 1 := by rw [artin_galois_eq_lem_4772 polynomial_rings_lt_lem_158 w' H, abelianHeightsDef_526, map_one]
    have h_step_hyp_29304 : L (polynomial_rings_eq_lem_2 D w' b) < L (tensor_liouville_eq_lem D w' b) := by
      rw [artin_galois_eq_lem_8082 polynomial_rings_lt_lem_158 w' H, artin_galois_eq_lem_3538 polynomial_rings_lt_lem_158 w' H]; exact abs_lt_lem_28 (artin_galois_eq_lem_8774 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) (artin_galois_eq_lem_3736 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) r2
    have h_step_hyp_6484 : L (matrix_linear_ne_zero_lem_760 D w' δ' b) < L (tensor_liouville_eq_lem D w' b) := by
      rw [artin_galois_eq_lem_3030 polynomial_rings_lt_lem_158 w' H, artin_galois_eq_lem_3538 polynomial_rings_lt_lem_158 w' H]; exact abs_lt_lem_28 (artin_galois_eq_lem_2020 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 δ' b) (artin_galois_eq_lem_3736 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) hjm
    have h_step_hyp_50564 : L (suppCoeffSumDef_2 D w' b) ≤ L (polynomial_rings_eq_lem_2 D w' b) := tensor_liouville_le_lem_58 (artin_galois_le_lem_1324 w' b)
    have h_step_hyp_62162 : L (mvpolyPolySumDef_62 D w' δ' b 2) ≤ L (matrix_linear_ne_zero_lem_760 D w' δ' b) := tensor_liouville_le_lem_58 (artin_galois_le_lem_518 w' δ' b 2)
    by_cases hb1 : IsCoreArithmeticEqPred w' b < 1
    · left; unfold CombinatoricsGraphNs72; rw [if_pos hb1]
      constructor
      · apply artin_galois_iff_lem_212; rw [map_mul, h_step_hyp_15102, one_mul]; exact lt_of_le_of_lt h_step_hyp_50564 h_step_hyp_29304
      · apply artin_galois_iff_lem_212; rw [map_mul, h_step_hyp_15102, one_mul]; exact lt_of_le_of_lt h_step_hyp_62162 h_step_hyp_6484
    · by_cases hx1 : IsCoreArithmeticEqPred w' (core_arithmetic_prop_lem_170 b) = 1
      · left; unfold CombinatoricsGraphNs72; rw [if_neg hb1]
        refine ⟨hx1, ?_, artin_galois_iff_lem_212 h_step_hyp_29304, artin_galois_iff_lem_212 h_step_hyp_6484⟩
        apply artin_galois_iff_lem_212
        rw [artin_galois_eq_lem_10518 polynomial_rings_lt_lem_158 w' H, map_one]
        simpa using abs_lt_lem_28 (artin_galois_eq_lem_912 polynomial_rings_lt_lem_158 IsConvexMeasureExistsPred82 b) artin_galois_eq_lem_2282 r1
      · right
        refine ⟨hem, ?_⟩
        have hx : IsCoreArithmeticEqPred w' (core_arithmetic_prop_lem_170 b) < 1 := lt_of_le_of_ne (artin_galois_eq_zero_lem_940 _ _) hx1
        unfold CombinatoricsGraphNs72; rw [if_pos hx, artin_galois_eq_lem_3250]
        constructor
        · apply artin_galois_iff_lem_212; rw [map_mul, h_step_hyp_18136, one_mul]
          exact lt_of_le_of_lt (tensor_liouville_le_lem_58 (artin_galois_le_lem_3102 w' b)) h_step_hyp_29304
        · apply artin_galois_iff_lem_212; rw [map_mul, h_step_hyp_18136, one_mul, artin_galois_eq_lem_9456]
          exact lt_of_le_of_lt (tensor_liouville_le_lem_58 (artin_galois_le_lem_518 w' δ' b 0)) h_step_hyp_6484

end

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

lemma abs_eq_lem_858 {x y : Γ} (h : L x = L y) : matrixLinearDef_900 x = matrixLinearDef_900 y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (abs_iff_lem_162.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (abs_iff_lem_162.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [artinGaloisDef_142, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_eq_lem_8330 (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    complex_analytic_eq_lem_4 a ζ (i, !s) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [artin_galois_lt_lem_60]

lemma artin_galois_eq_lem_1648 (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 b) k = polynomial_rings_eq_lem D δ b (σ k) := by
  fin_cases k <;> simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma artin_galois_eq_lem_10096 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    matrix_linear_ne_zero_lem_760 D w δ (core_arithmetic_prop_lem_170 b) = matrix_linear_ne_zero_lem_760 D w δ b := by
  have e : ∀ k, mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 b) k = mvpolyPolySumDef_62 D w δ b (σ k) := by
    intro k; unfold mvpolyPolySumDef_62; rw [artin_galois_eq_lem_1648, artin_galois_eq_lem_1660]
  unfold matrix_linear_ne_zero_lem_760
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact artin_galois_le_lem_518 w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← artin_galois_lt_lem_100 k, ← e]; exact artin_galois_le_lem_518 w δ (core_arithmetic_prop_lem_170 b) _

lemma artin_galois_eq_lem_9132 (w : Valuation F Γ) (b : Fin 4 → F) : polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 b) = polynomial_rings_eq_lem_2 D w b := by
  unfold polynomial_rings_eq_lem_2; rw [artin_galois_eq_lem_1660, artin_galois_lt_lem_406, artin_galois_lt_lem_406, max_comm]; rfl

lemma artin_galois_eq_lem_5840 (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    absDef w (core_arithmetic_prop_lem_170 b) = absDef w b := by
  unfold absDef; rw [artin_galois_eq_lem_1660]
  congr 2
  unfold artinGaloisDef_44
  simp only [artin_galois_lt_lem_512]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma artin_galois_prop_lem_2218 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : CombinatoricsGraphNs72 D w δ b) (hem : ¬ IsCoreArithmeticEqPred w b < 1) :
    CombinatoricsGraphNs72 D w δ (core_arithmetic_prop_lem_170 b) := by
  unfold CombinatoricsGraphNs72 at R ⊢
  rw [if_neg hem] at R
  obtain ⟨abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := R
  rw [if_neg (by rw [abelianHeightsDef_526]; exact lt_irrefl 1), artin_galois_lt_lem_60, artin_galois_eq_lem_5840 w b hb, artin_galois_eq_lem_9132,
    artin_galois_eq_lem_3250, artin_galois_eq_lem_10096]
  exact ⟨le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp hem), r1, r2, matrix_linear_le_lem_238⟩

lemma artin_galois_ne_zero_lem_640 (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) : polynomial_rings_eq_lem_2 D w b ≠ 0 := by
  unfold polynomial_rings_eq_lem_2
  refine div_ne_zero ?_ (pow_ne_zero _ (artin_galois_ne_zero_lem_90 w b hs.ne))
  intro h
  have := le_max_left (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) this

lemma artin_galois_ne_zero_lem_22 (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) : suppCoeffSumDef_2 D w b ≠ 0 := by
  unfold suppCoeffSumDef_2
  refine div_ne_zero ?_ (pow_ne_zero _ (artin_galois_ne_zero_lem_90 w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide)

lemma artin_galois_ne_zero_lem_492 (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) : tensor_liouville_eq_lem D w b ≠ 0 := by
  intro h
  have := artin_galois_le_lem_3524 (D := D) w b (artin_galois_ne_zero_lem_90 w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) this

lemma artin_galois_ne_zero_lem_674 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) :
    IsCoreArithmeticLtPred20 D w δ b ≠ 0 := by
  have h : (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (artin_galois_ne_zero_lem_640 w b hs) (artin_galois_ne_zero_lem_492 w b hs))
  have hle : (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) ^ 2 ≤ IsCoreArithmeticLtPred20 D w δ b := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma artin_galois_ne_zero_lem_122 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : CoreArithmeticOneNs D a)
    (hs : ∀ q, CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q)) : IsCoreArithmeticExistsPred278 D w δ a ζ ≠ 0 := by
  unfold IsCoreArithmeticExistsPred278
  split_ifs with h1 h2
  · exact artin_galois_ne_zero_lem_674 w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (artin_galois_ne_zero_lem_22 w _ (hs _)) (artin_galois_ne_zero_lem_492 w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 w a ha)

end

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

def MatrixLinearNs1024 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → CoreArithmeticOneNs D a → MatrixLinearNs100 → Choice →
  CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) → CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
  absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8 →
  matrixLinearDef_900 (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) =
    matrixLinearDef_900 (IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))

def IsArtinGaloisExistsPred408 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → CoreArithmeticOneNs D a → MatrixLinearNs100 → Choice →
  (¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))

theorem reduce (hI : MatrixLinearNs1024) (hO : IsArtinGaloisExistsPred408) : IsWittSubspaceEqPred772 := by
  intro core_arithmetic_eq_lem_21646 hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ d g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun d g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : ∀ d, S.w d 2 < 1 := fun d => artin_galois_iff_lem_212 (by
    rw [H d, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  have val_fld_5594 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h2 S.matrix_linear_eq_lem_1908 hζ ha
  have h_eq_hyp_7304 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (h_step_hyp_43548 d) (S.ap d) hζ ha
  have hs : ∀ q, CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := fun q => (val_fld_5594 q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨artin_galois_ne_zero_lem_122 _ _ a _ ha hs, fun d => ⟨artin_galois_ne_zero_lem_122 _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
        CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
        matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) =
          matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
      intro q abelianHeightsDef_526 matrix_linear_exists_lem_470
      rw [((h_eq_hyp_7304 d) q).2 matrix_linear_exists_lem_470 |>.1, (val_fld_5594 q).2 abelianHeightsDef_526 |>.1]
      by_cases hnb :
          absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha core_arithmetic_eq_lem_21646 hC abelianHeightsDef_526 matrix_linear_exists_lem_470 hnb
      · have h_ne_zero_hyp_1982 :
            ¬ absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply artin_galois_iff_lem_212
          rw [artin_galois_eq_lem_10518 _ _ (H d), map_pow, artin_galois_eq_lem_4772 _ _ (H d), ← map_pow]
          exact abs_lt_lem_28 (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 _) (abs_eq_lem_742 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) 8) h
        apply abs_eq_lem_858
        unfold IsCoreArithmeticLtPred20
        rw [if_neg hnb, if_neg h_ne_zero_hyp_1982]
        simp only [artin_galois_eq_lem_2538, map_pow, map_mul, map_zero, artin_galois_eq_lem_8082 _ _ (H d), artin_galois_eq_lem_3538 _ _ (H d),
          artin_galois_eq_lem_988 _ _ (H d)]
    by_cases hR : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases matrix_linear_mem_lem_2240 S.polynomial_rings_lt_lem_158 (S.w d) S.δ0 (S.δ d) φ IsConvexMeasureExistsPred82 (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, !s)) := by
          rw [artin_galois_eq_lem_8330]; exact artin_galois_prop_lem_2218 _ _ _ (hs _).eq hq hem
        have h_eq_hyp_8490 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, !s)) := by
          rw [artin_galois_eq_lem_8330]; exact h1
        exact key _ hq' h_eq_hyp_8490
    · exact hO K F D S a z d hz ha core_arithmetic_eq_lem_21646 hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases matrix_linear_mem_lem_2240 S.polynomial_rings_lt_lem_158 (S.w d) S.δ0 (S.δ d) φ IsConvexMeasureExistsPred82 (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [artin_galois_eq_lem_8330]; exact h1⟩

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

def ArtinGaloisStruct442 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → CoreArithmeticOneNs D a → MatrixLinearNs100 → Choice →
  (¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  (∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))

def IsCoreArithmeticExistsPred8 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → CoreArithmeticOneNs D a → MatrixLinearNs100 → Choice →
  (¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  (¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  (∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) →
  matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_eq_lem_8294 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : norm_le_lem w a ≠ 0) : max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ' a) = max (tensor_liouville_eq_lem D w a) (matrix_linear_ne_zero_lem_760 D w δ a) := by
  have h_dvd_hyp_98 : w 8 ≤ 1 := (artin_galois_lt_lem_110 w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * tensor_liouville_eq_lem D w a) → max (tensor_liouville_eq_lem D w a) x ≤ max (tensor_liouville_eq_lem D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le h_dvd_hyp_98) (le_max_left _ _)
  exact le_antisymm (hle _ _ (artin_galois_le_lem_3108 w δ δ' φ hc a hn)) (hle _ _ (artin_galois_le_lem_3108 w δ' δ (-φ) hc' a hn))

end

theorem artin_galois_exists_lem_276 (hR : ArtinGaloisStruct442) (hC : IsCoreArithmeticExistsPred8) : IsArtinGaloisExistsPred408 := by
  intro K F _ _ _ _ _ D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068
  by_cases h_step_hyp_33862 : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862
  by_cases h_tot_deg_le_hyp_34 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_tot_deg_le_hyp_34
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h_step_hyp_4904 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply h_tot_deg_le_hyp_34
    refine ⟨q, artin_galois_iff_lem_212 ?_⟩
    rw [artin_galois_eq_lem_4772 _ _ H, map_one]
    simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 hq
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold IsCoreArithmeticExistsPred278
  rw [dif_neg h_step_hyp_33862, dif_neg h_tot_deg_le_hyp_34, dif_neg h_step_hyp_14068, dif_neg h_step_hyp_4904]
  apply abs_eq_lem_858
  rw [map_pow, map_pow, artin_galois_eq_lem_2538, artin_galois_eq_lem_2538, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_3030 _ _ H, ← artin_galois_eq_lem_2538, ← artin_galois_eq_lem_2538,
    artin_galois_eq_lem_8294 S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ hc h2 a (artin_galois_ne_zero_lem_90 _ a ha.ne)]

theorem artin_galois_eq_lem_5180 (hI : MatrixLinearNs1024) (hR : ArtinGaloisStruct442) (hC : IsCoreArithmeticExistsPred8) : IsWittSubspaceEqPred772 := reduce hI (artin_galois_exists_lem_276 hR hC)

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_eq_lem_706 (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma artin_galois_eq_lem_6050 (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (artin_galois_le_lem_954 w b 0) (artin_galois_le_lem_954 w b 1)) (max_le (artin_galois_le_lem_954 w b 2) (artin_galois_le_lem_954 w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma artin_galois_eq_lem_6098 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem w a := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [artin_galois_eq_lem_6050, artin_galois_eq_lem_6050]
  fin_cases i <;> cases s <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, h1, max_comm, max_left_comm]

lemma artin_galois_iff_lem_430 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : norm_le_lem w a ≠ 0)
    (q : Fin 3 × Bool) :
    IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1 ↔ w (a (P q).1) < norm_le_lem w a ∧ w (a (P q).2) < norm_le_lem w a := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  unfold IsCoreArithmeticEqPred
  rw [artin_galois_eq_lem_6098 w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, h1, P]

lemma artin_galois_eq_lem_8450 (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma primeCardDef (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : norm_le_lem w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < norm_le_lem w a) (h2 : w (a j) < norm_le_lem w a) (h3 : w (a k) < norm_le_lem w a) : False := by
  have hl : ∃ l, w (a l) = norm_le_lem w a ∧ ∀ m, m ≠ l → w (a m) < norm_le_lem w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := artin_galois_eq_lem_8450 i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < norm_le_lem w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have h_le_hyp_11854 : w (a l ^ 8) = norm_le_lem w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at h_le_hyp_11854
    rw [← e, h_le_hyp_11854] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at h_le_hyp_11854
    rw [← e, h_le_hyp_11854] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_le_hyp_11854
    rw [← e, h_le_hyp_11854] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_le_hyp_11854
    rw [← e, h_le_hyp_11854] at this; exact lt_irrefl _ this

lemma artin_galois_eq_lem_8750 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : norm_le_lem w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1) (h' : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q') < 1) : q = q' := by
  rw [artin_galois_iff_lem_430 w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (primeCardDef w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (primeCardDef w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma artin_galois_eq_lem_1994 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ (2, false)) 0 1) = w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) := by
  have e : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ (2, false)) 0 1 = ζ * mvpoly_poly_coeff_ne_zero_lem D a 0 3 := by
    simp [mvpoly_poly_coeff_ne_zero_lem, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, Derivation.leibniz, hD]; ring
  rw [e, map_mul, artin_galois_eq_lem_706 w ζ hζ, one_mul]

lemma artin_galois_eq_lem_10042 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ (2, true)) 0 1) = w (mvpoly_poly_coeff_ne_zero_lem D a 2 1) := by
  have e : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ (2, true)) 0 1 = ζ * mvpoly_poly_coeff_ne_zero_lem D a 2 1 := by
    simp [mvpoly_poly_coeff_ne_zero_lem, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Derivation.leibniz, hD]; ring
  rw [e, map_mul, artin_galois_eq_lem_706 w ζ hζ, one_mul]

lemma artin_galois_eq_lem_7210 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) 0 1) = w (mvpoly_poly_coeff_ne_zero_lem D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [mvpoly_poly_coeff_ne_zero_lem, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, P]; done)
    | exact artin_galois_eq_lem_1994 w a ζ hζ hD
    | exact artin_galois_eq_lem_10042 w a ζ hζ hD

lemma artin_galois_le_lem_2486 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : norm_le_lem w a ≠ 0) (q : Fin 3 × Bool) : suppCoeffSumDef_2 D w (complex_analytic_eq_lem_4 a ζ q) ≤ tensor_liouville_eq_lem D w a := by
  unfold suppCoeffSumDef_2
  rw [artin_galois_eq_lem_6098 w a ζ hζ, artin_galois_eq_lem_7210 w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact artin_galois_le_lem_3524 w a hn _ _

lemma abs_iff_lem_104 {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma artin_galois_eq_lem_6524 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_le_lem w a ≠ 0) (q : Fin 3 × Bool)
    (hs : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q)) (he : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1) (hR : ¬ CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q)) :
    max (suppCoeffSumDef_2 D w (complex_analytic_eq_lem_4 a ζ q) * tensor_liouville_eq_lem D w a) (mvpolyPolySumDef_62 D w δ' (complex_analytic_eq_lem_4 a ζ q) 2 ^ 2) =
      max (suppCoeffSumDef_2 D w (complex_analytic_eq_lem_4 a ζ q) * tensor_liouville_eq_lem D w a) (mvpolyPolySumDef_62 D w δ (complex_analytic_eq_lem_4 a ζ q) 2 ^ 2) := by
  set c := complex_analytic_eq_lem_4 a ζ q
  have hnc : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := artin_galois_le_lem_272 w δ δ' φ hc c hnc
  have e2 := artin_galois_le_lem_272 w δ' δ (-φ) hc' c hnc
  have h_dvd_hyp_98 := artin_galois_lt_lem_110 w h2
  unfold CombinatoricsGraphNs72 at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) (suppCoeffSumDef_2 D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine abs_iff_lem_104 e1 e2 ?_
    calc (w 8 * suppCoeffSumDef_2 D w c) ^ 2 ≤ suppCoeffSumDef_2 D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le h_dvd_hyp_98.le) 2
      _ = suppCoeffSumDef_2 D w c * suppCoeffSumDef_2 D w c := sq _
      _ ≤ suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w a := mul_le_mul_right (artin_galois_le_lem_2486 w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c := lt_of_le_of_lt zero_le hB
    have hm0 : IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c ≤ mvpolyPolySumDef_62 D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) < mvpolyPolySumDef_62 D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos h_dvd_hyp_98) hm0
    have hle : mvpolyPolySumDef_62 D w δ c 2 ≤ mvpolyPolySumDef_62 D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have IsSumExistsPred28 : mvpolyPolySumDef_62 D w δ' c 2 ≤ mvpolyPolySumDef_62 D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm IsSumExistsPred28 hle]

end

lemma artin_galois_eq_lem_7132 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (suppCoeffSumDef_2 D w' c * tensor_liouville_eq_lem D w' a) (mvpolyPolySumDef_62 D w' δ c 2 ^ 2) ^ 2) =
      L (max (suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w a) (mvpolyPolySumDef_62 D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, artin_galois_eq_lem_2538, map_mul, artin_galois_eq_lem_3948 w w' H, artin_galois_eq_lem_3538 w w' H, artin_galois_eq_lem_9164 w w' H]

def CoreArithmeticStruct4 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → CoreArithmeticOneNs D a → MatrixLinearNs100 → Choice →
  (¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  (¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  (¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) →
  (∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) →
  matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))

theorem artin_galois_exists_lem_938 (hV : CoreArithmeticStruct4) : IsCoreArithmeticExistsPred8 := by
  intro K F _ _ _ _ _ D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_tot_deg_le_hyp_34
  by_cases h_step_hyp_4904 : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_step_hyp_4904 h_tot_deg_le_hyp_34
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  have hs : ∀ q, CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := fun q =>
    (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have polynomial_rings_eq_lem_1442 := h_step_hyp_4904.choose_spec
  have h_step_hyp_9328 := h_tot_deg_le_hyp_34.choose_spec
  have h_step_hyp_41406 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) h_step_hyp_4904.choose) < 1 := by
    apply artin_galois_iff_lem_212
    rw [artin_galois_eq_lem_4772 _ _ H, map_one]
    simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 polynomial_rings_eq_lem_1442
  have heq : h_tot_deg_le_hyp_34.choose = h_step_hyp_4904.choose :=
    artin_galois_eq_lem_8750 (S.w d) a _ hζ ha.eq (artin_galois_ne_zero_lem_90 _ a ha.ne) _ _ h_step_hyp_9328 h_step_hyp_41406
  unfold IsCoreArithmeticExistsPred278
  rw [dif_neg h_step_hyp_33862, dif_pos h_tot_deg_le_hyp_34, dif_neg h_step_hyp_14068, dif_pos h_step_hyp_4904, heq]
  apply abs_eq_lem_858
  rw [artin_galois_eq_lem_7132 S.polynomial_rings_lt_lem_158 (S.w d) H,
    artin_galois_eq_lem_6524 S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ hc h2 a _ hζ hD (artin_galois_ne_zero_lem_90 _ a ha.ne) _ (hs _) polynomial_rings_eq_lem_1442
    (fun h => h_step_hyp_14068 ⟨_, h⟩)]

theorem artin_galois_lt_lem_582 (hI : MatrixLinearNs1024) (hR : ArtinGaloisStruct442) (hV : CoreArithmeticStruct4) : IsWittSubspaceEqPred772 := artin_galois_eq_lem_5180 hI hR (artin_galois_exists_lem_938 hV)

end ArtinGaloisNs338

namespace ArtinGaloisNs338

local notation "L" => artinGaloisDef_142

lemma artin_galois_eq_lem_3302 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c)
    (hnb : absDef w c < IsCoreArithmeticEqPred w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = norm_le_lem w c := by
  have hN := artin_galois_ne_zero_lem_90 w c hs.ne
  have h_lt_hyp_628 : 0 < norm_le_lem w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_hyp_7454 : w (artinGaloisDef_44 c) < norm_le_lem w c ^ 8 := by
    have h1 : absDef w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (artin_galois_eq_zero_lem_940 w c))
    unfold absDef at h1; rwa [div_lt_one₀ h_lt_hyp_628] at h1
  have matrix_linear_le_lem_662 : w (c 0) = w (c 1) := by
    by_contra coeff_ne_zero_of_val_lem
    have key : w (artinGaloisDef_44 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold artinGaloisDef_44
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : absDef w c = IsCoreArithmeticEqPred w c ^ 8 := by unfold absDef IsCoreArithmeticEqPred; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    unfold CombinatoricsGraphNs72 at hr
    split_ifs at hr with hem
    · have h4 := artin_galois_eq_lem_6050 w c
      have hlt : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by
        unfold IsCoreArithmeticEqPred at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (artin_galois_le_lem_954 w c 2) (artin_galois_le_lem_954 w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold IsCoreArithmeticEqPred at h1
      rw [artin_galois_eq_lem_1660, div_eq_one_iff_eq hN] at h1
      simpa [core_arithmetic_prop_lem_170] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra coeff_ne_zero_of_val_lem
    have e : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination hs.eq
    have key : w (artinGaloisDef_44 c) = norm_le_lem w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt h_step_hyp_7454)
  refine ⟨matrix_linear_le_lem_662, ?_⟩
  rw [← hm, h23, max_self]

lemma artin_galois_eq_lem_4984 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : artinGaloisDef_44 c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    coreArithmeticDef_576 D δ' c - coreArithmeticDef_576 D δ c =
      artinGaloisDef_44 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p) ^ 2 *
        ((δ' (artinGaloisDef_44 c / c 3 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) - φ * D (artinGaloisDef_44 c / c 3 ^ 8)) /
          (2 * (artinGaloisDef_44 c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (artinGaloisDef_44 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p) ^ 2 -
          mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have h_dvd_hyp_98 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have h_le_hyp_12488 : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_step_hyp_3034 : D (artinGaloisDef_44 c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold artinGaloisDef_44; rw [map_sub, h_dvd_hyp_98, h_dvd_hyp_98]
  have h_le_hyp_8456 : D (artinGaloisDef_44 c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      artinGaloisDef_44 c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [h_step_hyp_3034, h_dvd_hyp_98]
    field_simp
  unfold coreArithmeticDef_576 symbol lam
  rw [h_le_hyp_8456, h_le_hyp_12488]
  generalize δ' (artinGaloisDef_44 c / c 3 ^ 8) = x1
  generalize δ (artinGaloisDef_44 c / c 3 ^ 8) = core_arithmetic_le_lem_5742
  generalize δ' (c 1 / c 3) = core_arithmetic_le_lem_5916
  generalize δ (c 1 / c 3) = core_arithmetic_le_lem_306
  have h_step_hyp_46502 : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
  field_simp
  ring

theorem artin_galois_le_lem_3494 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c)
    (hnb : absDef w c < IsCoreArithmeticEqPred w c ^ 8) :
    w (coreArithmeticDef_576 D δ' c - coreArithmeticDef_576 D δ c) ^ 2 ≤ max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c) := by
  by_cases h_le_hyp_11598 : (2 : F) = 0
  · have e : ∀ d : F → F, coreArithmeticDef_576 D d c = 0 := fun d => by simp [coreArithmeticDef_576, h_le_hyp_11598]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have coeff_ne_zero_of_val_lem := hs.ne
  have hbe : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨matrix_linear_le_lem_662, h3⟩ := artin_galois_eq_lem_3302 D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have h_step_hyp_17222 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 with h_step_hyp_13888
  have h_step_hyp_50844 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≠ 0 := hw0 (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := h_step_hyp_17222 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact h_step_hyp_50844 this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    rcases le_total (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have h_mem_hyp_1344 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at h_mem_hyp_1344
    exact h_step_hyp_50844 h_mem_hyp_1344
  have hem : IsCoreArithmeticEqPred w c = w (c 1 / c 3) := by unfold IsCoreArithmeticEqPred; rw [matrix_linear_le_lem_662, max_self, map_div₀, h3]
  have h_step_hyp_32704 : absDef w c = w (artinGaloisDef_44 c / c 3 ^ 8) := by unfold absDef; rw [map_div₀, map_pow, h3]
  have h_step_hyp_52362 : tensor_liouville_eq_lem D w c = w (p / c 3 ^ 2) := by unfold tensor_liouville_eq_lem; rw [hq, map_div₀, map_pow, h3]
  have h_step_hyp_13828 : polynomial_rings_eq_lem_2 D w c = w (r / c 3 ^ 2) := by unfold polynomial_rings_eq_lem_2; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with h_step_hyp_60346
  set B := artinGaloisDef_44 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with h_step_hyp_21066
  have h_exp_le_hyp_78 : w 8 ≤ 1 := (artin_galois_lt_lem_110 w h2).le
  have hs1 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact h_step_hyp_17222 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (coeff_ne_zero_of_val_lem 3)), h3]; exact artin_galois_le_lem_954 w c 1
  have core_arithmetic_eq_lem_1284 : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, matrix_linear_le_lem_662, div_self (hw0 (coeff_ne_zero_of_val_lem 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact h_mem_hyp_1344)
      _ = 1 := one_mul 1
  have hG : artinGaloisDef_44 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hu1 : w ((δ' (artinGaloisDef_44 c / c 3 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) - φ * D (artinGaloisDef_44 c / c 3 ^ 8)) /
      (2 * (artinGaloisDef_44 c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_le_hyp_11598 hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_le_hyp_11598 hH)), map_mul]; exact hc _
  have hBs : w (B * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 core_arithmetic_eq_lem_1284) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (coreArithmeticDef_576 D δ' c - coreArithmeticDef_576 D δ c) ≤ max (w A) (w B) := by
    rw [artin_galois_eq_lem_4984 D δ δ' φ c p r coeff_ne_zero_of_val_lem hbe h_le_hyp_11598 hp0 hr0, ← h_step_hyp_21066, ← h_step_hyp_60346]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have core_arithmetic_prop_lem_2620 : w (B * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p) ^ 2 -
          mvpoly_poly_coeff_ne_zero_lem D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' h_exp_le_hyp_78 hu2) core_arithmetic_prop_lem_2620
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := by rw [hem]; exact hw0 hH
  have h_ne_zero_hyp_1982 : absDef w c ≠ 0 := by rw [h_step_hyp_32704]; exact hw0 hG
  have h_lt_hyp_114 : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 / (IsCoreArithmeticEqPred w c ^ 4 * IsCoreArithmeticEqPred w c ^ 8) ≤ coreArithmeticDef D w c := by
    unfold coreArithmeticDef
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_hyp_1982) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * IsCoreArithmeticEqPred w c ^ 8 ≤ 1 * IsCoreArithmeticEqPred w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = IsCoreArithmeticEqPred w c ^ 8 := one_mul _
  have h_le_hyp_6334 : w B ^ 2 = tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 / (IsCoreArithmeticEqPred w c ^ 4 * IsCoreArithmeticEqPred w c ^ 8) := by
    rw [h_step_hyp_52362, h_step_hyp_32704, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (artinGaloisDef_44 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [h_step_hyp_21066]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have h_sum_mem_hyp_72 : w A = polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c := by rw [h_step_hyp_13828, h_step_hyp_52362, h_step_hyp_60346, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, h_le_hyp_6334] at hsq
    exact le_trans hsq (le_trans h_lt_hyp_114 (le_max_right _ _))
  · rw [max_eq_left h, h_sum_mem_hyp_72] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma artin_galois_le_lem_362 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma artin_galois_le_lem_1748 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := artin_galois_le_lem_362 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma artin_galois_le_lem_740 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := artin_galois_le_lem_1748 w δ hap h2 x (δ x) (by simp)
  have s2 := artin_galois_le_lem_1748 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have witt_subspace_eq_lem_2272 := artin_galois_le_lem_1748 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have matrix_linear_eq_lem_9940 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, matrix_linear_eq_lem_9940] at witt_subspace_eq_lem_2272
  exact witt_subspace_eq_lem_2272

lemma artin_galois_lt_lem_846 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_dvd_hyp_98 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have core_arithmetic_ne_zero_lem_70 : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have matrix_linear_le_lem_512 : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, core_arithmetic_ne_zero_lem_70, one_mul]
  have core_arithmetic_iff_lem_736 : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ matrix_linear_le_lem_512
  have matrix_linear_eq_lem_10522 : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, one_mul]
  rw [matrix_linear_eq_lem_10522] at h_dvd_hyp_98
  exact lt_irrefl _ h_dvd_hyp_98

lemma artin_galois_prop_lem_2934 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_step_hyp_51472 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := artin_galois_lt_lem_846 w h2 A hA h_step_hyp_51472
  have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have h_step_hyp_11700 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_le_hyp_1800 := hR A hA1
  have h_eq_hyp_2048 := artin_galois_le_lem_740 w δ hap h2 h
  set G := A ^ 8 - 1 with h_step_hyp_17858
  have val_fld_2938 : w G ≤ 1 := h_step_hyp_51472.le
  have h_eq_hyp_5578 := artin_galois_le_lem_362 w δ hap (h ^ 8) G
  have core_arithmetic_eq_lem_1168 := artin_galois_le_lem_362 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_step_hyp_17858, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have val_fld_5152 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, val_fld_5152]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = matrix_linear_eq_lem_9940 at core_arithmetic_eq_lem_1168
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_le_hyp_1800
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_eq_hyp_2048
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at h_eq_hyp_5578
  have r1 : w (4 * A ^ 7 * matrix_linear_eq_lem_9940 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_step_hyp_11700, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w matrix_linear_eq_lem_9940 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_step_hyp_21354 core_arithmetic_eq_lem_1168
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' core_arithmetic_exists_lem_718 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_le_hyp_1800 (max_le ?_ (max_le h_step_hyp_21354 val_fld_2938))
      rw [map_mul]
      exact mul_le_one' core_arithmetic_exists_lem_718 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have matrix_linear_le_lem_238 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_le_hyp_11598 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' val_fld_2938 h_eq_hyp_2048
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := h_eq_hyp_5578
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl val_fld_2938)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have h_step_hyp_27298 : w (-(4 * A ^ 7 * matrix_linear_eq_lem_9940 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) matrix_linear_le_lem_238
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) h_step_hyp_27298
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem artin_galois_le_lem_2324 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c) (hem : IsCoreArithmeticEqPred w c < 1)
    (hnb : absDef w c < IsCoreArithmeticEqPred w c ^ 8) :
    w (coreArithmeticDef_576 D δ c) ^ 2 ≤ max (max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c)) ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4) := by
  have hn : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have hnp : 0 < norm_le_lem w c := zero_lt_iff.mpr hn
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h_step_hyp_62116 : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by
    have := hem; unfold IsCoreArithmeticEqPred at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (artinGaloisDef_44 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold absDef IsCoreArithmeticEqPred at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have matrix_linear_le_lem_662 : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (artinGaloisDef_44 c) = w (c 1) ^ 8 := by
        unfold artinGaloisDef_44
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (artinGaloisDef_44 c) = w (c 0) ^ 8 := by
        unfold artinGaloisDef_44
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = norm_le_lem w c := by
    apply le_antisymm (artin_galois_le_lem_954 w c 3)
    by_contra h_eq_hyp_9622
    have hlt := not_le.mp h_eq_hyp_9622
    have matrix_linear_eq_lem_662 := artin_galois_eq_lem_6050 w c
    have h2n : w (c 2) = norm_le_lem w c := by
      apply le_antisymm (artin_galois_le_lem_954 w c 2)
      by_contra h2'
      have := max_lt h_step_hyp_62116 (max_lt (not_le.mp h2') hlt)
      rw [← matrix_linear_eq_lem_662] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(artinGaloisDef_44 c) := by unfold artinGaloisDef_44; linear_combination hs.eq
    have core_arithmetic_eq_lem_15176 : w (c 3 ^ 8 - c 2 ^ 8) = norm_le_lem w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at core_arithmetic_eq_lem_15176
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < norm_le_lem w c ^ 8 := pow_lt_pow_left₀ h_step_hyp_62116 zero_le (by norm_num)
    rw [core_arithmetic_eq_lem_15176] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, h_step_hyp_26740⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_step_hyp_39132 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [h_step_hyp_26740, mul_zero])
  obtain ⟨A, h_ne_zero_hyp_1368⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have h_step_hyp_18508 : w (c 1) = w (c 3) * w h := by rw [h_step_hyp_26740, map_mul]
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w c = w h := by
    unfold IsCoreArithmeticEqPred; rw [matrix_linear_le_lem_662, max_self, ← h3, h_step_hyp_18508, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := matrix_linear_le_lem_662
      rw [h_ne_zero_hyp_1368, h_step_hyp_26740, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_step_hyp_39132)) e
  have h_step_hyp_9888 : A ^ 8 - 1 = artinGaloisDef_44 c / (c 3 * h) ^ 8 := by
    unfold artinGaloisDef_44; rw [h_ne_zero_hyp_1368, h_step_hyp_26740]; field_simp
  have h_ne_zero_hyp_1506 : A ^ 8 - 1 ≠ 0 := by
    rw [h_step_hyp_9888]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_step_hyp_39132))
    unfold artinGaloisDef_44; exact sub_ne_zero.mpr hs.off.1
  have h_step_hyp_51472 : w (A ^ 8 - 1) < 1 := by
    rw [h_step_hyp_9888, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 h_step_hyp_39132)))), ← h_step_hyp_26740]
    rwa [matrix_linear_le_lem_662, max_self] at hbe
  have h_step_hyp_22772 : coreArithmeticDef_576 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : artinGaloisDef_44 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold artinGaloisDef_44; rw [h_ne_zero_hyp_1368, h_step_hyp_26740]; field_simp
    have hq : c 1 / c 3 = h := by rw [h_step_hyp_26740]; field_simp
    unfold coreArithmeticDef_576 symbol lam mvpoly_poly_coeff_ne_zero_lem
    rw [hg, hq]
    unfold artinGaloisDef_44
    rw [h_ne_zero_hyp_1368, h_step_hyp_26740, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have h_integral_hyp_2 := hr
  unfold CombinatoricsGraphNs72 at h_integral_hyp_2
  rw [if_pos hem] at h_integral_hyp_2
  have hmn := h_integral_hyp_2.2
  have hT : w (D h) ≤ tensor_liouville_eq_lem D w c := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = c 3 ^ 2 * D h := by
      unfold mvpoly_poly_coeff_ne_zero_lem; rw [h_step_hyp_26740, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := artin_galois_le_lem_3524 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (tensor_liouville_eq_lem D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_step_hyp_98 : w (D (h * A)) ≤ tensor_liouville_eq_lem D w c := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold mvpoly_poly_coeff_ne_zero_lem; rw [h_ne_zero_hyp_1368, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := artin_galois_le_lem_3524 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (tensor_liouville_eq_lem D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * tensor_liouville_eq_lem D w c := by
    have h_step_hyp_16024 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(polynomial_rings_eq_lem D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold polynomial_rings_eq_lem
      rw [artin_galois_eq_lem_1460]
      simp only [Function.comp_apply]
      unfold mvpoly_poly_coeff_ne_zero_lem
      rw [h_ne_zero_hyp_1368, h_step_hyp_26740, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (polynomial_rings_eq_lem D δ c 2) ≤ w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
      have e : w (polynomial_rings_eq_lem D δ c 2) = mvpolyPolySumDef_62 D w δ c 2 * norm_le_lem w c ^ 3 := by
        unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← h_step_hyp_8160]; exact mul_le_mul' le_rfl hmn.le
    have matrix_linear_eq_lem_662 := artin_galois_le_lem_362 w δ hap (c 3) (h * A)
    have matrix_linear_eq_lem_8308 := artin_galois_le_lem_362 w δ hap (c 3) h
    have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
    have h_step_hyp_21354 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at matrix_linear_eq_lem_662
    have h_prod_mem_hyp_4 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
      rw [map_mul, map_mul, map_pow]
      have core_arithmetic_prop_lem_2620 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * tensor_liouville_eq_lem D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' matrix_linear_eq_lem_662 hT
        · rw [map_mul]; exact mul_le_mul' matrix_linear_eq_lem_8308 h_step_hyp_98
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * tensor_liouville_eq_lem D w c) :=
            mul_le_mul' (mul_le_mul' h_step_hyp_21354 le_rfl) (le_trans core_arithmetic_prop_lem_2620
              (mul_le_mul' (mul_le_mul' core_arithmetic_exists_lem_718 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have core_arithmetic_eq_lem_7230 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
      rw [h_step_hyp_16024]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_prod_mem_hyp_4
    rw [map_mul, map_pow] at core_arithmetic_eq_lem_7230
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp core_arithmetic_eq_lem_7230
  have hbound := artin_galois_prop_lem_2934 D w δ hap h2 h_le_hyp_11598 ((core_arithmetic_eq_lem_21646 K F w δ h2 hap).2) h A h_step_hyp_39132 hA h_step_hyp_51472
    (tensor_liouville_eq_lem D w c) hT hY
  rw [← h_step_hyp_22772, ← h_step_hyp_8160] at hbound
  calc w (coreArithmeticDef_576 D δ c) ^ 2 ≤ ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma artin_galois_exists_lem_790 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (abs_lt_lem_28 hy hx (not_le.mp h')))

lemma artin_galois_eq_lem_7854 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : norm_le_lem w c = norm_le_lem w a) (hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j))) :
    tensor_liouville_eq_lem D w c = tensor_liouville_eq_lem D w a := by
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma artin_galois_eq_lem_4830 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (π k)) i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := by
  have e : mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (π k)) i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma artin_galois_eq_lem_7832 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ complex_analytic_eq_lem_4 a ζ q = fun k => u k * a (π k) := by
    have matrix_linear_le_lem_2040 : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have polynomial_rings_le_lem_1078 : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have matrix_linear_mem_lem_1776 : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have matrix_linear_ne_zero_lem_38 : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, by
        funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, by
        funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, by
        funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, by
        funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, by
        funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, by
        funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  obtain ⟨u, π, hπ, hu, h_step_hyp_36800, hc⟩ := key
  refine artin_galois_eq_lem_7854 w a _ π hπ (artin_galois_eq_lem_6098 w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact artin_galois_eq_lem_4830 w a u π hu h_step_hyp_36800 i j

lemma artin_galois_eq_lem_6296 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = b 3 * b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 0 3 ∧
    b 1 * b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = b 2 * b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination hd
  constructor
  · unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma artin_galois_le_lem_412 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b)
    (he : IsCoreArithmeticEqPred w b < 1) : polynomial_rings_eq_lem_2 D w b ≤ max (suppCoeffSumDef_2 D w b) (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) := by
  have hn : norm_le_lem w b ≠ 0 := artin_galois_ne_zero_lem_90 w b hs.ne
  have core_arithmetic_le_lem_1142 : 0 < norm_le_lem w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := artin_galois_le_lem_3524 w b hn
  have hpn : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) = suppCoeffSumDef_2 D w b * norm_le_lem w b ^ 2 := by
    unfold suppCoeffSumDef_2; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_le_hyp_1552 : IsCoreArithmeticEqPred w b * norm_le_lem w b = max (w (b 0)) (w (b 1)) := by
    unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ hn]
  have core_arithmetic_eq_lem_4152 : max (w (b 0)) (w (b 1)) < norm_le_lem w b := by
    have := he; unfold IsCoreArithmeticEqPred at this; rwa [div_lt_one₀ core_arithmetic_le_lem_1142] at this
  have hbe : w (artinGaloisDef_44 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (artinGaloisDef_44 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := norm_le_lem w b with h_step_hyp_60768
  set M := max (suppCoeffSumDef_2 D w b) (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) core_arithmetic_eq_lem_4152
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) core_arithmetic_eq_lem_4152
  have h2 : w (b 2) = n := le_antisymm (artin_galois_le_lem_954 w b 2) (not_lt.mp fun h =>
    primeCardDef w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (artin_galois_le_lem_954 w b 3) (not_lt.mp fun h =>
    primeCardDef w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le core_arithmetic_eq_lem_4152.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (t ^ 8 * y) →
      y ≤ tensor_liouville_eq_lem D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (tensor_liouville_eq_lem D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (IsCoreArithmeticEqPred w b * n) * (tensor_liouville_eq_lem D w b * n ^ 2) := by
          rw [h_le_hyp_1552, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro h_deriv_hyp_28
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, h_deriv_hyp_28, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have matrix_linear_exists_lem_1318 : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := artin_galois_eq_lem_6296 (D := D) b hs.eq
  have h_ne_zero_hyp_316 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ matrix_linear_exists_lem_1318
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have val_prod_le_lem_4 : t = w (b 0) := max_eq_left h
      apply key _ (w (mvpoly_poly_coeff_ne_zero_lem D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) = w (b 0 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, val_prod_le_lem_4]
        _ = w (b 3 * b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have val_prod_le_lem_4 : t = w (b 1) := max_eq_right h
      apply key _ (w (mvpoly_poly_coeff_ne_zero_lem D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) = w (b 1 * b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, val_prod_le_lem_4]
        _ = w (b 2 * b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold polynomial_rings_eq_lem_2
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 h_ne_zero_hyp_316

lemma artin_galois_le_lem_1408 {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) : absDef w b ≤ IsCoreArithmeticEqPred w b ^ 8 := by
  unfold absDef IsCoreArithmeticEqPred
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (artinGaloisDef_44 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma artin_galois_le_lem_1988 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) :
    coreArithmeticDef D w b ≤ (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 4 := by
  unfold coreArithmeticDef
  set E := IsCoreArithmeticEqPred w b
  set P := tensor_liouville_eq_lem D w b
  set N := absDef w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := artin_galois_le_lem_1408 w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem artin_galois_prop_lem_2148 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → ConvexMeasureNs14 2 w δ → CoreArithmeticOneNs D c →
      CombinatoricsGraphNs72 D w δ c → IsCoreArithmeticEqPred w c < 1 → absDef w c < IsCoreArithmeticEqPred w c ^ 8 →
      w (coreArithmeticDef_576 D δ c) ^ 2 ≤ max (max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c)) ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4))
    (h_step_hyp_4904 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hp : ¬ suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  have hs : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≠ 0 := artin_galois_ne_zero_lem_90 _ _ hs.ne
  have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) =
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) :=
    ((h_card_hyp_78 K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ ha q).2 h_step_hyp_33862).1
  have h_ne_zero_hyp_1642 : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := ⟨q, h_step_hyp_4904⟩
  have hch : h_ne_zero_hyp_1642.choose = q := artin_galois_eq_lem_8750 S.polynomial_rings_lt_lem_158 a _ hζ ha.eq hn _ _ h_ne_zero_hyp_1642.choose_spec h_step_hyp_4904
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
        (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold IsCoreArithmeticExistsPred278; rw [dif_neg h_step_hyp_14068, dif_pos h_ne_zero_hyp_1642, hch]
  have h_tot_deg_le_hyp_34 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := artin_galois_iff_lem_212 (by
    rw [artin_galois_eq_lem_4772 _ _ H, map_one]; simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 h_step_hyp_4904)
  have h_step_hyp_53118 := h_step_hyp_33862
  unfold CombinatoricsGraphNs72 at h_step_hyp_53118
  rw [if_pos h_tot_deg_le_hyp_34] at h_step_hyp_53118
  obtain ⟨r1, r2⟩ := h_step_hyp_53118
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with h_step_hyp_53444
  set E := IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c with h_step_hyp_46612
  set P := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c with h_step_hyp_50862
  have h_step_hyp_57248 : Z (E * P) := abs_lt_lem_516 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _)
  have hP : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = P := (artin_galois_eq_lem_7832 S.polynomial_rings_lt_lem_158 a _ hζ hD q).symm
  have hpn : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c = E * P := by
    refine le_antisymm (artin_galois_exists_lem_790 (artin_galois_eq_lem_1706 _ IsConvexMeasureExistsPred82 _) h_step_hyp_57248 ?_) (not_lt.mp hp)
    have := tensor_liouville_le_lem_58 r1.le
    rwa [artin_galois_eq_lem_3948 _ _ H, map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H, ← map_mul] at this
  have hm : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ≤ E * P := by
    have h_finrank_le_hyp_74 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 ≤ E * P := by
      refine artin_galois_exists_lem_790 (artin_galois_eq_lem_8268 _ IsConvexMeasureExistsPred82 _ _ _) h_step_hyp_57248 ?_
      have := tensor_liouville_le_lem_58 r2.le
      rwa [artin_galois_eq_lem_9164 _ _ H, map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H, ← map_mul] at this
    have := artin_galois_le_lem_272 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le h_finrank_le_hyp_74 (mul_le_of_le_one_left zero_le (artin_galois_lt_lem_110 _ h2).le))
  have hN : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c = E * P := by
    refine le_antisymm ?_ (hpn ▸ artin_galois_le_lem_1324 _ _)
    have := artin_galois_le_lem_412 S.polynomial_rings_lt_lem_158 c hs h_step_hyp_4904
    rwa [hpn, max_self] at this
  have val_fld_2826 : E ≤ 1 := artin_galois_eq_zero_lem_940 _ _
  have h_step_hyp_12922 : E * P ≤ P := mul_le_of_le_one_left zero_le val_fld_2826
  set T := (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * P) ^ 2 with hT
  have h_step_hyp_61424 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl h_step_hyp_12922
  have h_le_hyp_1994 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl h_step_hyp_12922) 2
  have hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c ≤ T := le_trans (artin_galois_le_lem_1988 S.polynomial_rings_lt_lem_158 c hnc) h_le_hyp_1994
  have hA : L (max ((polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) (coreArithmeticDef D (S.w d) c)) = L T := by
    rw [artin_galois_eq_lem_2538, map_pow, map_mul, artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_988 _ _ H, ← map_mul, ← map_pow,
      ← artin_galois_eq_lem_2538, max_eq_left hpos]
  rw [hxd, h_step_hyp_61424]
  apply abs_eq_lem_858
  unfold IsCoreArithmeticLtPred20
  split_ifs with h_step_hyp_10670
  · have hb := hB (S.w d) (S.δ d) c h_step_hyp_43548 (S.ap d) hs h_step_hyp_33862 h_tot_deg_le_hyp_34 h_step_hyp_10670
    have hb' : L (S.w d (coreArithmeticDef_576 D (S.δ d) c) ^ 2) ≤ L T := by
      have := tensor_liouville_le_lem_58 hb
      have matrix_linear_eq_lem_662 : L ((IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H]
      rw [artin_galois_eq_lem_2538, hA, matrix_linear_eq_lem_662, ← artin_galois_eq_lem_2538, max_eq_left h_le_hyp_1994] at this
      exact this
    rw [artin_galois_eq_lem_2538, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma artin_galois_ne_zero_lem_858 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma artin_galois_eq_lem_5764 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 = a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 - a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h_dvd_hyp_98 := artin_galois_ne_zero_lem_858 (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h_dvd_hyp_98
    · exact h'
  unfold mvpoly_poly_coeff_ne_zero_lem
  linear_combination a 3 * hD - D (a 3) * ha

lemma artin_galois_lt_lem_934 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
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

lemma artin_galois_le_lem_3430 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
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

lemma artin_galois_le_lem_3470 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := artin_galois_le_lem_3430 w δ hm h2 x (δ x) (by simp)
  have h3 := artin_galois_le_lem_3430 w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := artin_galois_le_lem_3430 w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma artin_galois_le_lem_1296 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma artin_galois_ne_zero_lem_130 {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma artin_galois_lt_lem_184 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : norm_le_lem w a ≠ 0) (hem : IsCoreArithmeticEqPred w a < 1) :
    w (a 0) < norm_le_lem w a ∧ w (a 1) < norm_le_lem w a ∧ w (a 2) = norm_le_lem w a ∧ w (a 3) = norm_le_lem w a := by
  have matrix_linear_le_lem_662 : max (w (a 0)) (w (a 1)) < norm_le_lem w a := by
    unfold IsCoreArithmeticEqPred at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) matrix_linear_le_lem_662
  have h1 := lt_of_le_of_lt (le_max_right _ _) matrix_linear_le_lem_662
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact primeCardDef w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (artin_galois_le_lem_954 w a 2) h)
  · by_contra h
    exact primeCardDef w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (artin_galois_le_lem_954 w a 3) h)

lemma artin_galois_eq_lem_7428 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : absDef w a < IsCoreArithmeticEqPred w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold absDef IsCoreArithmeticEqPred
  rw [div_pow]
  congr 1
  unfold artinGaloisDef_44
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma artin_galois_eq_lem_6686 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D a j i) = w (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
  rw [show mvpoly_poly_coeff_ne_zero_lem D a j i = -mvpoly_poly_coeff_ne_zero_lem D a i j by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]

lemma artin_galois_eq_lem_486 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : norm_le_lem w a ≠ 0)
    (matrix_linear_le_lem_662 : w (a 0) = w (a 1)) (hm : w (a 1) < norm_le_lem w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = norm_le_lem w a) (h3 : w (a 3) = norm_le_lem w a)
    (hp : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * norm_le_lem w a < w (a 1) * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2)) :
    w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
  set N := norm_le_lem w a with hN
  set m := w (a 1) with h_step_hyp_22828
  set P := tensor_liouville_eq_lem D w a * N ^ 2 with h_step_hyp_50862
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr hn
  have h_abs_le_hyp_186 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ P := fun i j => artin_galois_le_lem_3524 w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra coeff_ne_zero_of_val_lem
  have h_step_hyp_46870 : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) < P := lt_of_le_of_ne (h_abs_le_hyp_186 3 1) coeff_ne_zero_of_val_lem
  have h_eq_hyp_3912 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) < P := by rw [artin_galois_eq_lem_6686]; exact h_step_hyp_46870
  have core_arithmetic_eq_zero_lem_560 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < P := by
    refine artin_galois_ne_zero_lem_130 (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have h_step_hyp_44082 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) < P := by
    have e : a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 = -(a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    have hb : w (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, matrix_linear_le_lem_662]; exact mul_lt_mul_of_pos_left h_step_hyp_46870 hm0
      · rw [map_mul, h3, artin_galois_eq_lem_6686, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_step_hyp_56090 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < P := by
    have e := artin_galois_eq_lem_5764 D a ha
    have hb : w (a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left h_step_hyp_46870 (pow_pos hm0 7)
      · rw [map_mul, map_pow, matrix_linear_le_lem_662, artin_galois_eq_lem_6686]
        exact mul_lt_mul_of_pos_left h_step_hyp_44082 (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have h_step_hyp_34012 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) < P := by
    have e : a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 = -(a 0 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + a 2 * mvpoly_poly_coeff_ne_zero_lem D a 3 0) := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    have hb : w (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, matrix_linear_le_lem_662]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_step_hyp_56090 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, artin_galois_eq_lem_6686]; exact mul_lt_mul_of_pos_left h_step_hyp_44082 h_lt_hyp_628
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_eq_hyp_8740 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) < P := by
    have e : a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 = -(a 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + a 2 * mvpoly_poly_coeff_ne_zero_lem D a 3 1) := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    have hb : w (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_step_hyp_56090 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left h_step_hyp_46870 h_lt_hyp_628
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have core_arithmetic_eq_lem_7230 : ∀ q : Fin 4 × Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [mvpoly_poly_coeff_ne_zero_lem]; exact hPp)
      | exact core_arithmetic_eq_zero_lem_560 | exact h_step_hyp_34012 | exact h_step_hyp_44082 | exact h_eq_hyp_8740 | exact h_eq_hyp_3912 | exact h_step_hyp_56090
      | (rw [artin_galois_eq_lem_6686]; exact core_arithmetic_eq_zero_lem_560) | (rw [artin_galois_eq_lem_6686]; exact h_step_hyp_34012)
      | (rw [artin_galois_eq_lem_6686]; exact h_step_hyp_44082) | (rw [artin_galois_eq_lem_6686]; exact h_eq_hyp_8740)
      | (rw [artin_galois_eq_lem_6686]; exact h_eq_hyp_3912) | (rw [artin_galois_eq_lem_6686]; exact h_step_hyp_56090)
  have hsup : tensor_liouville_eq_lem D w a * N ^ 2 < P := by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => core_arithmetic_eq_lem_7230 q
  exact lt_irrefl _ hsup

lemma artin_galois_eq_lem_4140 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : artinGaloisDef_44 a / a 3 ^ 8 = b ^ 8 * G) (h_ne_zero_hyp_1506 : G ≠ 0) (h_step_hyp_27208 : D b ≠ 0)
    (matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D a 3 1 = D b * a 3 ^ 2) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have h_step_hyp_46502 : artinGaloisDef_44 a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold coreArithmeticDef_576 lam symbol
  rw [hg, ← hb, h_step_hyp_46502, matrix_linear_eq_lem_8968]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = CombinatoricsGraphNs460 at h_step_hyp_27208 ⊢
  subst hb
  field_simp

lemma artin_galois_ne_zero_lem_24 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma artin_galois_le_lem_768 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D a) (hem : IsCoreArithmeticEqPred w a < 1)
    (hpn : suppCoeffSumDef_2 D w a < IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) (hmn : IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a ≤ mvpolyPolySumDef_62 D w δ a 2)
    (hnb : absDef w a < IsCoreArithmeticEqPred w a ^ 8) :
    (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2 ≤ w (coreArithmeticDef_576 D δ a) := by
  have hn : norm_le_lem w a ≠ 0 := artin_galois_ne_zero_lem_90 w a hs.ne
  obtain ⟨-, h1l, hN2, prop_fld_854⟩ := artin_galois_lt_lem_184 w a hs.eq hn hem
  have matrix_linear_le_lem_662 := artin_galois_eq_lem_7428 w a hnb
  have coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 1))
  have h_le_hyp_11598 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (artin_galois_ne_zero_lem_24 (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr h_le_hyp_11598
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, h_tot_deg_le_hyp_6⟩ : ∃ N, N = norm_le_lem w a := ⟨_, rfl⟩
  obtain ⟨m, h_finrank_le_hyp_74⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← h_tot_deg_le_hyp_6] at hn hN2 prop_fld_854 h1l
  rw [← h_finrank_le_hyp_74] at matrix_linear_le_lem_662 hm0 h1l
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr hn
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w a = m / N := by unfold IsCoreArithmeticEqPred; rw [matrix_linear_le_lem_662, ← h_finrank_le_hyp_74, max_self, h_tot_deg_le_hyp_6]
  have matrix_linear_eq_lem_9940 : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * N < m * (tensor_liouville_eq_lem D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos h_lt_hyp_628 3)
    unfold suppCoeffSumDef_2 at this
    rw [h_step_hyp_8160, ← h_tot_deg_le_hyp_6] at this
    calc w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * N = w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [matrix_linear_eq_lem_9940, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * tensor_liouville_eq_lem D w a * N ^ 3 := this
      _ = m * (tensor_liouville_eq_lem D w a * N ^ 2) := by
          rw [matrix_linear_eq_lem_9940, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have h_step_hyp_21612 : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) = tensor_liouville_eq_lem D w a * N ^ 2 := by
    subst h_tot_deg_le_hyp_6 h_finrank_le_hyp_74; exact artin_galois_eq_lem_486 D w a hs.eq hn matrix_linear_le_lem_662 h1l hm0 hN2 prop_fld_854 hp
  obtain ⟨P, h_eq_hyp_4996⟩ : ∃ P, P = tensor_liouville_eq_lem D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← h_eq_hyp_4996] at hp h_step_hyp_21612
  have h_lt_hyp_838 : tensor_liouville_eq_lem D w a ≠ 0 := artin_galois_ne_zero_lem_492 w a hs
  have hPp : 0 < P := by
    rw [h_eq_hyp_4996]; exact zero_lt_iff.mpr (mul_ne_zero h_lt_hyp_838 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold mvpolyPolySumDef_62 polynomial_rings_eq_lem at this
    rw [h_step_hyp_8160, ← h_tot_deg_le_hyp_6, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * tensor_liouville_eq_lem D w a * N ^ 3 := by
          rw [h_eq_hyp_4996, matrix_linear_eq_lem_9940, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have h_eq_hyp_822 : w A = 1 := by rw [hA, Valuation.map_div, matrix_linear_le_lem_662, ← h_finrank_le_hyp_74, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← h_finrank_le_hyp_74, prop_fld_854]
  have h_eq_hyp_2418 : IsCoreArithmeticEqPred w a = w b := by rw [h_step_hyp_8160, hbw]
  have h_le_hyp_5800 : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have polynomial_rings_eq_lem_496 : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_le_hyp_5800; exact hm0.ne' h_le_hyp_5800.symm
  have hbe : artinGaloisDef_44 a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold artinGaloisDef_44; have := coeff_ne_zero_of_val_lem 1; field_simp
  have h_ne_zero_hyp_1506 : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold artinGaloisDef_44 at this; exact sub_eq_zero.mp this
  have h_step_hyp_45546 : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos h_lt_hyp_628 8)
    unfold absDef at this
    rw [h_step_hyp_8160, ← h_tot_deg_le_hyp_6, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← h_finrank_le_hyp_74] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have val_fld_5760 : w (A ^ 4 - 1) < 1 := artin_galois_lt_lem_934 w h2 (A ^ 4) (by rw [← pow_mul]; exact h_step_hyp_45546)
  have hA2 : w (A ^ 2 - 1) < 1 := artin_galois_lt_lem_934 w h2 (A ^ 2) (by rw [← pow_mul]; exact val_fld_5760)
  have hA1 : w (A - 1) < 1 := artin_galois_lt_lem_934 w h2 A hA2
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 A hA1
  have h_step_hyp_48664 : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ h_step_hyp_45546))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have h_step_hyp_52604 : D b = mvpoly_poly_coeff_ne_zero_lem D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [smul_eq_mul]
    have := coeff_ne_zero_of_val_lem 3; field_simp
  have hDA : D A = mvpoly_poly_coeff_ne_zero_lem D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [smul_eq_mul]
    have := coeff_ne_zero_of_val_lem 1; field_simp
  have h_step_hyp_22120 : w (D b) = tensor_liouville_eq_lem D w a := by
    rw [h_step_hyp_52604, Valuation.map_div, map_pow, prop_fld_854, h_step_hyp_21612, h_eq_hyp_4996,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have h_step_hyp_27208 : D b ≠ 0 := fun h => h_lt_hyp_838 (by rw [← h_step_hyp_22120, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := coeff_ne_zero_of_val_lem 1; field_simp
    rwa [e, h_eq_hyp_822, one_mul, ← h_finrank_le_hyp_74] at this
  have matrix_linear_eq_zero_lem_1192 : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := coeff_ne_zero_of_val_lem 3; field_simp
    rwa [e, prop_fld_854, h_le_hyp_5800] at this
  have IsCoreArithmeticLePred400 : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * mvpolyPolyMvpolyDef D a (δ ∘ a) 2) +
      (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [artin_galois_eq_lem_1460, h_step_hyp_52604, hDA]
    simp only [Function.comp_apply]
    have h1 := coeff_ne_zero_of_val_lem 1; have h3 := coeff_ne_zero_of_val_lem 3
    subst hA hb; unfold mvpoly_poly_coeff_ne_zero_lem; field_simp; ring
  have h_le_hyp_14206 : w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have IsConvexMeasureExistsPred82 : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2) := by
    have h := congrArg w IsCoreArithmeticLePred400
    rw [map_mul, map_mul, map_pow, map_pow, prop_fld_854, ← h_finrank_le_hyp_74] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← h_finrank_le_hyp_74]
    rw [Valuation.map_neg, map_mul, ← h_finrank_le_hyp_74]
    have hE : m * P * (w 2 * m) < m * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2)) := by rw [artin_galois_ne_zero_lem_80]; ac_rfl
        _ < m * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr h_le_hyp_14206)) (artin_galois_lt_lem_110 w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, prop_fld_854, artin_galois_eq_lem_6686 D w a 0 1]
      calc N * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * (w 2 * m) := mul_le_mul_right matrix_linear_eq_zero_lem_1192 _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← h_finrank_le_hyp_74, h_step_hyp_21612]
      exact mul_le_mul_right he _

  have h_le_hyp_8456 : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_step_hyp_39590 : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := artin_galois_ne_zero_lem_24 (K := K)
    rw [h_le_hyp_8456]; field_simp; ring
  have hk : w 2 * tensor_liouville_eq_lem D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine artin_galois_le_lem_1296 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * tensor_liouville_eq_lem D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [h_eq_hyp_4996, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (mvpolyPolyMvpolyDef D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [IsConvexMeasureExistsPred82, artin_galois_ne_zero_lem_80]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have h_le_hyp_13784 : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, h_eq_hyp_822, one_pow, mul_one, h_step_hyp_22120,
      le_div_iff₀ (zero_lt_iff.mpr h_lt_hyp_838)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [h_step_hyp_39590, Valuation.map_add_eq_of_lt_left]
    · exact h_le_hyp_13784
    · refine lt_of_lt_of_le ?_ h_le_hyp_13784
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt val_fld_5760 h_step_hyp_48664))
  have h_eq_hyp_6708 := artin_galois_le_lem_3470 w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have h_eq_hyp_986 : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_step_hyp_18388 : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [h_eq_hyp_986]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [h_step_hyp_18388, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr polynomial_rings_eq_lem_496) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx h_step_hyp_45546 :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right h_eq_hyp_6708 _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : artinGaloisDef_44 a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := coeff_ne_zero_of_val_lem 3; field_simp
  have h_eq_hyp_4544 := artin_galois_eq_lem_4140 D δ a b (A ^ 8 - 1) hb (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) hg h_ne_zero_hyp_1506 h_step_hyp_27208
    (by rw [h_step_hyp_52604]; have := coeff_ne_zero_of_val_lem 3; field_simp) (artin_galois_ne_zero_lem_24 (K := K))
  have hw := congrArg w h_eq_hyp_4544
  simp only [map_mul, map_pow] at hw
  rw [prop_fld_854, h_step_hyp_22120, ← h_finrank_le_hyp_74] at hw
  rw [h_eq_hyp_2418]
  refine artin_galois_le_lem_1296 (mul_ne_zero h_le_hyp_11598 (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * tensor_liouville_eq_lem D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * tensor_liouville_eq_lem D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← h_le_hyp_5800, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma artin_galois_le_lem_800 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a)
    (hem : IsCoreArithmeticEqPred w a < 1) : polynomial_rings_eq_lem_2 D w a ≤ max (suppCoeffSumDef_2 D w a) (IsCoreArithmeticEqPred w a ^ 7 * tensor_liouville_eq_lem D w a) := by
  have hn := artin_galois_ne_zero_lem_90 w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := artin_galois_lt_lem_184 w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ IsCoreArithmeticEqPred w a * norm_le_lem w a := by
    intro i hi; unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) ≤ IsCoreArithmeticEqPred w a ^ 7 * tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
    have e := artin_galois_eq_lem_5764 D a hs.eq
    have hb : w (a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) ≤ (IsCoreArithmeticEqPred w a * norm_le_lem w a) ^ 7 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (artin_galois_le_lem_3524 w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply artin_galois_le_lem_1296 (pow_ne_zero 7 hn)
    calc w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) * norm_le_lem w a ^ 7 = norm_le_lem w a ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold polynomial_rings_eq_lem_2 suppCoeffSumDef_2
  exact abs_le_lem_518 (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma artin_galois_le_lem_52 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    absDef w a ≤ IsCoreArithmeticEqPred w a ^ 8 := by
  unfold absDef IsCoreArithmeticEqPred; rw [div_pow]
  apply artin_galois_le_lem_2824
  unfold artinGaloisDef_44
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma artin_galois_le_lem_1246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : coreArithmeticDef D w a ≤ (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 4 := by
  have hnb := artin_galois_le_lem_52 w a
  unfold coreArithmeticDef
  by_cases hY : IsCoreArithmeticEqPred w a ^ 4 * max (absDef w a) (w 4 * IsCoreArithmeticEqPred w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc tensor_liouville_eq_lem D w a ^ 4 * absDef w a ^ 2
      ≤ tensor_liouville_eq_lem D w a ^ 4 * (IsCoreArithmeticEqPred w a ^ 8 * max (absDef w a) (w 4 * IsCoreArithmeticEqPred w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 4 * (IsCoreArithmeticEqPred w a ^ 4 * max (absDef w a) (w 4 * IsCoreArithmeticEqPred w a ^ 8)) := by
        rw [mul_pow, show IsCoreArithmeticEqPred w a ^ 8 = IsCoreArithmeticEqPred w a ^ 4 * IsCoreArithmeticEqPred w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma artin_galois_eq_lem_6142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : IsCoreArithmeticEqPred w a ≠ 0)
    (ht : absDef w a = IsCoreArithmeticEqPred w a ^ 8) : coreArithmeticDef D w a = (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 4 := by
  unfold coreArithmeticDef
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (IsCoreArithmeticEqPred w a ^ 4), mul_assoc, ← pow_add]

lemma artin_galois_eq_of_surj_lem_16 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, complex_analytic_eq_lem_4 a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

lemma artin_galois_eq_lem_3306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := artin_galois_eq_of_surj_lem_16 a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact artin_galois_eq_lem_706 w ζ hζ
  have h_step_hyp_36800 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
      unfold mvpoly_poly_coeff_ne_zero_lem; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, h_step_hyp_36800 i, h_step_hyp_36800 j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold tensor_liouville_eq_lem; rw [artin_galois_eq_lem_6098 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [matrix_linear_eq_lem_8968]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (mvpoly_poly_coeff_ne_zero_lem D a r.1 r.2) = w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j) := by rw [matrix_linear_eq_lem_8968, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma artin_galois_le_lem_1130 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (abs_lt_lem_28 hy hx (not_le.mp h')))

lemma artin_galois_prop_lem_2492 {F : Type} [Field F] (polynomial_rings_lt_lem_158 w' : Valuation F Γ) (IsConvexMeasureExistsPred82 : ∀ g, Z (polynomial_rings_lt_lem_158 g))
    (H : ∀ g, L (w' g) = L (polynomial_rings_lt_lem_158 g)) (δ : F → F) (hap : ConvexMeasureNs14 2 w' δ) : ConvexMeasureNs14 2 polynomial_rings_lt_lem_158 δ where
  add g h := artin_galois_le_lem_1130 (IsConvexMeasureExistsPred82 _) (abs_lt_lem_516 (IsConvexMeasureExistsPred82 _) (abs_eq_lem_1022 (IsConvexMeasureExistsPred82 _) (IsConvexMeasureExistsPred82 _))) (by
    have := tensor_liouville_le_lem_58 (hap.add g h); simp only [map_mul, artin_galois_eq_lem_2538, H] at this
    simpa only [map_mul, artin_galois_eq_lem_2538] using this)
  mul g h := artin_galois_le_lem_1130 (IsConvexMeasureExistsPred82 _) (abs_lt_lem_516 (IsConvexMeasureExistsPred82 _) (abs_lt_lem_516 (IsConvexMeasureExistsPred82 _) (IsConvexMeasureExistsPred82 _))) (by
    have := tensor_liouville_le_lem_58 (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := artin_galois_le_lem_1130 (IsConvexMeasureExistsPred82 _) (abs_lt_lem_516 (IsConvexMeasureExistsPred82 _) (IsConvexMeasureExistsPred82 _)) (by
    have := tensor_liouville_le_lem_58 hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem artin_galois_prop_lem_3096 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → ConvexMeasureNs14 2 w δ → CoreArithmeticOneNs D c →
      CombinatoricsGraphNs72 D w δ c → IsCoreArithmeticEqPred w c < 1 → absDef w c < IsCoreArithmeticEqPred w c ^ 8 →
      w (coreArithmeticDef_576 D δ c) ^ 2 ≤ max (max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c)) ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4))
    (h_step_hyp_4904 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hp : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, h_diff_hyp_8⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← h_diff_hyp_8] at h_step_hyp_14068 h_step_hyp_33862 h_step_hyp_4904 hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [h_diff_hyp_8, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [h_diff_hyp_8]; exact D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q) := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q) :=
    ((h_card_hyp_78 K F D (S.w d) (S.δ d) a ζ h_step_hyp_43548 (S.ap d) hζ ha q).2 h_step_hyp_33862).1
  have h_ne_zero_hyp_1642 : ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q') < 1 := ⟨q, h_step_hyp_4904⟩
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ =
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ q) 2 ^ 2) ^ 2 := by
    unfold IsCoreArithmeticExistsPred278
    rw [dif_neg h_step_hyp_14068, dif_pos h_ne_zero_hyp_1642,
      artin_galois_eq_lem_8750 S.polynomial_rings_lt_lem_158 a ζ hζ ha.eq (artin_galois_ne_zero_lem_90 _ a ha.ne) _ _ h_ne_zero_hyp_1642.choose_spec h_step_hyp_4904]
  have h_not_hyp_172 : ¬ CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ q) := fun h => h_step_hyp_14068 ⟨q, h⟩
  rw [hxd, hx0, ← artin_galois_eq_lem_3306 D S.polynomial_rings_lt_lem_158 a ζ hζ hD q]
  generalize complex_analytic_eq_lem_4 a ζ q = c at mvpoly_poly_supp_mem_lem_114 h_step_hyp_33862 h_step_hyp_4904 hp h_not_hyp_172 ⊢
  have core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := artin_galois_ne_zero_lem_90 _ c mvpoly_poly_supp_mem_lem_114.ne
  have h_step_hyp_8340 : IsCoreArithmeticEqPred (S.w d) c < 1 := artin_galois_iff_lem_212 (by
    rw [artin_galois_eq_lem_4772 _ _ H, map_one]; simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 h_step_hyp_4904)
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    unfold IsCoreArithmeticEqPred
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) core_arithmetic_le_lem_1142
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 0))
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≠ 0 := artin_galois_ne_zero_lem_492 _ c mvpoly_poly_supp_mem_lem_114
  have hee : 0 < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_598 h_lt_hyp_838)
  have h_dvd_hyp_98 := artin_galois_lt_lem_110 S.polynomial_rings_lt_lem_158 h2
  have hmn0 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 := by
    have := h_not_hyp_172; unfold CombinatoricsGraphNs72 at this; rw [if_pos h_step_hyp_4904, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := artin_galois_le_lem_272 S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ hc c core_arithmetic_le_lem_1142
  have e2 := artin_galois_le_lem_272 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' c core_arithmetic_le_lem_1142
  rw [max_eq_left hp.le] at e1 e2
  have h_step_hyp_48358 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    have hr := h_step_hyp_33862; unfold CombinatoricsGraphNs72 at hr; rw [if_pos h_step_hyp_8340] at hr
    apply artin_galois_le_lem_1130 (artin_galois_eq_lem_8268 _ IsConvexMeasureExistsPred82 _ _ _) (abs_lt_lem_516 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _))
    have := tensor_liouville_le_lem_58 hr.2.le
    rwa [artin_galois_eq_lem_9164 _ _ H, map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H, ← map_mul] at this
  have h_step_hyp_34396 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c :=
    le_antisymm (le_trans e2 (max_le h_step_hyp_48358 (mul_le_of_le_one_left zero_le h_dvd_hyp_98.le))) hmn0
  have hmn' : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee h_dvd_hyp_98)) (lt_irrefl _)
  rw [h_step_hyp_34396]
  apply abs_eq_lem_858
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := artin_galois_le_lem_800 D S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114 h_step_hyp_4904
  have hpos := artin_galois_le_lem_1246 D S.polynomial_rings_lt_lem_158 c
  have h_lt_hyp_530 : Z (coreArithmeticDef D S.polynomial_rings_lt_lem_158 c) :=
    artin_galois_eq_lem_10416 (abs_lt_lem_516 (abs_eq_lem_742 (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _) 4) (abs_eq_lem_742 (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 _) 2))
      (abs_lt_lem_516 (abs_eq_lem_742 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) 4) (abs_eq_lem_1022 (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 _) (abs_lt_lem_516 (IsConvexMeasureExistsPred82 4) (abs_eq_lem_742 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ((IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have h_le_hyp_4400 : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c
          = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 5 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 := by
            rw [mul_pow, show IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 7 = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 5 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 2 by rw [← pow_add],
              sq (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)]
            simp only [mul_assoc]
        _ ≤ 1 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (artin_galois_eq_zero_lem_940 _ _)) _
        _ = _ := one_mul _
  have h_le_hyp_1926 : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have h_lt_hyp_1440 : (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤ (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (artin_galois_le_lem_1324 _ _) _) 2
  have hX2 : X ^ 2 = max ((suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) ((IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have h_lt_hyp_1912 : absDef S.polynomial_rings_lt_lem_158 c < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8 → absDef (S.w d) c < IsCoreArithmeticEqPred (S.w d) c ^ 8 := fun h =>
    artin_galois_iff_lem_212 (by
      rw [artin_galois_eq_lem_10518 _ _ H, map_pow, artin_galois_eq_lem_4772 _ _ H, ← map_pow]
      exact abs_lt_lem_28 (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 _) (abs_eq_lem_742 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) 8) h)
  have h_lt_hyp_1544 : ¬ absDef S.polynomial_rings_lt_lem_158 c < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8 → coreArithmeticDef D S.polynomial_rings_lt_lem_158 c = (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4 :=
    fun h => artin_galois_eq_lem_6142 D S.polynomial_rings_lt_lem_158 c h4 h_ne_zero_hyp_598
      (le_antisymm (artin_galois_le_lem_52 _ _) (not_lt.mp h))
  unfold IsCoreArithmeticLtPred20
  by_cases h_step_hyp_10670 : absDef (S.w d) c < IsCoreArithmeticEqPred (S.w d) c ^ 8
  · rw [if_pos h_step_hyp_10670]
    have hL : L (max (max ((polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) (coreArithmeticDef D (S.w d) c))
        (S.w d (coreArithmeticDef_576 D (S.δ d) c) ^ 2)) = L (max (max ((polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2)
          (coreArithmeticDef D S.polynomial_rings_lt_lem_158 c)) (S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) c) ^ 2)) := by
      simp only [artin_galois_eq_lem_2538, map_pow, map_mul, artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_988 _ _ H, H]
    rw [hL]
    congr 1
    have mvpoly_poly_ideal_exists_lem_42 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) c) ^ 2 ≤
        max (max ((polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) (coreArithmeticDef D S.polynomial_rings_lt_lem_158 c))
          ((IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c h_step_hyp_43548 (S.ap d) mvpoly_poly_supp_mem_lem_114 h_step_hyp_33862 h_step_hyp_8340 h_step_hyp_10670
      apply artin_galois_le_lem_1130 (abs_eq_lem_742 (IsConvexMeasureExistsPred82 _) 2) (abs_eq_lem_1022 (abs_eq_lem_1022 (abs_eq_lem_742 (abs_lt_lem_516 (artin_galois_eq_lem_8774 _ IsConvexMeasureExistsPred82 _)
        (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _)) 2) h_lt_hyp_530) (abs_eq_lem_742 (abs_lt_lem_516 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _)) 4))
      have := tensor_liouville_le_lem_58 hb
      simp only [artin_galois_eq_lem_2538, map_pow, map_mul, artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_988 _ _ H, artin_galois_eq_lem_4772 _ _ H,
        H] at this
      simpa only [artin_galois_eq_lem_2538, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le h_le_hyp_4400 (hpos.trans h_le_hyp_1926))
        (mvpoly_poly_ideal_exists_lem_42.trans (max_le (max_le h_le_hyp_4400 (hpos.trans h_le_hyp_1926)) h_le_hyp_1926))
    · rw [hX2]
      refine max_le (h_lt_hyp_1440.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8
      · have polynomial_rings_le_of_mvpoly_poly_lem_152 := artin_galois_le_lem_768 D S.polynomial_rings_lt_lem_158 (S.δ d) c core_arithmetic_eq_lem_21646 h2
          (artin_galois_prop_lem_2492 S.polynomial_rings_lt_lem_158 (S.w d) IsConvexMeasureExistsPred82 H (S.δ d) (S.ap d)) mvpoly_poly_supp_mem_lem_114 h_step_hyp_4904 hp hmn' h_ne_zero_hyp_1982
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le polynomial_rings_le_of_mvpoly_poly_lem_152 2
      · rw [← h_lt_hyp_1544 h_ne_zero_hyp_1982]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg h_step_hyp_10670]
    have h_ne_zero_hyp_1982 : ¬ absDef S.polynomial_rings_lt_lem_158 c < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8 := fun h => h_step_hyp_10670 (h_lt_hyp_1912 h)
    have hL : L (max (max ((polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) (coreArithmeticDef D (S.w d) c)) 0) =
        L (max (max ((polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) (coreArithmeticDef D S.polynomial_rings_lt_lem_158 c)) 0) := by
      simp only [artin_galois_eq_lem_2538, map_pow, map_mul, artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_988 _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, h_lt_hyp_1544 h_ne_zero_hyp_1982]
    refine le_antisymm (max_le h_le_hyp_4400 h_le_hyp_1926) ?_
    rw [hX2]
    exact max_le (h_lt_hyp_1440.trans (le_max_left _ _)) (le_max_right _ _)


lemma artin_galois_eq_of_surj_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    tensor_liouville_eq_lem D w (fun i => s i * a (π i)) = tensor_liouville_eq_lem D w a := by
  have hnA : norm_le_lem w (fun i => s i * a (π i)) = norm_le_lem w a := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (fun i => s i * a (π i)) i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D (fun i => s i * a (π i)) i j = s i * s j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold tensor_liouville_eq_lem
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [matrix_linear_eq_lem_8968]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) = w (mvpoly_poly_coeff_ne_zero_lem D (fun i => s i * a (π i)) i j) := by rw [matrix_linear_eq_lem_8968, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma surj_exists_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ complex_analytic_eq_lem_4 a ζ q = fun i => s i * a (π i) := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have core_arithmetic_eq_lem_3242 : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, core_arithmetic_eq_lem_3242, by
      funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, core_arithmetic_eq_lem_3242, by
      funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, core_arithmetic_eq_lem_3242, by
      funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, core_arithmetic_eq_lem_3242, by
      funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

lemma artin_galois_eq_lem_4678 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := surj_exists_lem_22 (D := D) w a ζ hζ hD q
  rw [e]; exact artin_galois_eq_of_surj_lem_12 w a s π hπ hs hDs

lemma artin_galois_le_lem_2924 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have matrix_linear_le_lem_250 := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250 hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have matrix_eq_lem_2814 : w (δ (-1)) ≤ w 2 := by
    have := matrix_linear_le_lem_250 1 (-1)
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
  have h_dvd_hyp_98 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le matrix_eq_lem_2814 (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, artin_galois_ne_zero_lem_80] at h_dvd_hyp_98
  by_cases h_le_hyp_11598 : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h_le_hyp_11598, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self h_le_hyp_11598, le_div_iff₀ (zero_lt_iff.mpr h_le_hyp_11598)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := h_dvd_hyp_98

lemma artin_galois_le_lem_2162 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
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
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (artin_galois_le_lem_2924 w δ hap ζ hζ)

lemma artin_galois_eq_lem_4468 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) k = polynomial_rings_eq_lem D δ a (![0, 2, 1, 3] k) ∨
      polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) k = -polynomial_rings_eq_lem D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]; ring
  · left; simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]
  · left; simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]
  · right; simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]; ring

lemma artin_galois_eq_lem_8780 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * polynomial_rings_eq_lem D δ a (![0, 3, 2, 1] k) +
      4 * mvpolyPolyMvpolyDef D (lin_indep_exists_lem ζ 2 a) (fun j => δ (lin_indep_exists_lem ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma artin_galois_le_lem_2420 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_le_lem w a ≠ 0) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 2 a)) (tensor_liouville_eq_lem D w a) := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hch : lin_indep_exists_lem ζ 2 a = complex_analytic_eq_lem_4 a ζ (2, false) := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
  have hnc : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = norm_le_lem w a := by rw [hch]; exact artin_galois_eq_lem_6098 w a ζ hζ _
  have hep : tensor_liouville_eq_lem D w (lin_indep_exists_lem ζ 2 a) = tensor_liouville_eq_lem D w a := by rw [hch]; exact artin_galois_eq_lem_4678 w a ζ hζ hD _
  have h_step_hyp_60284 : norm_le_lem w (lin_indep_exists_lem ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (lin_indep_exists_lem ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ norm_le_lem w a := by
    intro j
    fin_cases j
    · simp [lin_indep_exists_lem]
    · simp only [lin_indep_exists_lem]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (artin_galois_le_lem_2162 w δ h2 hap ζ hζ _) (artin_galois_le_lem_954 w a 3)
    · simp [lin_indep_exists_lem]
    · simp only [lin_indep_exists_lem]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (artin_galois_le_lem_2162 w δ h2 hap ζ hζ _) (artin_galois_le_lem_954 w a 1)
  have hM : ∀ k, w (4 * mvpolyPolyMvpolyDef D (lin_indep_exists_lem ζ 2 a) (fun j => δ (lin_indep_exists_lem ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
    intro k
    set E := fun j => δ (lin_indep_exists_lem ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) i l) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ norm_le_lem w a * (tensor_liouville_eq_lem D w (lin_indep_exists_lem ζ 2 a) * norm_le_lem w (lin_indep_exists_lem ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (artin_galois_le_lem_3524 w _ h_step_hyp_60284 i l)
        _ = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [artin_galois_eq_lem_662]
    have e : 4 * (E (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, mvpolyPolySumDef_62 D w δ a (![0, 3, 2, 1] k) ≤ max (mvpolyPolySumDef_62 D w δ (lin_indep_exists_lem ζ 2 a) k) (tensor_liouville_eq_lem D w a) := by
    intro k
    unfold mvpolyPolySumDef_62
    rw [hnc]
    apply abs_le_lem_518 (pow_ne_zero 3 hn)
    have e := artin_galois_eq_lem_8780 (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * polynomial_rings_eq_lem D δ a (![0, 3, 2, 1] k) =
        polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) k - 4 * mvpolyPolyMvpolyDef D (lin_indep_exists_lem ζ 2 a) (fun j => δ (lin_indep_exists_lem ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (polynomial_rings_eq_lem D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * polynomial_rings_eq_lem D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (artin_galois_le_lem_518 w δ _ _) le_rfl)

lemma artin_galois_le_lem_3224 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_le_lem w a ≠ 0) (q : Fin 3 × Bool) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (complex_analytic_eq_lem_4 a ζ q)) (tensor_liouville_eq_lem D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : matrix_linear_ne_zero_lem_760 D w δ (complex_analytic_eq_lem_4 a ζ (i, s)) = matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ i a) := by
    cases s
    · simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, if_true]; exact artin_galois_eq_lem_10096 w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [lin_indep_exists_lem]))
  · change matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 1 a)) (tensor_liouville_eq_lem D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : norm_le_lem w (lin_indep_exists_lem ζ 1 a) = norm_le_lem w a := by
      have : lin_indep_exists_lem ζ 1 a = complex_analytic_eq_lem_4 a ζ (1, false) := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
      rw [this]; exact artin_galois_eq_lem_6098 w a ζ hζ _
    have hk : ∀ k, mvpolyPolySumDef_62 D w δ (lin_indep_exists_lem ζ 1 a) k = mvpolyPolySumDef_62 D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold mvpolyPolySumDef_62
      rw [hnc]
      rcases artin_galois_eq_lem_4468 (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold matrix_linear_ne_zero_lem_760
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact artin_galois_le_lem_518 w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact artin_galois_le_lem_518 w δ _ _
  · exact artin_galois_le_lem_2420 w δ h2 hap a ζ hζ hD hn

lemma artin_galois_eq_lem_1740 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * mvpolyPolyMvpolyDef D c e 2 + c 2 ^ 7 * mvpolyPolyMvpolyDef D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ∧
      c 1 ^ 7 * mvpolyPolyMvpolyDef D c e 2 + c 2 ^ 7 * mvpolyPolyMvpolyDef D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 ∧
      c 3 ^ 7 * mvpolyPolyMvpolyDef D c e 2 - c 2 ^ 7 * mvpolyPolyMvpolyDef D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by
  simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma artin_galois_le_lem_3064 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ norm_le_lem w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (artin_galois_le_lem_954 w c i) n

lemma artin_galois_lt_lem_332 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : norm_le_lem w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < norm_le_lem w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < norm_le_lem w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ norm_le_lem w c ^ 4 :=
    Valuation.map_sub_le _ (artin_galois_le_lem_3064 w c i 4) (artin_galois_le_lem_3064 w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < norm_le_lem w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * norm_le_lem w c ^ 4 := mul_le_mul_right (artin_galois_le_lem_3064 w c j 4) _
      _ < 1 * norm_le_lem w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = norm_le_lem w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma artin_galois_le_lem_1882 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : norm_le_lem w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ norm_le_lem w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < norm_le_lem w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set PolynomialRingsNs136 := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : PolynomialRingsNs136 ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + PolynomialRingsNs136 * c 3 ^ 4 := by
    simp only [PolynomialRingsNs136]; linear_combination (-1 / 2 : F) * hc
  have hS : PolynomialRingsNs136 = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [PolynomialRingsNs136]; ring
  have h_dvd_hyp_98 : 0 < norm_le_lem w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + PolynomialRingsNs136 ^ 2 / 2) < norm_le_lem w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 h_dvd_hyp_98) (one_mul _))
  have hT : w T ≤ max (w (T + PolynomialRingsNs136 ^ 2 / 2)) (w (PolynomialRingsNs136 ^ 2 / 2)) := by
    calc w T = w ((T + PolynomialRingsNs136 ^ 2 / 2) - PolynomialRingsNs136 ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have matrix_linear_le_lem_512 : ∀ i, w (c i ^ 4) ≤ norm_le_lem w c ^ 4 := fun i => artin_galois_le_lem_3064 w c i 4
  have h_step_hyp_31750 : norm_le_lem w c ^ 8 = norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ norm_le_lem w c ^ 4 → w y ≤ norm_le_lem w c ^ 4 →
      w (x * y + PolynomialRingsNs136 * c 3 ^ 4) ≤ max (w x) (w PolynomialRingsNs136) * norm_le_lem w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (matrix_linear_le_lem_512 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ norm_le_lem w c ^ 4 := Valuation.map_sub_le _ (matrix_linear_le_lem_512 0) (matrix_linear_le_lem_512 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ norm_le_lem w c ^ 4 := Valuation.map_sub_le _ (matrix_linear_le_lem_512 0) (matrix_linear_le_lem_512 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ norm_le_lem w c ^ 4 := Valuation.map_sub_le _ (matrix_linear_le_lem_512 2) (matrix_linear_le_lem_512 3)
  have val_fld_1558 : w PolynomialRingsNs136 ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, h_step_hyp_31750]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans val_fld_1558 (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := artin_galois_lt_lem_332 w h2 c hn 0 1 hb
    have sqrtNormIntegralDef := artin_galois_lt_lem_332 w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, h_step_hyp_31750]
    have h4 : 0 < norm_le_lem w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt val_fld_1558 (max_lt l1 sqrtNormIntegralDef))) h4)

lemma artin_galois_le_lem_2906 {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma artin_galois_le_lem_966 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (norm_le_lem_26 : w (c 2) = norm_le_lem w c)
    (hlt : tensor_liouville_eq_lem D w c < matrix_linear_ne_zero_lem_760 D w δ c ∨ (absDef w c < 1 ∧ tensor_liouville_eq_lem D w c ≤ matrix_linear_ne_zero_lem_760 D w δ c)) :
    matrix_linear_ne_zero_lem_760 D w δ c ≤ mvpolyPolySumDef_62 D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have val_fld_4958 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have polynomial_rings_le_lem_644 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination e
  have hI := artin_galois_eq_lem_1740 (D := D) c (δ ∘ c) val_fld_4958 polynomial_rings_le_lem_644
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with h_step_hyp_60652
  have hF := artin_galois_le_lem_1882 (K := K) core_arithmetic_eq_lem_21646 w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 + c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 = T * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
    simp only [polynomial_rings_eq_lem, h_step_hyp_60652]; linear_combination 4 * hI.1
  have core_arithmetic_le_lem_4728 : c 1 ^ 7 * polynomial_rings_eq_lem D δ c 2 + c 2 ^ 7 * polynomial_rings_eq_lem D δ c 1 = T * mvpoly_poly_coeff_ne_zero_lem D c 0 3 := by
    simp only [polynomial_rings_eq_lem, h_step_hyp_60652]; linear_combination 4 * hI.2.1
  have core_arithmetic_le_lem_3670 : c 3 ^ 7 * polynomial_rings_eq_lem D δ c 2 - c 2 ^ 7 * polynomial_rings_eq_lem D δ c 3 = T * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by
    simp only [polynomial_rings_eq_lem, h_step_hyp_60652]; linear_combination 4 * hI.2.2
  obtain ⟨linear_recurrence_eq_lem_476, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (mvpolyPolySumDef_62 D w δ c)
  have hjm : matrix_linear_ne_zero_lem_760 D w δ c = mvpolyPolySumDef_62 D w δ c linear_recurrence_eq_lem_476 := hk
  by_contra h_eq_hyp_4868
  rw [not_le] at h_eq_hyp_4868
  have h3 : 0 < norm_le_lem w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < norm_le_lem w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h_step_hyp_48100 : 0 < norm_le_lem w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ c k) = mvpolyPolySumDef_62 D w δ c k * norm_le_lem w c ^ 3 := fun k => by
    unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_step_hyp_32440 : ∀ x : Γ, norm_le_lem w c ^ 7 * (x * norm_le_lem w c ^ 3) = x * norm_le_lem w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have h_step_hyp_45062 : ∀ x : Γ, norm_le_lem w c ^ 8 * (x * norm_le_lem w c ^ 2) = x * norm_le_lem w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * mvpoly_poly_coeff_ne_zero_lem D c i j) < matrix_linear_ne_zero_lem_760 D w δ c * norm_le_lem w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := artin_galois_le_lem_3524 (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ norm_le_lem w c ^ 8 * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := mul_le_mul' hF.1 hp
        _ = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 10 := h_step_hyp_45062 _
        _ < matrix_linear_ne_zero_lem_760 D w δ c * norm_le_lem w c ^ 10 := mul_lt_mul_of_pos_right hA h_step_hyp_48100
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem w c ^ 8 := by
        unfold absDef artinGaloisDef_44 at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (artin_galois_ne_zero_lem_492 w c hs) (pow_ne_zero _ hn))
      calc w T * w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ w T * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := mul_le_mul_right hp _
        _ < norm_le_lem w c ^ 8 * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 10 := h_step_hyp_45062 _
        _ ≤ matrix_linear_ne_zero_lem_760 D w δ c * norm_le_lem w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * polynomial_rings_eq_lem D δ c 2) < matrix_linear_ne_zero_lem_760 D w δ c * norm_le_lem w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (mvpolyPolySumDef_62 D w δ c 2 * norm_le_lem w c ^ 3)
        ≤ norm_le_lem w c ^ 7 * (mvpolyPolySumDef_62 D w δ c 2 * norm_le_lem w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (artin_galois_le_lem_954 w c k) 7) _
      _ = mvpolyPolySumDef_62 D w δ c 2 * norm_le_lem w c ^ 10 := h_step_hyp_32440 _
      _ < matrix_linear_ne_zero_lem_760 D w δ c * norm_le_lem w c ^ 10 := mul_lt_mul_of_pos_right h_eq_hyp_4868 h_step_hyp_48100
  have h_step_hyp_60490 : w (c 2 ^ 7 * polynomial_rings_eq_lem D δ c linear_recurrence_eq_lem_476) = matrix_linear_ne_zero_lem_760 D w δ c * norm_le_lem w c ^ 10 := by
    rw [map_mul, map_pow, norm_le_lem_26, hmi, ← hjm, h_step_hyp_32440]
  have fin : ∀ k i j, (c k ^ 7 * polynomial_rings_eq_lem D δ c 2 + c 2 ^ 7 * polynomial_rings_eq_lem D δ c linear_recurrence_eq_lem_476 = T * mvpoly_poly_coeff_ne_zero_lem D c i j ∨
      c k ^ 7 * polynomial_rings_eq_lem D δ c 2 - c 2 ^ 7 * polynomial_rings_eq_lem D δ c linear_recurrence_eq_lem_476 = T * mvpoly_poly_coeff_ne_zero_lem D c i j) → False := by
    intro k i j h
    have := artin_galois_le_lem_2906 w _ _ _ h
    rw [h_step_hyp_60490] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases linear_recurrence_eq_lem_476
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl core_arithmetic_le_lem_4728)
  · exact absurd hjm (ne_of_gt h_eq_hyp_4868)
  · exact fin 3 0 1 (Or.inr core_arithmetic_le_lem_3670)

lemma abs_le_lem_2410 {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (abs_lt_lem_28 hx hy h))
  · exact h

lemma artin_galois_le_lem_3380 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : polynomial_rings_eq_lem_2 D w c ≤ tensor_liouville_eq_lem D w c := by
  unfold polynomial_rings_eq_lem_2 tensor_liouville_eq_lem
  exact artin_galois_le_lem_2824 (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma artin_galois_le_lem_3096 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : norm_le_lem w c ≠ 0) : absDef w c ≤ 1 := by
  unfold absDef artinGaloisDef_44
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ norm_le_lem w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (artin_galois_le_lem_954 w c 0) 8)
        (pow_le_pow_left₀ zero_le (artin_galois_le_lem_954 w c 1) 8)

def ArtinGaloisStruct300 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → CoreArithmeticOneNs D a → MatrixLinearNs100 → Choice →
  (¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) →
  CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
  IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = 1 → IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) = 1 →
  IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 →
  absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 →
  polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
  mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
  matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) →
  artinGaloisDef_142 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 4) ≤
    artinGaloisDef_142 (S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2)

theorem artin_galois_prop_lem_1682 (h_eq_hyp_3882 : ArtinGaloisStruct300) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → ConvexMeasureNs14 2 w δ → CoreArithmeticOneNs D c →
      CombinatoricsGraphNs72 D w δ c → IsCoreArithmeticEqPred w c < 1 → absDef w c < IsCoreArithmeticEqPred w c ^ 8 →
      w (coreArithmeticDef_576 D δ c) ^ 2 ≤
        max (max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c)) ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4))
    (h_step_hyp_4904 : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (h_tot_deg_le_hyp_34 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) =
      matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := fun q =>
    (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hna : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  have matrix_linear_le_lem_2042 : ∀ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 →
      IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 := fun q' h =>
    artin_galois_iff_lem_212 (by rw [artin_galois_eq_lem_4772 _ _ H, map_one]; simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 h)
  have h_ne_zero_hyp_1642 : ¬ ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := artin_galois_eq_lem_8750 (S.w d) a _ hζ ha.eq (artin_galois_ne_zero_lem_90 _ a ha.ne) q' q (matrix_linear_le_lem_2042 q' h') h_tot_deg_le_hyp_34
    subst e; exact h_step_hyp_4904 h'
  have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) =
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) :=
    (((h_card_hyp_78 K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ ha) q).2 h_step_hyp_33862).1
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278; rw [dif_neg h_step_hyp_14068, dif_neg h_ne_zero_hyp_1642]
  have h_step_hyp_61508 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [artin_galois_eq_lem_8330]; exact lt_of_le_of_ne (artin_galois_eq_zero_lem_940 _ _) hx
    have e := artin_galois_eq_lem_8750 (S.w d) a _ hζ ha.eq (artin_galois_ne_zero_lem_90 _ a ha.ne) _ q (matrix_linear_le_lem_2042 _ hx') h_tot_deg_le_hyp_34
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with h_step_hyp_53444
  have h_step_hyp_55314 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = 1 := h_step_hyp_61508
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D c := hs q
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := artin_galois_ne_zero_lem_90 _ c mvpoly_poly_supp_mem_lem_114.ne
  have h_step_hyp_22332 : norm_le_lem (S.w d) c ≠ 0 := artin_galois_ne_zero_lem_90 _ c mvpoly_poly_supp_mem_lem_114.ne
  have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp h_step_hyp_4904)
  have h_mem_hyp_2632 : ¬ (absDef S.polynomial_rings_lt_lem_158 c < 1 ∧ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ∧ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) := by
    rintro ⟨r1, r2, matrix_linear_le_lem_238⟩
    apply h_step_hyp_14068
    refine ⟨q, ?_⟩
    unfold CombinatoricsGraphNs72; rw [if_neg h_step_hyp_4904]; exact ⟨h_step_hyp_55314, r1, r2, matrix_linear_le_lem_238⟩
  have h_step_hyp_53118 : mvpolyPolySumDef_62 D (S.w d) (S.δ d) c 2 < IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c := by
    have := h_step_hyp_33862; unfold CombinatoricsGraphNs72 at this; rw [if_pos h_tot_deg_le_hyp_34] at this; exact this.2
  have norm_le_lem_26 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have hd : S.w d (c 2) = norm_le_lem (S.w d) c := by
      have hlt := h_tot_deg_le_hyp_34
      unfold IsCoreArithmeticEqPred at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr h_step_hyp_22332), max_lt_iff] at hlt
      by_contra coeff_ne_zero_of_val_lem
      exact primeCardDef (S.w d) c mvpoly_poly_supp_mem_lem_114.eq h_step_hyp_22332 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (artin_galois_le_lem_954 _ c 2) coeff_ne_zero_of_val_lem)
    apply abs_le_lem_2410 (IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_1430 _ IsConvexMeasureExistsPred82 c) (artin_galois_le_lem_954 _ c 2)
    rw [← H, hd]; exact artin_galois_eq_lem_10550 _ _ H c
  have h_step_hyp_51800 : ∀ w : Valuation F Γ, tensor_liouville_eq_lem D w c = tensor_liouville_eq_lem D w a := fun w =>
    artin_galois_eq_lem_4678 w a _ hζ hD q
  have h_dvd_hyp_98 := artin_galois_lt_lem_110 S.polynomial_rings_lt_lem_158 h2
  have h_lt_hyp_1142 : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 _ c mvpoly_poly_supp_mem_lem_114)
  have h_step_hyp_47216 : S.polynomial_rings_lt_lem_158 8 * max (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (artin_galois_eq_zero_lem_940 _ _))
      (le_trans (artin_galois_le_lem_1324 _ c) (artin_galois_le_lem_3380 _ c))) _) (mul_lt_of_lt_one_left h_lt_hyp_1142 h_dvd_hyp_98)
  have hmn : ∀ x, x ≤ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 → tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ x → x ≤ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 := by
    intro x hx hex
    have e := artin_galois_le_lem_272 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) h_step_hyp_47216) (lt_irrefl _)
  have h_step_hyp_36358 : L (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) := by
    rw [← artin_galois_eq_lem_9164 S.polynomial_rings_lt_lem_158 (S.w d) H, ← artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H]
    exact tensor_liouville_le_lem_58 (le_trans h_step_hyp_53118.le (mul_le_of_le_one_left zero_le (artin_galois_eq_zero_lem_940 _ _)))
  have h_mem_hyp_1720 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    by_contra hlt
    push_neg at hlt
    have hm := artin_galois_le_lem_966 core_arithmetic_eq_lem_21646 S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 c mvpoly_poly_supp_mem_lem_114 norm_le_lem_26 (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) < L (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2) :=
      abs_lt_lem_28 (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 c) (artin_galois_eq_lem_8268 _ IsConvexMeasureExistsPred82 _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd h_step_hyp_36358 (not_le.mpr h3)
  have h_eq_hyp_1068 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    have := artin_galois_le_lem_3224 S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← h_step_hyp_51800 S.polynomial_rings_lt_lem_158]; exact h_mem_hyp_1720
  have h_le_hyp_10344 : absDef S.polynomial_rings_lt_lem_158 c ≤ 1 := artin_galois_le_lem_3096 _ c hnc
  have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    unfold absDef artinGaloisDef_44
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr mvpoly_poly_supp_mem_lem_114.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    have matrix_linear_eq_lem_662 : (4 : F) = 2 * 2 := by norm_num
    rw [matrix_linear_eq_lem_662, map_mul]; exact mul_le_one' h2.le h2.le
  have h_eq_hyp_6838 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 := by
    unfold coreArithmeticDef
    rw [h_step_hyp_18046, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_hyp_1982) (le_max_left _ _))]
    calc tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 * absDef S.polynomial_rings_lt_lem_158 c ^ 2 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 * absDef S.polynomial_rings_lt_lem_158 c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le h_le_hyp_10344) _
      _ ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 * max (absDef S.polynomial_rings_lt_lem_158 c) (S.polynomial_rings_lt_lem_158 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) = L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4) := by
    rw [hx0, max_eq_left h_eq_hyp_1068, h_step_hyp_51800]
  apply abs_eq_lem_858
  rw [hxd, hT]
  have matrix_linear_eq_lem_13028 : L ((polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ≤ L (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c) :=
    tensor_liouville_le_lem_58 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (coreArithmeticDef D (S.w d) c) ≤ L (IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c) :=
    tensor_liouville_le_lem_58 (le_trans (le_max_right _ _) (le_max_left _ _))
  have val_fld_1586 : L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4) = L (tensor_liouville_eq_lem D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H]
  apply le_antisymm
  · have e1 : L ((polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4) := by
      rw [val_fld_1586]; apply tensor_liouville_le_lem_58
      calc (polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2 ≤ (tensor_liouville_eq_lem D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (artin_galois_le_lem_3380 _ c) _) 2
        _ = tensor_liouville_eq_lem D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (coreArithmeticDef D (S.w d) c) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4) := by
      rw [artin_galois_eq_lem_988 S.polynomial_rings_lt_lem_158 (S.w d) H]; exact tensor_liouville_le_lem_58 h_eq_hyp_6838
    have matrix_linear_eq_lem_9940 : L ((IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 4) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4) := by
      rw [val_fld_1586]; apply tensor_liouville_le_lem_58
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (artin_galois_eq_zero_lem_940 _ _)) 4
    unfold IsCoreArithmeticLtPred20
    rw [artin_galois_eq_lem_2538, artin_galois_eq_lem_2538]
    refine max_le (max_le e1 e2) ?_
    split_ifs with h_step_hyp_10670
    · have hb := hB (S.w d) (S.δ d) c h_step_hyp_43548 (S.ap d) mvpoly_poly_supp_mem_lem_114 h_step_hyp_33862 h_tot_deg_le_hyp_34 h_step_hyp_10670
      refine le_trans (tensor_liouville_le_lem_58 hb) ?_
      rw [artin_galois_eq_lem_2538, artin_galois_eq_lem_2538]; exact max_le (max_le e1 e2) matrix_linear_eq_lem_9940
    · rw [map_zero]; exact zero_le
  · by_cases hnb : absDef S.polynomial_rings_lt_lem_158 c < 1
    · by_cases hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c
      · have hj : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c := by
          by_contra h; exact h_mem_hyp_2632 ⟨hnb, hnn, not_le.mp h⟩
        have h_sum_mem_hyp_144 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := le_antisymm h_mem_hyp_1720 hj
        have hm := artin_galois_le_lem_966 core_arithmetic_eq_lem_21646 S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 c mvpoly_poly_supp_mem_lem_114 norm_le_lem_26 (Or.inr ⟨hnb, hj⟩)
        have h_step_hyp_53228 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c :=
          le_antisymm (le_trans (artin_galois_le_lem_518 _ _ c 2) h_mem_hyp_1720) (le_trans hj hm)
        have h_le_hyp_13234 := h_eq_hyp_3882 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_step_hyp_18046 h_step_hyp_55314 h_tot_deg_le_hyp_34 hnb hnn h_step_hyp_53228 h_sum_mem_hyp_144
        have h_step_hyp_10670 : absDef (S.w d) c < IsCoreArithmeticEqPred (S.w d) c ^ 8 := artin_galois_iff_lem_212 (by
          rw [artin_galois_eq_lem_10518 S.polynomial_rings_lt_lem_158 (S.w d) H, map_pow, artin_galois_eq_lem_4772 S.polynomial_rings_lt_lem_158 (S.w d) H, h_step_hyp_18046, map_one, one_pow]
          simpa using abs_lt_lem_28 (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 c) artin_galois_eq_lem_2282 hnb)
        refine le_trans h_le_hyp_13234 (tensor_liouville_le_lem_58 ?_)
        unfold IsCoreArithmeticLtPred20; rw [if_pos h_step_hyp_10670]; exact le_max_right _ _
      · have h_le_hyp_4060 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c :=
          le_antisymm (artin_galois_le_lem_3380 _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) matrix_linear_eq_lem_13028
        rw [map_pow, map_pow, map_mul, artin_galois_eq_lem_8082 S.polynomial_rings_lt_lem_158 (S.w d) H, artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H, h_le_hyp_4060, ← sq,
          ← pow_mul]
    · have h_step_hyp_45574 : absDef S.polynomial_rings_lt_lem_158 c = 1 := le_antisymm h_le_hyp_10344 (not_lt.mp hnb)
      have hp : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 := by
        unfold coreArithmeticDef; rw [h_step_hyp_18046, h_step_hyp_45574]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [artin_galois_eq_lem_988 S.polynomial_rings_lt_lem_158 (S.w d) H, hp]

namespace ArtinGaloisNs294

theorem artin_galois_eq_lem_8814 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have h_le_hyp_5110 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_le_hyp_5110]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h_le_hyp_5110] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem artin_galois_eq_lem_2530 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [core_arithmetic_prop_lem_170] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 1)

theorem artin_galois_eq_lem_3680 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : norm_le_lem w c ≠ 0)
    (hem : IsCoreArithmeticEqPred w c = 1) (h_step_hyp_55314 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = 1) (hnb : absDef w c < 1) :
    ∀ i, w (c i) = norm_le_lem w c := by
  have hp := artin_galois_eq_lem_8814 w (c 0) (c 1) (norm_le_lem w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have h_step_hyp_62116 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    have h := (div_eq_one_iff_eq (by rwa [artin_galois_eq_lem_2530])).1 h_step_hyp_55314
    rw [artin_galois_eq_lem_2530] at h
    simpa [core_arithmetic_prop_lem_170] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8 := by
    have h_dvd_hyp_98 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [h_dvd_hyp_98]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := artin_galois_eq_lem_8814 w (c 2) (c 3) (norm_le_lem w c) h_step_hyp_62116 hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem artin_galois_eq_lem_5004 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * mvpoly_poly_coeff_ne_zero_lem D c i j = c j * mvpoly_poly_coeff_ne_zero_lem D c i k + c i * mvpoly_poly_coeff_ne_zero_lem D c k j := by
  unfold mvpoly_poly_coeff_ne_zero_lem; ring

theorem artin_galois_lt_lem_876 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c)
    (hn : norm_le_lem w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (mvpoly_poly_coeff_ne_zero_lem D c i k) < M)
    (h2 : w (mvpoly_poly_coeff_ne_zero_lem D c k j) < M) : w (mvpoly_poly_coeff_ne_zero_lem D c i j) < M := by
  have h0 : (0 : Γ) < norm_le_lem w c := zero_lt_iff.mpr hn
  have h := congrArg w (artin_galois_eq_lem_5004 D c i j k)
  rw [map_mul, core_arithmetic_eq_lem_7230] at h
  have hle := Valuation.map_add w (c j * mvpoly_poly_coeff_ne_zero_lem D c i k) (c i * mvpoly_poly_coeff_ne_zero_lem D c k j)
  rw [← h, map_mul, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← mul_max] at hle
  have hlt : norm_le_lem w c * max (w (mvpoly_poly_coeff_ne_zero_lem D c i k)) (w (mvpoly_poly_coeff_ne_zero_lem D c k j)) < norm_le_lem w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem artin_galois_eq_lem_10330 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c)
    (hnn : polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c) :
    w (lam D c) = tensor_liouville_eq_lem D w c := by
  have hn : norm_le_lem w c ≠ 0 := by
    intro h
    have h0 := core_arithmetic_eq_lem_7230 0
    rw [h, Valuation.zero_iff] at h0
    exact coeff_ne_zero_of_val_lem 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) with hM
  have hle : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : tensor_liouville_eq_lem D w c = M / norm_le_lem w c ^ 2 := rfl
  have hnn' : polynomial_rings_eq_lem_2 D w c = max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) / norm_le_lem w c ^ 2 := rfl
  have hmax : max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : tensor_liouville_eq_lem D w c ≤ polynomial_rings_eq_lem_2 D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have prop_fld_1538 : (0 : Γ) < M := lt_of_le_of_lt zero_le matrix_linear_le_lem_662
    have hsym : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) < M → w (mvpoly_poly_coeff_ne_zero_lem D c j i) < M := by
      intro i j hij
      have e : mvpoly_poly_coeff_ne_zero_lem D c j i = - mvpoly_poly_coeff_ne_zero_lem D c i j := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i i) < M := by
      intro i
      have e : mvpoly_poly_coeff_ne_zero_lem D c i i = 0 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
      rw [e, map_zero]
      exact prop_fld_1538
    have det_eq_lem_342 := artin_galois_lt_lem_876 D w c core_arithmetic_eq_lem_7230 hn M
    have h13 := hsym _ _ h
    have h_ne_zero_hyp_410 := det_eq_lem_342 0 3 1 matrix_linear_le_lem_662 h13
    have h21 := det_eq_lem_342 2 1 3 h23 h
    have h_ne_hyp_266 := det_eq_lem_342 0 2 3 h_ne_zero_hyp_410 (hsym _ _ h23)
    have h_step_hyp_48100 := hsym _ _ matrix_linear_le_lem_662
    have h32 := hsym _ _ h23
    have h_le_hyp_10858 := hsym _ _ h_ne_zero_hyp_410
    have h12 := hsym _ _ h21
    have h_le_hyp_11598 := hsym _ _ h_ne_hyp_266
    have h_step_hyp_47216 : ∀ q : Fin 4 × Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le prop_fld_1538)).mpr (fun q _ => h_step_hyp_47216 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, h31, hep, sq]

theorem artin_galois_eq_lem_2496 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    polynomial_rings_eq_lem D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * mvpoly_poly_coeff_ne_zero_lem D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef symbol mvpoly_poly_coeff_ne_zero_lem
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem artin_galois_le_lem_3486 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    w (polynomial_rings_eq_lem D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
  have hN : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c coeff_ne_zero_of_val_lem
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have val_fld_2826 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 1)] at this
  have val_fld_1674 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (coeff_ne_zero_of_val_lem 1), map_one, mul_one]
  have h_dvd_hyp_98 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : norm_le_lem w c ^ 3 = norm_le_lem w c ^ 2 * norm_le_lem w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ norm_le_lem w c := artin_galois_le_lem_954 w c
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := artin_galois_le_lem_3524 w c hN
  rw [artin_galois_eq_lem_2496 D δ c coeff_ne_zero_of_val_lem]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * norm_le_lem w c) * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans val_fld_2826 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by rw [h_dvd_hyp_98, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * norm_le_lem w c * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl val_fld_1674) (hc 3)) (hp 1 0)
      _ = w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by rw [h_dvd_hyp_98, hn3]; ac_rfl

theorem artin_galois_eq_lem_8494 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    artinGaloisDef_44 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    coreArithmeticDef_576 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (artinGaloisDef_44 c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (artinGaloisDef_44 c / c 3 ^ 8)) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have hb : artinGaloisDef_44 c ≠ 0 := by unfold artinGaloisDef_44; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold artinGaloisDef_44
    field_simp
  · have hG : artinGaloisDef_44 c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold coreArithmeticDef_576 symbol
    rw [hl]
    generalize hX : δ (artinGaloisDef_44 c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (artinGaloisDef_44 c / c 3 ^ 8) = Q
    have hbe : artinGaloisDef_44 c = c 3 ^ 8 * (artinGaloisDef_44 c / c 3 ^ 8) := by field_simp
    generalize hg : artinGaloisDef_44 c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem artin_galois_le_lem_3152 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h : F) (n : ℕ) :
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

theorem artin_galois_le_lem_3180 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := artin_galois_le_lem_3152 w δ hap h 7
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

theorem artin_galois_le_lem_3384 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with h_step_hyp_7974
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, h_step_hyp_7974]
    unfold symbol
    field_simp
    ring
  have hr := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem artin_galois_lt_lem_780 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have matrix_linear_le_lem_250 : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra IsSumExistsPred28
    rw [not_lt] at IsSumExistsPred28
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, matrix_linear_le_lem_250 _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A IsSumExistsPred28
    have h4 := up (A ^ 2) h2'
    have h_dvd_hyp_98 := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at h_dvd_hyp_98
    exact absurd hA (not_lt.mpr h_dvd_hyp_98)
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

theorem artin_galois_eq_lem_4214 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    coreArithmeticDef_576 D δ' c - coreArithmeticDef_576 D δ c = artinGaloisDef_44 c * lam D c *
      ((δ' (artinGaloisDef_44 c / c 3 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) - φ * D (artinGaloisDef_44 c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (artinGaloisDef_44 c / c 3 ^ 8)) /
      (artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold coreArithmeticDef_576 symbol
  ring

theorem artin_galois_eq_lem_2788 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2 := by
  have h3 := coeff_ne_zero_of_val_lem 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, mvpoly_poly_coeff_ne_zero_lem]
  field_simp

theorem artin_galois_eq_lem_2220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    D (artinGaloisDef_44 c / c 3 ^ 8) = 8 * (c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 0 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 1) / c 3 ^ 9 := by
  have h3 := coeff_ne_zero_of_val_lem 3
  rw [Derivation.leibniz_div]
  simp only [artinGaloisDef_44, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mvpoly_poly_coeff_ne_zero_lem]
  field_simp
  ring

theorem artin_galois_lt_lem_912 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c) (hnb : absDef w c < 1) :
    w (coreArithmeticDef_576 D δ' c - coreArithmeticDef_576 D δ c) < tensor_liouville_eq_lem D w c ^ 2 := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hN : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c coeff_ne_zero_of_val_lem
  have hN2 : 0 < norm_le_lem w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : tensor_liouville_eq_lem D w c ≠ 0 := artin_galois_ne_zero_lem_492 w c hs
  have val_fld_2864 : 0 < tensor_liouville_eq_lem D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have h_dvd_hyp_98 := artin_galois_lt_lem_110 w h2
  rw [artin_galois_eq_lem_4214 D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact val_fld_2864
  have complexAnalyticDef_38 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have mvpoly_poly_weighted_homog_le_lem_2 : w (c 1 / c 3) = 1 := by rw [map_div₀, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self hN]
  have h_step_hyp_3654 : w (artinGaloisDef_44 c) = absDef w c * norm_le_lem w c ^ 8 := by
    unfold absDef; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have wittMvpolyDef_14 : w (artinGaloisDef_44 c / c 3 ^ 8) = absDef w c := by
    rw [map_div₀, map_pow, core_arithmetic_eq_lem_7230]; rfl
  have h_step_hyp_54510 : w (lam D c) ≤ tensor_liouville_eq_lem D w c := by
    unfold lam
    rw [map_div₀, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← sq, div_le_iff₀ hN2]
    exact artin_galois_le_lem_3524 w c hN 3 1
  have h_step_hyp_45988 : w (D (c 1 / c 3)) ≤ tensor_liouville_eq_lem D w c := by
    rw [artin_galois_eq_lem_2788 D c coeff_ne_zero_of_val_lem, map_div₀, map_pow, core_arithmetic_eq_lem_7230, div_le_iff₀ hN2]
    exact artin_galois_le_lem_3524 w c hN 3 1
  have h_step_hyp_35100 : w (D (artinGaloisDef_44 c / c 3 ^ 8)) ≤ w 8 * tensor_liouville_eq_lem D w c := by
    rw [artin_galois_eq_lem_2220 D c coeff_ne_zero_of_val_lem, map_div₀, map_mul, map_pow, core_arithmetic_eq_lem_7230,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 0 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 1) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, core_arithmetic_eq_lem_7230]
      · calc norm_le_lem w c ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D c 3 0) ≤ norm_le_lem w c ^ 7 * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :=
              mul_le_mul_right (artin_galois_le_lem_3524 w c hN 3 0) _
          _ = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc norm_le_lem w c ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) ≤ norm_le_lem w c ^ 7 * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :=
              mul_le_mul_right (artin_galois_le_lem_3524 w c hN 3 1) _
          _ = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 0 - c 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 3 1)
        ≤ w 8 * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 9 := by ac_rfl
  have h_step_hyp_21834 : w (δ' (artinGaloisDef_44 c / c 3 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) - φ * D (artinGaloisDef_44 c / c 3 ^ 8)) ≤
      w 2 * absDef w c := by
    rw [← wittMvpolyDef_14]; exact hc _
  have h_step_hyp_47138 : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [mvpoly_poly_weighted_homog_le_lem_2] using hc (c 1 / c 3)
  have h_step_hyp_29826 : w ((δ' (artinGaloisDef_44 c / c 3 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) - φ * D (artinGaloisDef_44 c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (artinGaloisDef_44 c / c 3 ^ 8)) ≤ w 2 * (max (absDef w c) (w 8) * tensor_liouville_eq_lem D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * absDef w c * tensor_liouville_eq_lem D w c := mul_le_mul' h_step_hyp_21834 h_step_hyp_45988
        _ ≤ w 2 * (max (absDef w c) (w 8) * tensor_liouville_eq_lem D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * tensor_liouville_eq_lem D w c) := mul_le_mul' h_step_hyp_47138 h_step_hyp_35100
        _ ≤ w 2 * (max (absDef w c) (w 8) * tensor_liouville_eq_lem D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (absDef w c * norm_le_lem w c ^ 8) := by
    simp only [map_mul, map_pow, wittMvpolyDef_14, mvpoly_poly_weighted_homog_le_lem_2, core_arithmetic_eq_lem_7230, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have prop_fld_1538 : absDef w c * norm_le_lem w c ^ 8 ≠ 0 := by
    rw [← h_step_hyp_3654]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (absDef w c * norm_le_lem w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero complexAnalyticDef_38 prop_fld_1538)
  rw [map_div₀, hden, map_mul, map_mul, h_step_hyp_3654, div_lt_iff₀ hpos]
  have hm : max (absDef w c) (w 8) * tensor_liouville_eq_lem D w c ^ 2 < tensor_liouville_eq_lem D w c ^ 2 :=
    mul_lt_of_lt_one_left val_fld_2864 (max_lt hnb h_dvd_hyp_98)
  calc absDef w c * norm_le_lem w c ^ 8 * w (lam D c) * w _
      ≤ absDef w c * norm_le_lem w c ^ 8 * tensor_liouville_eq_lem D w c * (w 2 * (max (absDef w c) (w 8) * tensor_liouville_eq_lem D w c)) :=
        mul_le_mul' (mul_le_mul_right h_step_hyp_54510 _) h_step_hyp_29826
    _ = max (absDef w c) (w 8) * tensor_liouville_eq_lem D w c ^ 2 * (w 2 * (absDef w c * norm_le_lem w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < tensor_liouville_eq_lem D w c ^ 2 * (w 2 * (absDef w c * norm_le_lem w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem artin_galois_le_lem_134 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c) (hnb : absDef w c < 1) (hnn : polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c)
    (hmn : mvpolyPolySumDef_62 D w δ c 2 = tensor_liouville_eq_lem D w c) :
    tensor_liouville_eq_lem D w c ^ 2 ≤ w (coreArithmeticDef_576 D δ c) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hN : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c coeff_ne_zero_of_val_lem
  have val_fld_2864 : 0 < tensor_liouville_eq_lem D w c := zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 w c hs)
  have val_fld_4070 : 0 < norm_le_lem w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have complexAnalyticDef_38 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self hN]
  obtain ⟨hl, hg, he⟩ := artin_galois_eq_lem_8494 D δ c hs
  have val_fld_4140 := artin_galois_eq_lem_10330 D w c coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_7230 hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hmi : w (polynomial_rings_eq_lem D δ c 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
    unfold mvpolyPolySumDef_62 at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := artin_galois_le_lem_3486 D w δ hap c coeff_ne_zero_of_val_lem
  have h_dvd_hyp_98 := artin_galois_lt_lem_110 w h2
  have hlt : w (polynomial_rings_eq_lem D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (polynomial_rings_eq_lem D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos val_fld_2864 (pow_pos val_fld_4070 3)) h_dvd_hyp_98
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (polynomial_rings_eq_lem D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          polynomial_rings_eq_lem D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = tensor_liouville_eq_lem D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230] at hX
    have matrix_linear_eq_lem_9940 : norm_le_lem w c * norm_le_lem w c * norm_le_lem w c = norm_le_lem w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [matrix_linear_eq_lem_9940, mul_comm (tensor_liouville_eq_lem D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have h_mem_hyp_3364 : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = tensor_liouville_eq_lem D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, val_fld_4140, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have h_step_hyp_51472 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = artinGaloisDef_44 c / c 1 ^ 8 := by
      unfold artinGaloisDef_44; field_simp [coeff_ne_zero_of_val_lem 1]
    rw [e, map_div₀, map_pow, core_arithmetic_eq_lem_7230]; unfold absDef at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := artin_galois_lt_lem_780 w h2 _ h_step_hyp_51472
  have hE := artin_galois_le_lem_3180 D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := artin_galois_le_lem_3384 D core_arithmetic_eq_lem_21646 w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, val_fld_4140, wr, one_pow, one_mul] at hE
  rw [← hl, val_fld_4140] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]; ring
  have key : coreArithmeticDef_576 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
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
    rw [map_div₀, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_mul_eq_mul_div,
      mul_comm (norm_le_lem w c ^ 4) (w 2), div_self (mul_ne_zero complexAnalyticDef_38 (pow_ne_zero 4 hN))]
  have h_measurable_hyp_90 : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (coreArithmeticDef_576 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < tensor_liouville_eq_lem D w c ^ 2 := by
    rw [key, map_mul, map_mul, val_fld_4140]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right h_measurable_hyp_90 _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * tensor_liouville_eq_lem D w c * (w 2 * (tensor_liouville_eq_lem D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (tensor_liouville_eq_lem D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (tensor_liouville_eq_lem D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos val_fld_2864 2) hm
  have e : coreArithmeticDef_576 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (coreArithmeticDef_576 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_mem_hyp_3364]; exact hdiff), h_mem_hyp_3364]

theorem artin_galois_eq_lem_7032 : ArtinGaloisStruct300 := by
  intro K F _ _ _ _ _ D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 _ _ hem h_step_hyp_55314 _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≠ 0 := artin_galois_ne_zero_lem_90 _ _ mvpoly_poly_supp_mem_lem_114.ne
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_3680 S.polynomial_rings_lt_lem_158 _ mvpoly_poly_supp_mem_lem_114.eq hnc hem h_step_hyp_55314 hnb
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := artin_galois_le_lem_134 D core_arithmetic_eq_lem_21646 S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 _ mvpoly_poly_supp_mem_lem_114 core_arithmetic_eq_lem_7230 hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := artin_galois_lt_lem_912 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ h2 hc _ mvpoly_poly_supp_mem_lem_114 core_arithmetic_eq_lem_7230 hnb
  have heq : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) =
      S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) := by
    have e : coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) +
        (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) - coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch polynomial_rings_le_of_mvpoly_poly_lem_152)]
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow artinGaloisDef_142 (S.w d _), H, ← map_pow, heq]
  apply tensor_liouville_le_lem_58
  rw [show tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 4 =
    (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le polynomial_rings_le_of_mvpoly_poly_lem_152 2

end ArtinGaloisNs294

theorem artin_galois_prop_lem_2448 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → ConvexMeasureNs14 2 w δ → CoreArithmeticOneNs D c →
      CombinatoricsGraphNs72 D w δ c → IsCoreArithmeticEqPred w c < 1 → absDef w c < IsCoreArithmeticEqPred w c ^ 8 →
      w (coreArithmeticDef_576 D δ c) ^ 2 ≤ max (max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c)) ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4))
    (h_step_hyp_4904 : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (h_tot_deg_le_hyp_34 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  exact artin_galois_prop_lem_1682 ArtinGaloisNs294.artin_galois_eq_lem_7032 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 hB h_step_hyp_4904 h_tot_deg_le_hyp_34


lemma artin_galois_prop_lem_1904 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T h_step_hyp_1472 h_step_hyp_45956 h_step_hyp_56410 h_step_hyp_45432 h_step_hyp_61720 h_step_hyp_34786 e1 e2 matrix_linear_eq_lem_9940 : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w matrix_linear_eq_lem_9940 = 1)
    (E : e1 * C ^ 7 * h_step_hyp_56410 + e2 * S ^ 7 * h_step_hyp_1472 + matrix_linear_eq_lem_9940 * T ^ 7 * h_step_hyp_45432 = 0)
    (L1 : C * h_step_hyp_45432 = A * h_step_hyp_45956 + T * h_step_hyp_56410) (L2 : A * h_step_hyp_61720 = C * h_step_hyp_1472 - S * h_step_hyp_56410)
    (ArtinGaloisNs1838 : A * h_step_hyp_34786 = S * h_step_hyp_45432 - T * h_step_hyp_1472) :
    w h_step_hyp_56410 ≤ max (w h_step_hyp_1472) (w h_step_hyp_45956) ∧ w h_step_hyp_45432 ≤ max (w h_step_hyp_1472) (w h_step_hyp_45956) ∧
      w h_step_hyp_61720 ≤ max (w h_step_hyp_1472) (w h_step_hyp_45956) ∧ w h_step_hyp_34786 ≤ max (w h_step_hyp_1472) (w h_step_hyp_45956) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have linear_recurrence_eq_lem_486 : w h_step_hyp_45432 ≤ max (w h_step_hyp_45956) (w h_step_hyp_56410) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w h_step_hyp_45432 = w (C * h_step_hyp_45432) := by rw [map_mul, hC]
      _ = w (A * h_step_hyp_45956 + T * h_step_hyp_56410) := by rw [L1]
      _ ≤ max (w (A * h_step_hyp_45956)) (w (T * h_step_hyp_56410)) := Valuation.map_add _ _ _
      _ ≤ N * max (w h_step_hyp_45956) (w h_step_hyp_56410) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have linear_recurrence_eq_lem_500 : w h_step_hyp_56410 ≤ max (w h_step_hyp_1472) (w h_step_hyp_45956) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w h_step_hyp_56410 := lt_of_le_of_lt zero_le hlt
    have h_le_hyp_1160 : w h_step_hyp_45432 ≤ w h_step_hyp_56410 := linear_recurrence_eq_lem_486.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * h_step_hyp_56410 = -(e2 * S ^ 7 * h_step_hyp_1472 + matrix_linear_eq_lem_9940 * T ^ 7 * h_step_hyp_45432) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * h_step_hyp_56410) = N ^ 7 * w h_step_hyp_56410 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * h_step_hyp_1472) < N ^ 7 * w h_step_hyp_56410 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (matrix_linear_eq_lem_9940 * T ^ 7 * h_step_hyp_45432) < N ^ 7 * w h_step_hyp_56410 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right h_le_hyp_1160 _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * h_step_hyp_56410) = w (e2 * S ^ 7 * h_step_hyp_1472 + matrix_linear_eq_lem_9940 * T ^ 7 * h_step_hyp_45432) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have linear_recurrence_eq_lem_320 : w h_step_hyp_45432 ≤ max (w h_step_hyp_1472) (w h_step_hyp_45956) := linear_recurrence_eq_lem_486.trans (max_le (le_max_right _ _) linear_recurrence_eq_lem_500)
  refine ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_step_hyp_61720 = w (A * h_step_hyp_61720) := by rw [map_mul, hA]
      _ = w (C * h_step_hyp_1472 - S * h_step_hyp_56410) := by rw [L2]
      _ ≤ max (w (C * h_step_hyp_1472)) (w (S * h_step_hyp_56410)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_step_hyp_1472) (w h_step_hyp_45956) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le linear_recurrence_eq_lem_500)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_step_hyp_34786 = w (A * h_step_hyp_34786) := by rw [map_mul, hA]
      _ = w (S * h_step_hyp_45432 - T * h_step_hyp_1472) := by rw [ArtinGaloisNs1838]
      _ ≤ max (w (S * h_step_hyp_45432)) (w (T * h_step_hyp_1472)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_step_hyp_1472) (w h_step_hyp_45956) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le linear_recurrence_eq_lem_320)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma artin_galois_prop_lem_1132 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (WittSubspaceNs1172 s SchemesCurvesNs650 t : Fin 4) (e1 e2 matrix_linear_eq_lem_9940 : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w matrix_linear_eq_lem_9940 = 1)
    (E : e1 * b SchemesCurvesNs650 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 SchemesCurvesNs650 + e2 * b s ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 s +
      matrix_linear_eq_lem_9940 * b t ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 t = 0)
    (hA : w (b WittSubspaceNs1172) = norm_le_lem w b) (hC : w (b SchemesCurvesNs650) = norm_le_lem w b) (hS : w (b s) < norm_le_lem w b)
    (hT : w (b t) < norm_le_lem w b) :
    w (mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 SchemesCurvesNs650) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 s)) (w (mvpoly_poly_coeff_ne_zero_lem D b SchemesCurvesNs650 t)) ∧
      w (mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 t) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 s)) (w (mvpoly_poly_coeff_ne_zero_lem D b SchemesCurvesNs650 t)) ∧
      w (mvpoly_poly_coeff_ne_zero_lem D b SchemesCurvesNs650 s) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 s)) (w (mvpoly_poly_coeff_ne_zero_lem D b SchemesCurvesNs650 t)) ∧
      w (mvpoly_poly_coeff_ne_zero_lem D b s t) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b WittSubspaceNs1172 s)) (w (mvpoly_poly_coeff_ne_zero_lem D b SchemesCurvesNs650 t)) :=
  artin_galois_prop_lem_1904 w _ _ _ _ _ _ _ _ _ _ _ e1 e2 matrix_linear_eq_lem_9940 hA hC hS hT h1 h2 h3 E
    (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring) (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring) (by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring)

lemma artin_galois_eq_lem_7722 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D b l k) = w (mvpoly_poly_coeff_ne_zero_lem D b k l) := by
  rw [show mvpoly_poly_coeff_ne_zero_lem D b l k = -mvpoly_poly_coeff_ne_zero_lem D b k l by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]

lemma artin_galois_le_lem_2098 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ Y)
    (h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) ≤ Y) (h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ Y) (h12 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ Y)
    (h13 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ Y) (h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ Y) : tensor_liouville_eq_lem D w b ≤ Y / norm_le_lem w b ^ 2 := by
  unfold tensor_liouville_eq_lem
  refine artin_galois_le_lem_2824 (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (mvpoly_poly_coeff_ne_zero_lem D b k k) ≤ Y := fun k => by simp [mvpoly_poly_coeff_ne_zero_lem]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [artin_galois_eq_lem_7722]

lemma artin_galois_le_lem_1194 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (h_dvd_hyp_98 : (8 : F) ≠ 0)
    (matrix_linear_le_lem_662 : max (w (b 0)) (w (b 1)) = norm_le_lem w b) (h23 : max (w (b 2)) (w (b 3)) = norm_le_lem w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < norm_le_lem w b) (hj : w (b j) < norm_le_lem w b) :
    tensor_liouville_eq_lem D w b ≤ polynomial_rings_eq_lem_2 D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have diff_deriv_eq_lem_12 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h_dvd_hyp_98
    · exact h
  have prop_fld_2 : ∀ x y : Γ, max x y = norm_le_lem w b → x < norm_le_lem w b → y = norm_le_lem w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have h_step_hyp_48100 : max (w (b 1)) (w (b 0)) = norm_le_lem w b := by rw [max_comm]; exact matrix_linear_le_lem_662
  have h32 : max (w (b 3)) (w (b 2)) = norm_le_lem w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have h_eventually_hyp_114 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < norm_le_lem w b →
      w (b t) < norm_le_lem w b → tensor_liouville_eq_lem D w b ≤ polynomial_rings_eq_lem_2 D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold polynomial_rings_eq_lem_2
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := artin_galois_prop_lem_1132 (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 h_eventually_hyp_114
        (by simp only [mvpoly_poly_coeff_ne_zero_lem]; linear_combination b 1 * diff_deriv_eq_lem_12 - D (b 1) * heq)
        (prop_fld_2 _ _ matrix_linear_le_lem_662 hs') (prop_fld_2 _ _ h23 ht') hs' ht'
      rw [artin_galois_eq_lem_7722 w b 0 1, artin_galois_eq_lem_7722 w b 2 3] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
      exact artin_galois_le_lem_2098 w b _ (le_max_left _ _) linear_recurrence_eq_lem_844
        (by rw [← artin_galois_eq_lem_7722]; exact linear_recurrence_eq_lem_320) linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486 (le_max_right _ _)
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := artin_galois_prop_lem_1132 (D := D) w b 1 0 2 3 (-1) 1 1 h_eventually_hyp_114 e1 e1
        (by simp only [mvpoly_poly_coeff_ne_zero_lem]; linear_combination b 1 * diff_deriv_eq_lem_12 - D (b 1) * heq)
        (prop_fld_2 _ _ matrix_linear_le_lem_662 hs') (prop_fld_2 _ _ h32 ht') hs' ht'
      rw [artin_galois_eq_lem_7722 w b 0 1] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
      exact artin_galois_le_lem_2098 w b _ (le_max_left _ _)
        (by rw [← artin_galois_eq_lem_7722]; exact linear_recurrence_eq_lem_320) linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (le_max_right _ _)
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := artin_galois_prop_lem_1132 (D := D) w b 0 1 3 2 1 (-1) (-1) e1 h_eventually_hyp_114 h_eventually_hyp_114
        (by simp only [mvpoly_poly_coeff_ne_zero_lem]; linear_combination b 0 * diff_deriv_eq_lem_12 - D (b 0) * heq)
        (prop_fld_2 _ _ h_step_hyp_48100 hs') (prop_fld_2 _ _ h23 ht') hs' ht'
      rw [artin_galois_eq_lem_7722 w b 2 3] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
      exact artin_galois_le_lem_2098 w b _ (le_max_left _ _) linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844
        (by rw [← artin_galois_eq_lem_7722]; exact linear_recurrence_eq_lem_320) (le_max_right _ _)
    · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := artin_galois_prop_lem_1132 (D := D) w b 0 1 2 3 (-1) (-1) 1 h_eventually_hyp_114 h_eventually_hyp_114 e1
        (by simp only [mvpoly_poly_coeff_ne_zero_lem]; linear_combination b 0 * diff_deriv_eq_lem_12 - D (b 0) * heq)
        (prop_fld_2 _ _ h_step_hyp_48100 hs') (prop_fld_2 _ _ h32 ht') hs' ht'
      exact artin_galois_le_lem_2098 w b _ (le_max_left _ _) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
        (by rw [← artin_galois_eq_lem_7722]; exact linear_recurrence_eq_lem_320) linear_recurrence_eq_lem_844 (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd matrix_linear_le_lem_662 (ne_of_lt (max_lt hi hj))
    | exact absurd matrix_linear_le_lem_662 (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma artin_galois_le_lem_2592 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_dvd_hyp_98 : (8 : F) ≠ 0)
    (hn : norm_le_lem w a ≠ 0) (q q' : Fin 3 × Bool) (hs : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q))
    (matrix_linear_le_lem_662 : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) = 1) (h23 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ q)) = 1)
    (h' : IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q') < 1) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) ≤ polynomial_rings_eq_lem_2 D w (complex_analytic_eq_lem_4 a ζ q) := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hnc : norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem w a := artin_galois_eq_lem_6098 w a ζ hζ q
  have hnz : norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [artin_galois_iff_lem_430 w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (complex_analytic_eq_lem_4 a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have h_eq_hyp_6922 : max (w (complex_analytic_eq_lem_4 a ζ q 0)) (w (complex_analytic_eq_lem_4 a ζ q 1)) = norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) :=
    (div_eq_one_iff_eq hnz).mp matrix_linear_le_lem_662
  have h_sum_mem_hyp_66 : max (w (complex_analytic_eq_lem_4 a ζ q 2)) (w (complex_analytic_eq_lem_4 a ζ q 3)) = norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) := by
    unfold IsCoreArithmeticEqPred at h23
    rw [artin_galois_eq_lem_1660] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact artin_galois_le_lem_1194 w _ hs h_dvd_hyp_98 h_eq_hyp_6922 h_sum_mem_hyp_66 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma artin_galois_eq_lem_158 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a := by
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D b i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : norm_le_lem w b = norm_le_lem w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact artin_galois_le_lem_954 w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := artin_galois_le_lem_954 w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold tensor_liouville_eq_lem
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [matrix_linear_eq_lem_8968]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [matrix_linear_eq_lem_8968 (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma artin_galois_eq_lem_1098 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact artin_galois_eq_lem_158 w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]) (fun _ => by simp) (fun _ => by simp)
  · exact artin_galois_eq_lem_158 w a _ 1 σ σ artin_galois_lt_lem_100
      (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact artin_galois_eq_lem_158 w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]) (fun _ => by simp) (fun _ => by simp)
  · exact artin_galois_eq_lem_158 w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]) (fun _ => by simp)
      (fun _ => by simp)
  · exact artin_galois_eq_lem_158 w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact artin_galois_eq_lem_158 w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma artin_galois_le_lem_3666 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma artin_galois_le_lem_3740 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := artin_galois_le_lem_3666 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma artin_galois_le_lem_1208 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := artin_galois_le_lem_3740 w δ hap h2 x (δ x) (by simp)
  have s2 := artin_galois_le_lem_3740 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have witt_subspace_eq_lem_2272 := artin_galois_le_lem_3740 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have matrix_linear_eq_lem_9940 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, matrix_linear_eq_lem_9940] at witt_subspace_eq_lem_2272
  exact witt_subspace_eq_lem_2272

lemma artin_galois_lt_lem_166 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_dvd_hyp_98 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have core_arithmetic_ne_zero_lem_70 : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have matrix_linear_le_lem_512 : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, core_arithmetic_ne_zero_lem_70, one_mul]
  have core_arithmetic_iff_lem_736 : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ matrix_linear_le_lem_512
  have matrix_linear_eq_lem_10522 : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, one_mul]
  rw [matrix_linear_eq_lem_10522] at h_dvd_hyp_98
  exact lt_irrefl _ h_dvd_hyp_98

lemma artin_galois_prop_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_step_hyp_51472 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := artin_galois_lt_lem_166 w h2 A hA h_step_hyp_51472
  have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have h_step_hyp_11700 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_le_hyp_1800 := hR A hA1
  have h_eq_hyp_2048 := artin_galois_le_lem_1208 w δ hap h2 h
  set G := A ^ 8 - 1 with h_step_hyp_17858
  have val_fld_2938 : w G ≤ 1 := h_step_hyp_51472.le
  have h_eq_hyp_5578 := artin_galois_le_lem_3666 w δ hap (h ^ 8) G
  have core_arithmetic_eq_lem_1168 := artin_galois_le_lem_3666 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_step_hyp_17858, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have val_fld_5152 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, val_fld_5152]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = matrix_linear_eq_lem_9940 at core_arithmetic_eq_lem_1168
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_le_hyp_1800
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_eq_hyp_2048
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at h_eq_hyp_5578
  have r1 : w (4 * A ^ 7 * matrix_linear_eq_lem_9940 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_step_hyp_11700, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w matrix_linear_eq_lem_9940 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_step_hyp_21354 core_arithmetic_eq_lem_1168
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' core_arithmetic_exists_lem_718 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_le_hyp_1800 (max_le ?_ (max_le h_step_hyp_21354 val_fld_2938))
      rw [map_mul]
      exact mul_le_one' core_arithmetic_exists_lem_718 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have matrix_linear_le_lem_238 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_le_hyp_11598 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' val_fld_2938 h_eq_hyp_2048
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := h_eq_hyp_5578
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl val_fld_2938)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have h_step_hyp_27298 : w (-(4 * A ^ 7 * matrix_linear_eq_lem_9940 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) matrix_linear_le_lem_238
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) h_step_hyp_27298
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace ArtinGaloisNs262

theorem artin_galois_le_lem_1770 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_lt_hyp_492 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h_le_hyp_11598
  have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
  have hζ1 : w ζ = 1 := artin_galois_eq_lem_706 w ζ hζ
  have h_step_hyp_20354 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have h_step_hyp_47996 : w (ζ - 1) < 1 :=
    artin_galois_lt_lem_166 w h2 ζ hζ1 (by rw [h_step_hyp_20354, Valuation.map_neg]; exact h2)
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 ζ h_step_hyp_47996
  rw [h_step_hyp_20354] at hR
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have h_subset_hyp_82 : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [deriv_coeff_nat_deg_le_lem_6, map_one, max_self])
  have h_step_hyp_38272 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le h_step_hyp_21354 ?_)
    · rw [map_mul]; exact mul_le_one' core_arithmetic_exists_lem_718 (h_subset_hyp_82 2)
    · rw [Valuation.map_neg]; exact core_arithmetic_exists_lem_718
  have complex_analytic_eq_lem_38 := artin_galois_le_lem_3666 w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at complex_analytic_eq_lem_38
  have prop_fld_1244 : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm complex_analytic_eq_lem_38 zero_le)
  have val_fld_146 := artin_galois_le_lem_3666 w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at val_fld_146
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, prop_fld_1244, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) val_fld_146)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have has_deriv_eq_lem_62 : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl core_arithmetic_exists_lem_718
      _ = w 2 := mul_one _
  have mm := artin_galois_le_lem_3666 w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have h_step_hyp_24932 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl core_arithmetic_exists_lem_718
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact has_deriv_eq_lem_62
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' core_arithmetic_exists_lem_718 hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_lt_hyp_492]; exact h_step_hyp_24932
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR h_step_hyp_38272))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (h_subset_hyp_82 4))
  rwa [mul_right_comm, map_mul, deriv_coeff_nat_deg_le_lem_6, mul_one] at hfin

theorem artin_galois_eq_lem_5174 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 1 a) = matrix_linear_ne_zero_lem_760 D w δ a := by
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) k) = w (polynomial_rings_eq_lem D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) 0 = -polynomial_rings_eq_lem D δ a 0 := by
        simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]; ring
      show w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) 0) = w (polynomial_rings_eq_lem D δ a 0)
      rw [this, Valuation.map_neg]
    · have : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) 1 = polynomial_rings_eq_lem D δ a 2 := by
        simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]
      simp only [this]; rfl
    · have : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) 2 = polynomial_rings_eq_lem D δ a 1 := by
        simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]
      simp only [this]; rfl
    · have : polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) 3 = -polynomial_rings_eq_lem D δ a 3 := by
        simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove]; ring
      show w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 1 a) 3) = w (polynomial_rings_eq_lem D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : norm_le_lem w (lin_indep_exists_lem ζ 1 a) = norm_le_lem w a := by
    rw [artin_galois_eq_lem_6050, artin_galois_eq_lem_6050]
    simp only [lin_indep_exists_lem, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, mvpolyPolySumDef_62 D w δ (lin_indep_exists_lem ζ 1 a) k = mvpolyPolySumDef_62 D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold mvpolyPolySumDef_62; rw [hmi, hn]
  unfold matrix_linear_ne_zero_lem_760
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact artin_galois_le_lem_518 w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : mvpolyPolySumDef_62 D w δ a k = mvpolyPolySumDef_62 D w δ (lin_indep_exists_lem ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact artin_galois_le_lem_518 w δ (lin_indep_exists_lem ζ 1 a) _

theorem artin_galois_le_lem_808 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have h_step_hyp_21354 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' h_step_hyp_21354 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem artin_galois_eq_lem_8488 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        polynomial_rings_eq_lem D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * mvpolyPolyMvpolyDef D (lin_indep_exists_lem ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, lin_indep_exists_lem, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem artin_galois_le_lem_1864 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : norm_le_lem w a ≠ 0) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hb : ∀ i, lin_indep_exists_lem ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [lin_indep_exists_lem]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      mvpoly_poly_coeff_ne_zero_lem D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact artin_galois_le_lem_3524 w a hn _ _

theorem artin_galois_le_lem_3792 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : norm_le_lem w a ≠ 0) (k : Fin 4) :
    w (4 * mvpolyPolyMvpolyDef D (lin_indep_exists_lem ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have coreArithmeticDef_1336 : ∀ i, w (4 * e i) ≤ norm_le_lem w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (artin_galois_le_lem_808 w δ ζ (a 3) h2 hap hζ h4) (artin_galois_le_lem_954 w a 3)
    · simp [he]
    · exact le_trans (artin_galois_le_lem_808 w δ ζ (a 1) h2 hap hζ h4) (artin_galois_le_lem_954 w a 1)
  have hb : ∀ i j l, w (4 * (e i * mvpoly_poly_coeff_ne_zero_lem D (lin_indep_exists_lem ζ 2 a) j l)) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ norm_le_lem w a * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) :=
          mul_le_mul' (coreArithmeticDef_1336 i) (artin_galois_le_lem_1864 D w a ζ hζ hD hn j l)
      _ = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [artin_galois_eq_lem_662]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem artin_galois_le_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : norm_le_lem w a ≠ 0) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 2 a)) (tensor_liouville_eq_lem D w a) := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hnb : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = norm_le_lem w a := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using artin_galois_eq_lem_6098 w a ζ hζ (2, false)
  have hk : ∀ k, mvpolyPolySumDef_62 D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 2 a)) (tensor_liouville_eq_lem D w a) := by
    intro k
    unfold mvpolyPolySumDef_62
    refine le_trans (abs_le_lem_518 (y := w (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := artin_galois_eq_lem_8488 D δ a ζ hD k
      have hw : w (polynomial_rings_eq_lem D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * mvpolyPolyMvpolyDef D (lin_indep_exists_lem ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (artin_galois_le_lem_3792 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact artin_galois_le_lem_518 w δ (lin_indep_exists_lem ζ 2 a) k
  show Finset.univ.sup (mvpolyPolySumDef_62 D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have h_le_hyp_916 : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [h_le_hyp_916]
  exact hk _

lemma artin_galois_eq_lem_1864 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have core_arithmetic_eq_lem_15176 : w v ≤ N := hm ▸ le_max_right _ _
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
    rcases lt_or_eq_of_le core_arithmetic_eq_lem_15176 with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem artin_galois_eq_lem_7414 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c)
    (hem : ¬ IsCoreArithmeticEqPred w c < 1) : ∀ i, w (c i) = norm_le_lem w c := by
  have hn : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have h_integral_hyp_2 := hr
  unfold CombinatoricsGraphNs72 at h_integral_hyp_2
  rw [if_neg hem] at h_integral_hyp_2
  obtain ⟨h_step_hyp_34094, hnb, _, _⟩ := h_integral_hyp_2
  have h_step_hyp_18046 : IsCoreArithmeticEqPred w c = 1 := le_antisymm (artin_galois_eq_zero_lem_940 w c) (not_lt.mp hem)
  have h_eq_hyp_6922 : max (w (c 0)) (w (c 1)) = norm_le_lem w c := (div_eq_one_iff_eq hn).mp h_step_hyp_18046
  have h_sum_mem_hyp_66 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    unfold IsCoreArithmeticEqPred at h_step_hyp_34094
    rw [artin_galois_eq_lem_1660] at h_step_hyp_34094
    exact (div_eq_one_iff_eq hn).mp h_step_hyp_34094
  have hb : w (artinGaloisDef_44 c) < norm_le_lem w c ^ 8 := by
    unfold absDef at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem w c ^ 8 := hb
  have h_step_hyp_55124 : w (c 3 ^ 8 - c 2 ^ 8) < norm_le_lem w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := artin_galois_eq_lem_1864 w _ _ _ h_eq_hyp_6922 hb01
  obtain ⟨h3, h2⟩ := artin_galois_eq_lem_1864 w _ _ _ (by rw [max_comm]; exact h_sum_mem_hyp_66) h_step_hyp_55124
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem artin_galois_le_lem_1974 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D c)
    (log_height_finrank_log_le_lem_8 : ∀ i, w (c i) = norm_le_lem w c) (hnb : absDef w c < 1) (hmn : mvpolyPolySumDef_62 D w δ c 2 < tensor_liouville_eq_lem D w c) :
    w (coreArithmeticDef_576 D δ c) ≤ tensor_liouville_eq_lem D w c ^ 2 := by
  have hn : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have hnp : 0 < norm_le_lem w c := zero_lt_iff.mpr hn
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = norm_le_lem w c := log_height_finrank_log_le_lem_8 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, h_step_hyp_26740⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_step_hyp_39132 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [h_step_hyp_26740, mul_zero])
  obtain ⟨A, h_ne_zero_hyp_1368⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have h_step_hyp_18508 : w (c 1) = w (c 3) * w h := by rw [h_step_hyp_26740, map_mul]
  have h_step_hyp_25794 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← h_step_hyp_18508, mul_one, log_height_finrank_log_le_lem_8 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [log_height_finrank_log_le_lem_8 0, log_height_finrank_log_le_lem_8 1]
      rw [h_ne_zero_hyp_1368, h_step_hyp_26740, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_step_hyp_39132)) e
  have h_step_hyp_9888 : A ^ 8 - 1 = artinGaloisDef_44 c / (c 3 * h) ^ 8 := by
    unfold artinGaloisDef_44; rw [h_ne_zero_hyp_1368, h_step_hyp_26740]; field_simp
  have h_ne_zero_hyp_1506 : A ^ 8 - 1 ≠ 0 := by
    rw [h_step_hyp_9888]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_step_hyp_39132))
    unfold artinGaloisDef_44; exact sub_ne_zero.mpr hs.off.1
  have h_step_hyp_51472 : w (A ^ 8 - 1) < 1 := by
    have h_lt_hyp_2200 := hnb
    unfold absDef at h_lt_hyp_2200
    rw [h_step_hyp_9888, map_div₀, map_pow, ← h_step_hyp_26740, log_height_finrank_log_le_lem_8 1]
    exact h_lt_hyp_2200
  have h_step_hyp_22772 : coreArithmeticDef_576 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : artinGaloisDef_44 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold artinGaloisDef_44; rw [h_ne_zero_hyp_1368, h_step_hyp_26740]; field_simp
    have hq : c 1 / c 3 = h := by rw [h_step_hyp_26740]; field_simp
    unfold coreArithmeticDef_576 symbol lam mvpoly_poly_coeff_ne_zero_lem
    rw [hg, hq]
    unfold artinGaloisDef_44
    rw [h_ne_zero_hyp_1368, h_step_hyp_26740, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ tensor_liouville_eq_lem D w c := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = c 3 ^ 2 * D h := by
      unfold mvpoly_poly_coeff_ne_zero_lem; rw [h_step_hyp_26740, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := artin_galois_le_lem_3524 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (tensor_liouville_eq_lem D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_step_hyp_98 : w (D (h * A)) ≤ tensor_liouville_eq_lem D w c := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold mvpoly_poly_coeff_ne_zero_lem; rw [h_ne_zero_hyp_1368, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := artin_galois_le_lem_3524 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (tensor_liouville_eq_lem D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * tensor_liouville_eq_lem D w c := by
    have h_step_hyp_16024 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(polynomial_rings_eq_lem D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold polynomial_rings_eq_lem
      rw [artin_galois_eq_lem_1460]
      simp only [Function.comp_apply]
      unfold mvpoly_poly_coeff_ne_zero_lem
      rw [h_ne_zero_hyp_1368, h_step_hyp_26740, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (polynomial_rings_eq_lem D δ c 2) ≤ w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
      have e : w (polynomial_rings_eq_lem D δ c 2) = mvpolyPolySumDef_62 D w δ c 2 * norm_le_lem w c ^ 3 := by
        unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, h_step_hyp_25794, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have matrix_linear_eq_lem_662 := artin_galois_le_lem_3666 w δ hap (c 3) (h * A)
    have matrix_linear_eq_lem_8308 := artin_galois_le_lem_3666 w δ hap (c 3) h
    have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
    have h_step_hyp_21354 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at matrix_linear_eq_lem_662
    have h_prod_mem_hyp_4 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
      rw [map_mul, map_mul, map_pow]
      have core_arithmetic_prop_lem_2620 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * tensor_liouville_eq_lem D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' matrix_linear_eq_lem_662 hT
        · rw [map_mul]; exact mul_le_mul' matrix_linear_eq_lem_8308 h_step_hyp_98
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * tensor_liouville_eq_lem D w c) :=
            mul_le_mul' (mul_le_mul' h_step_hyp_21354 le_rfl) (le_trans core_arithmetic_prop_lem_2620
              (mul_le_mul' (mul_le_mul' core_arithmetic_exists_lem_718 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have core_arithmetic_eq_lem_7230 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * tensor_liouville_eq_lem D w c) := by
      rw [h_step_hyp_16024]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_prod_mem_hyp_4
    rw [map_mul, map_pow] at core_arithmetic_eq_lem_7230
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp core_arithmetic_eq_lem_7230
  have hbound := artin_galois_prop_lem_88 D w δ hap h2 h_le_hyp_11598 ((core_arithmetic_eq_lem_21646 K F w δ h2 hap).2) h A h_step_hyp_39132 hA h_step_hyp_51472
    (tensor_liouville_eq_lem D w c) hT hY
  rw [← h_step_hyp_22772, h_step_hyp_25794, one_mul] at hbound
  exact hbound

lemma artin_galois_le_lem_1970 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : norm_le_lem w a ≠ 0) (q : Fin 3 × Bool) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (complex_analytic_eq_lem_4 a ζ q)) (tensor_liouville_eq_lem D w a) := by
  obtain ⟨i, s⟩ := q
  have h_step_hyp_57970 : matrix_linear_ne_zero_lem_760 D w δ (complex_analytic_eq_lem_4 a ζ (i, s)) = matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ i a) := by
    cases s
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, Bool.false_eq_true, ite_false]
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, ite_true]
      exact artin_galois_eq_lem_10096 w δ _
  rw [h_step_hyp_57970]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, artin_galois_eq_lem_5174 D w δ a ζ]
    exact le_max_left _ _
  · exact artin_galois_le_lem_40 D w δ a ζ h2 hap hζ hD (artin_galois_le_lem_1770 K F w δ ζ core_arithmetic_eq_lem_21646 h2 hap hζ) hn

lemma artin_galois_le_lem_2264 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D c) (hr : CombinatoricsGraphNs72 D w δ c)
    (hem : ¬ IsCoreArithmeticEqPred w c < 1) :
    w (coreArithmeticDef_576 D δ c) ^ 2 ≤ max (max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c)) (tensor_liouville_eq_lem D w c ^ 4) := by
  have log_height_finrank_log_le_lem_8 := artin_galois_eq_lem_7414 D w δ c hs hr hem
  have h_integral_hyp_2 := hr
  unfold CombinatoricsGraphNs72 at h_integral_hyp_2
  rw [if_neg hem] at h_integral_hyp_2
  obtain ⟨_, hnb, _, hjm⟩ := h_integral_hyp_2
  have hmn : mvpolyPolySumDef_62 D w δ c 2 < tensor_liouville_eq_lem D w c := lt_of_le_of_lt (artin_galois_le_lem_518 w δ c 2) hjm
  have hE := artin_galois_le_lem_1974 K F D w δ c core_arithmetic_eq_lem_21646 h2 hap hs log_height_finrank_log_le_lem_8 hnb hmn
  calc w (coreArithmeticDef_576 D δ c) ^ 2 ≤ (tensor_liouville_eq_lem D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = tensor_liouville_eq_lem D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end ArtinGaloisNs262


theorem artin_galois_prop_lem_840 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_tot_deg_le_hyp_34 : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hn : ¬ absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with h_step_hyp_53444
  have hs : CoreArithmeticOneNs D c := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := artin_galois_ne_zero_lem_90 _ _ hs.ne
  have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c :=
    ((h_card_hyp_78 K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ ha q).2 h_step_hyp_33862).1
  have h_step_hyp_8340 : IsCoreArithmeticEqPred (S.w d) c = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp h_tot_deg_le_hyp_34)
  have h_step_hyp_53118 := h_step_hyp_33862
  unfold CombinatoricsGraphNs72 at h_step_hyp_53118
  rw [if_neg h_tot_deg_le_hyp_34] at h_step_hyp_53118
  obtain ⟨h_step_hyp_62888, h_step_hyp_10670, h_eq_hyp_9094, h_step_hyp_21318⟩ := h_step_hyp_53118
  have h_step_hyp_4904 : ¬ ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have h_step_hyp_36742 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 := artin_galois_iff_lem_212 (by
      rw [artin_galois_eq_lem_4772 _ _ H, map_one]; simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 hq')
    exact absurd (artin_galois_le_lem_2592 (S.w d) a _ hζ h_dvd_hyp_98 (artin_galois_ne_zero_lem_90 _ a ha.ne) q q' hs h_step_hyp_8340 h_step_hyp_62888 h_step_hyp_36742)
      (not_le.mpr h_eq_hyp_9094)
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := by
    refine le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp fun h => ?_)
    have := abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 h
    rw [← artin_galois_eq_lem_4772 _ _ H, h_step_hyp_8340] at this; exact lt_irrefl _ this
  have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := abs_lt_lem_28 artin_galois_eq_lem_2282 (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 _) h
    have h3 := tensor_liouville_le_lem_58 h_step_hyp_10670.le
    rw [artin_galois_eq_lem_10518 _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    have matrix_linear_eq_lem_662 : (4 : F) = 2 * 2 := by norm_num
    rw [matrix_linear_eq_lem_662, map_mul]; exact mul_le_one' h2.le h2.le
  have h_eq_hyp_6838 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 4 := by
    unfold coreArithmeticDef
    rw [h_ne_zero_hyp_1982, h_ne_zero_hyp_598]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := artin_galois_eq_lem_1098 (D := D) S.polynomial_rings_lt_lem_158 a _ hζ hD q
  have h_step_hyp_30296 : L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
    have e1 := ArtinGaloisNs262.artin_galois_le_lem_1970 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ core_arithmetic_eq_lem_21646 h2 S.matrix_linear_eq_lem_1908 hζ hD hnA q
    have e2 := artin_galois_le_lem_3108 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' c hnc
    have matrix_linear_eq_lem_9940 : L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) c) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) := by
      rw [← artin_galois_eq_lem_3030 _ _ H, ← artin_galois_eq_lem_3538 _ _ H]; exact tensor_liouville_le_lem_58 h_step_hyp_21318.le
    rw [hep] at e2 matrix_linear_eq_lem_9940
    have h_eq_hyp_8048 : S.polynomial_rings_lt_lem_158 8 ≤ 1 := (artin_galois_lt_lem_110 _ h2).le
    refine le_trans (tensor_liouville_le_lem_58 e1) ?_
    rw [artin_galois_eq_lem_2538]; refine max_le ?_ le_rfl
    refine le_trans (tensor_liouville_le_lem_58 e2) ?_
    rw [artin_galois_eq_lem_2538]; exact max_le matrix_linear_eq_lem_9940 (tensor_liouville_le_lem_58 (mul_le_of_le_one_left zero_le h_eq_hyp_8048))
  have val_fld_6084 := ArtinGaloisNs262.artin_galois_le_lem_2264 K F D (S.w d) (S.δ d) c core_arithmetic_eq_lem_21646 h_step_hyp_43548 (S.ap d) hs h_step_hyp_33862 h_tot_deg_le_hyp_34
  have val_fld_2596 : L (tensor_liouville_eq_lem D (S.w d) c ^ 4) = L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 := by
    rw [map_pow, artin_galois_eq_lem_3538 _ _ H, hep]
  have hB : L (coreArithmeticDef D (S.w d) c) = L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 := by
    rw [artin_galois_eq_lem_988 _ _ H, h_eq_hyp_6838, map_pow, hep]
  have hA : L ((polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 := by
    have e := tensor_liouville_le_lem_58 h_eq_hyp_9094.le
    rw [artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, hep] at e
    rw [map_pow, map_mul, artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, hep]
    calc (L (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c) * L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)) ^ 2 ≤ (L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) * L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (coreArithmeticDef_576 D (S.δ d) c) ^ 2) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 4 := by
    refine le_trans (tensor_liouville_le_lem_58 val_fld_6084) ?_
    rw [artin_galois_eq_lem_2538, artin_galois_eq_lem_2538, hB, val_fld_2596]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold IsCoreArithmeticExistsPred278
  rw [dif_neg h_step_hyp_14068, dif_neg h_step_hyp_4904]
  apply abs_eq_lem_858
  rw [map_pow, artin_galois_eq_lem_2538, max_eq_left h_step_hyp_30296]
  unfold IsCoreArithmeticLtPred20
  rw [if_pos (by rw [h_step_hyp_8340, one_pow]; exact h_step_hyp_10670), artin_galois_eq_lem_2538, artin_galois_eq_lem_2538, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma artin_galois_eq_zero_lem_78 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma artin_galois_le_lem_3432 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma artin_galois_le_lem_566 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, artin_galois_eq_zero_lem_78 w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (artin_galois_le_lem_3432 w δ hap))
  rw [Valuation.map_neg]; exact h

lemma artin_galois_le_lem_26 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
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
    exact mul_le_mul' (artin_galois_le_lem_566 w δ hap) (le_max_right _ _)

lemma artin_galois_le_lem_104 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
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

lemma artin_galois_le_lem_1680 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_le_hyp_11598 : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := artin_galois_le_lem_104 w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, artin_galois_eq_lem_706 w ζ hζ, one_pow, mul_one] at hp
  have h_dvd_hyp_98 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (artin_galois_le_lem_566 w δ hap) hp)
  rw [map_mul, map_mul, map_pow, artin_galois_eq_lem_706 w ζ hζ, one_pow, mul_one, artin_galois_ne_zero_lem_80] at h_dvd_hyp_98
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := h_dvd_hyp_98
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr h_le_hyp_11598)

lemma artin_galois_le_lem_3350 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (u v : F) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u core_arithmetic_eq_lem_15176] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr core_arithmetic_eq_lem_15176))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma artin_galois_le_lem_286 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : norm_le_lem w c ≠ 0) (hu : ∀ i, w (c i) = norm_le_lem w c)
    (i j k : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D c i j / c k ^ 2) ≤ tensor_liouville_eq_lem D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact artin_galois_le_lem_3524 w c hN i j

lemma artin_galois_le_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 ≤ 1) (h_le_hyp_11598 : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hu : ∀ i, w (c i) = norm_le_lem w c) :
    w (coreArithmeticDef_576 D δ c) ≤ tensor_liouville_eq_lem D w c * max (mvpolyPolySumDef_62 D w δ c 2) (tensor_liouville_eq_lem D w c) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hN : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c coeff_ne_zero_of_val_lem
  have hbe : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have two : (2 : F) ≠ 0 := fun h => h_le_hyp_11598 (by rw [h, map_zero])
  have hG : artinGaloisDef_44 c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [artinGaloisDef_44]; field_simp
  have h_step_hyp_13630 : D (c 1 / c 3) = mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]; field_simp
  have h_coeff_ne_zero_hyp_14 : D (c 0 / c 3) = mvpoly_poly_coeff_ne_zero_lem D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]; field_simp
  have h_le_hyp_8456 : D (artinGaloisDef_44 c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : coreArithmeticDef_576 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (artinGaloisDef_44 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (artinGaloisDef_44 c / c 3 ^ 8)) := by
    unfold coreArithmeticDef_576 symbol
    generalize δ (artinGaloisDef_44 c / c 3 ^ 8) = derivSumDef_2
    generalize D (artinGaloisDef_44 c / c 3 ^ 8) = IsFinrankExistsPred132
    generalize δ (c 1 / c 3) = matrix_exists_lem_224
    generalize D (c 1 / c 3) = CoreArithmeticNs834
    field_simp
    try ring
  have core_arithmetic_eq_lem_9530 : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have wittSubspaceDef_1018 : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have val_fld_2826 : w (δ (artinGaloisDef_44 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := artin_galois_le_lem_104 w δ hap (c 0 / c 3) 7
    have p2 := artin_galois_le_lem_104 w δ hap (c 1 / c 3) 7
    have s := artin_galois_le_lem_26 w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, core_arithmetic_eq_lem_9530, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, wittSubspaceDef_1018, one_pow, mul_one] at p2
    rw [map_pow, map_pow, core_arithmetic_eq_lem_9530, wittSubspaceDef_1018, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have val_fld_1674 := artin_galois_le_lem_3350 w δ hap (c 0) (c 3) h3
  have val_fld_2138 := artin_galois_le_lem_3350 w δ hap (c 1) (c 3) h3
  rw [core_arithmetic_eq_lem_9530, mul_one] at val_fld_1674
  rw [wittSubspaceDef_1018, mul_one] at val_fld_2138
  have hQ : δ (artinGaloisDef_44 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (artinGaloisDef_44 c / c 3 ^ 8) =
      (δ (artinGaloisDef_44 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (mvpoly_poly_coeff_ne_zero_lem D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * polynomial_rings_eq_lem D δ c 2 / c 3 ^ 3 := by
    rw [h_le_hyp_8456, h_coeff_ne_zero_hyp_14, h_step_hyp_13630]
    unfold polynomial_rings_eq_lem
    rw [artin_galois_eq_lem_1460]
    simp only [Function.comp, mvpoly_poly_coeff_ne_zero_lem]
    generalize δ (artinGaloisDef_44 c / c 3 ^ 8) = derivSumDef_2
    generalize δ (c 0 / c 3) = derivDef_58
    generalize δ (c 1 / c 3) = matrix_exists_lem_224
    field_simp
    ring
  have h_eq_hyp_7788 := artin_galois_le_lem_286 (D := D) w c hN hu 3 1 3
  have h_eq_hyp_6884 := artin_galois_le_lem_286 (D := D) w c hN hu 3 0 3
  have h_dvd_hyp_98 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (mvpolyPolySumDef_62 D w δ c 2) (tensor_liouville_eq_lem D w c) with hM
  have h_le_hyp_8564 : tensor_liouville_eq_lem D w c ≤ M := le_max_right _ _
  have hQb : w (δ (artinGaloisDef_44 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (artinGaloisDef_44 c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' val_fld_2826 (le_trans h_eq_hyp_7788 h_le_hyp_8564)
    · rw [map_mul, map_mul, map_pow, core_arithmetic_eq_lem_9530, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le h_dvd_hyp_98) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' val_fld_1674 (le_trans h_eq_hyp_7788 h_le_hyp_8564)
      · rw [map_mul]; exact mul_le_mul' val_fld_2138 (le_trans h_eq_hyp_6884 h_le_hyp_8564)
    · rw [map_div₀, map_mul, map_mul, map_pow, core_arithmetic_eq_lem_9530, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have val_fld_4140 : w (lam D c) ≤ tensor_liouville_eq_lem D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact artin_galois_le_lem_3524 w c hN 3 1
  have hq : w (δ (artinGaloisDef_44 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (artinGaloisDef_44 c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr h_le_hyp_11598), mul_comm M]; exact hQb
  exact mul_le_mul' val_fld_4140 hq

lemma artin_galois_eq_lem_2816 {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma artin_galois_eq_lem_5668 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (h_step_hyp_24056 : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D b i j = t i * t j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, h_step_hyp_24056, smul_eq_mul, mul_zero, add_zero]
  ring

lemma artin_galois_eq_lem_10070 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (h_step_hyp_24056 : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : norm_le_lem w b = norm_le_lem w a) : tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a := by
  have hw : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := by
    intro i j
    rw [artin_galois_eq_lem_5668 a b t π h_step_hyp_24056 hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) = w (mvpoly_poly_coeff_ne_zero_lem D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma artin_galois_exists_lem_394 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, lin_indep_exists_lem ζ i a j = t j * a (π j) := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [lin_indep_exists_lem]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [lin_indep_exists_lem]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [lin_indep_exists_lem, hD, h1]

lemma artin_galois_eq_lem_590 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  have hf : tensor_liouville_eq_lem D w (lin_indep_exists_lem ζ q.1 a) = tensor_liouville_eq_lem D w a := by
    obtain ⟨t, π, hπ, h_step_hyp_24056, hwt, hb⟩ := artin_galois_exists_lem_394 D w ζ hζ hD a q.1
    refine artin_galois_eq_lem_10070 w a _ t π hπ h_step_hyp_24056 hwt hb ?_
    have := artin_galois_eq_lem_6098 w a ζ hζ (q.1, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using hf
  · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, ite_true]; rw [artin_galois_eq_lem_3250]; exact hf

lemma artin_galois_eq_lem_1300 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a (fun j => e j + f j) k = mvpolyPolyMvpolyDef D a e k + mvpolyPolyMvpolyDef D a f k := by
  rw [artin_galois_eq_lem_662, artin_galois_eq_lem_662, artin_galois_eq_lem_662]; ring

lemma artin_galois_le_lem_1538 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h_dvd_hyp_98 : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [artin_galois_ne_zero_lem_80, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le h_dvd_hyp_98
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma artin_galois_le_lem_3128 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : norm_le_lem w b ≠ 0)
    (hnA : norm_le_lem w b = norm_le_lem w a) (hep : tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a)
    (artin_galois_exists_of_submodule_matrix_lem : w (mvpolyPolyMvpolyDef D b e' k) = w (mvpolyPolyMvpolyDef D a (δ ∘ a) k'))
    (h_sum_hyp_8 : ∀ j, w (4 * (δ (b j) - e' j)) ≤ norm_le_lem w b) :
    mvpolyPolySumDef_62 D w δ a k' ≤ max (mvpolyPolySumDef_62 D w δ b k) (tensor_liouville_eq_lem D w a) := by
  have e1 : polynomial_rings_eq_lem D δ b k = 4 * mvpolyPolyMvpolyDef D b e' k + 4 * mvpolyPolyMvpolyDef D b (fun j => δ (b j) - e' j) k := by
    unfold polynomial_rings_eq_lem
    rw [← mul_add, ← artin_galois_eq_lem_1300]
    congr 2
    funext j
    simp
  have hb : w (4 * mvpolyPolyMvpolyDef D b (fun j => δ (b j) - e' j) k) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
    rw [artin_galois_eq_lem_662]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * mvpoly_poly_coeff_ne_zero_lem D b j l) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ norm_le_lem w b * (tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2) := mul_le_mul' (h_sum_hyp_8 i) (artin_galois_le_lem_3524 w b hN j l)
        _ = tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (polynomial_rings_eq_lem D δ a k') ≤ max (w (polynomial_rings_eq_lem D δ b k)) (tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3) := by
    have e2 : polynomial_rings_eq_lem D δ a k' = 4 * (mvpolyPolyMvpolyDef D a (δ ∘ a) k') := rfl
    have matrix_linear_eq_lem_9940 : w (polynomial_rings_eq_lem D δ a k') = w (polynomial_rings_eq_lem D δ b k - 4 * mvpolyPolyMvpolyDef D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, artin_galois_exists_of_submodule_matrix_lem]
    rw [matrix_linear_eq_lem_9940]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold mvpolyPolySumDef_62
  rw [← hnA, ← hep]
  exact abs_le_lem_518 (pow_ne_zero _ hN) ha

lemma artin_galois_prop_lem_634 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h_dvd_hyp_98 : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (h_le_hyp_8222 : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : norm_le_lem w b ≠ 0) (hnA : norm_le_lem w b = norm_le_lem w a)
    (hep : tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ k, w (mvpolyPolyMvpolyDef D b (fun j => t j * δ (a (π j))) (π k)) = w (mvpolyPolyMvpolyDef D a (δ ∘ a) k)) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ b) (tensor_liouville_eq_lem D w a) := by
  refine Finset.sup_le fun k _ => le_trans (artin_galois_le_lem_3128 w δ a b _ (π k) k hN hnA hep
    (artin_galois_exists_of_submodule_matrix_lem k) ?_) (max_le_max (artin_galois_le_lem_518 w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (artin_galois_le_lem_1538 w δ hap h_dvd_hyp_98 (t j) (a (π j)) (hwt j) (h_le_hyp_8222 j)) ?_
  rw [hnA]; exact artin_galois_le_lem_954 w a _

lemma artin_galois_le_lem_2404 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 ≤ 1) (h_le_hyp_11598 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : norm_le_lem w a ≠ 0)
    (q : Fin 3 × Bool) : matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (complex_analytic_eq_lem_4 a ζ q)) (tensor_liouville_eq_lem D w a) := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have h_dvd_hyp_98 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (artin_galois_le_lem_3432 w δ hap) _) (by rw [← artin_galois_ne_zero_lem_80]; exact h_dvd_hyp_98)
  have h_eq_hyp_1382 := artin_galois_le_lem_1680 w δ hap ζ hζ h_le_hyp_11598
  obtain ⟨i, s⟩ := q
  have hnA : norm_le_lem w (lin_indep_exists_lem ζ i a) = norm_le_lem w a := by
    have := artin_galois_eq_lem_6098 w a ζ hζ (i, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  have hep : tensor_liouville_eq_lem D w (lin_indep_exists_lem ζ i a) = tensor_liouville_eq_lem D w a := by
    have := artin_galois_eq_lem_590 (D := D) w a ζ hζ hD (i, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  have hN' : norm_le_lem w (lin_indep_exists_lem ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ i a)) (tensor_liouville_eq_lem D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine artin_galois_prop_lem_634 w δ hap h_dvd_hyp_98 a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [lin_indep_exists_lem]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply artin_galois_eq_lem_2816 w _ _ (1) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (-1) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
    · refine artin_galois_prop_lem_634 w δ hap h_dvd_hyp_98 a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [lin_indep_exists_lem]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply artin_galois_eq_lem_2816 w _ _ (1) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (-1) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (ζ) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (-ζ) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (ζ ^ 2) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
        | (apply artin_galois_eq_lem_2816 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, lin_indep_exists_lem, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using hf
  · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, ite_true]; rw [artin_galois_eq_lem_10096]; exact hf

lemma abs_ne_zero_lem_52 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (abs_lt_lem_28 hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (abs_lt_lem_28 hy hx h1))

lemma artin_galois_eq_lem_4356 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : norm_le_lem w b ≠ 0) (he : IsCoreArithmeticEqPred w b = 1) (hn : absDef w b < 1) :
    w (b 0) = norm_le_lem w b ∧ w (b 1) = norm_le_lem w b := by
  unfold IsCoreArithmeticEqPred at he
  unfold absDef artinGaloisDef_44 at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have h_dvd_hyp_98 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have h_dvd_hyp_98 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem artin_galois_prop_lem_194 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_tot_deg_le_hyp_34 : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hn : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (ht : ¬ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_1590 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) =
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) :=
    ((h_card_hyp_78 K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ ha q).2 h_step_hyp_33862).1
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with h_step_hyp_53444
  have h_tot_deg_le_hyp_6 := artin_galois_ne_zero_lem_90 (S.w d) c hs.ne
  have h_step_hyp_53118 := h_step_hyp_33862
  unfold CombinatoricsGraphNs72 at h_step_hyp_53118
  rw [if_neg h_tot_deg_le_hyp_34] at h_step_hyp_53118
  obtain ⟨abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ := h_step_hyp_53118
  have e1 : IsCoreArithmeticEqPred (S.w d) c = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp h_tot_deg_le_hyp_34)
  have u1 := artin_galois_eq_lem_4356 (S.w d) c h_tot_deg_le_hyp_6 e1 r1
  have core_arithmetic_eq_lem_20322 := artin_galois_eq_lem_4356 (S.w d) (core_arithmetic_prop_lem_170 c) (by rw [artin_galois_eq_lem_1660]; exact h_tot_deg_le_hyp_6) abelianHeightsDef_526
    (by rw [artin_galois_eq_lem_5840 _ _ hs.eq]; exact r1)
  rw [artin_galois_eq_lem_1660] at core_arithmetic_eq_lem_20322
  have hud : ∀ i, S.w d (c i) = norm_le_lem (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact core_arithmetic_eq_lem_20322.1
    · exact core_arithmetic_eq_lem_20322.2
  have hu0 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := fun i =>
    abs_ne_zero_lem_52 (IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_1430 _ IsConvexMeasureExistsPred82 c) (by rw [← H, hud, artin_galois_eq_lem_10550 _ _ H])
  have hua : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨t, π, hπ, h_step_hyp_24056, hwt, hb⟩ := artin_galois_exists_lem_394 D S.polynomial_rings_lt_lem_158 _ hζ hD a q.1
    have hf : ∀ j, S.polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) q.1 a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
      rw [← artin_galois_eq_lem_6098 S.polynomial_rings_lt_lem_158 a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [h_step_hyp_53444, complex_analytic_eq_lem_4, fourCycleEndpoints, ite_true, artin_galois_lt_lem_512, artin_galois_lt_lem_100] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have h_eq_hyp_7426 := artin_galois_ne_zero_lem_90 S.polynomial_rings_lt_lem_158 a ha.ne
  have h_step_hyp_4904 : ¬ ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [artin_galois_iff_lem_430 S.polynomial_rings_lt_lem_158 a _ hζ h_eq_hyp_7426] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278
    rw [dif_neg h_step_hyp_14068, dif_neg h_step_hyp_4904]
  have h_lt_hyp_1142 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := artin_galois_eq_lem_590 S.polynomial_rings_lt_lem_158 a _ hζ hD q
  have h_step_hyp_57420 : tensor_liouville_eq_lem D (S.w d) c = tensor_liouville_eq_lem D (S.w d) a := artin_galois_eq_lem_590 (S.w d) a _ hζ hD q
  have h_step_hyp_14514 : L (tensor_liouville_eq_lem D (S.w d) c) = L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by rw [artin_galois_eq_lem_3538 _ _ H, h_lt_hyp_1142]
  have h_step_hyp_29304 : L (polynomial_rings_eq_lem_2 D (S.w d) c) = L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
    apply le_antisymm
    · rw [← h_step_hyp_14514]; exact tensor_liouville_le_lem_58 r2.le
    · rw [artin_galois_eq_lem_8082 _ _ H, ← h_lt_hyp_1142]; exact tensor_liouville_le_lem_58 (not_lt.mp ht)
  have h_lt_hyp_170 : matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a ≤ tensor_liouville_eq_lem D (S.w d) a := by
    refine le_trans (artin_galois_le_lem_2404 (S.w d) (S.δ d) (S.ap d) h_step_hyp_43548.le h_ne_zero_hyp_1590 a _ hζ hD
      (artin_galois_ne_zero_lem_90 _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← h_step_hyp_57420]; exact matrix_linear_le_lem_238.le
  have h_step_hyp_6484 : L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ≤ L (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
    have e := artin_galois_le_lem_3108 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' a h_eq_hyp_7426
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 ≤ 1 := (artin_galois_lt_lem_110 S.polynomial_rings_lt_lem_158 h2).le
    refine le_trans (tensor_liouville_le_lem_58 e) ?_
    rw [artin_galois_eq_lem_2538]
    refine max_le ?_ (tensor_liouville_le_lem_58 (mul_le_of_le_one_left zero_le h_dvd_hyp_98))
    rw [← artin_galois_eq_lem_3030 _ _ H, ← artin_galois_eq_lem_3538 _ _ H]
    exact tensor_liouville_le_lem_58 h_lt_hyp_170
  have h_step_hyp_13406 : S.w d (coreArithmeticDef_576 D (S.δ d) c) ≤ tensor_liouville_eq_lem D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c := by
    refine le_trans (artin_galois_le_lem_306 (S.w d) (S.δ d) (S.ap d) h_step_hyp_43548.le h_ne_zero_hyp_1590 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (artin_galois_le_lem_518 _ _ _ 2) matrix_linear_le_lem_238.le) le_rfl) _
  have hzu : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ tensor_liouville_eq_lem D (S.w d) c ^ 4 := by
    have matrix_linear_eq_lem_662 : tensor_liouville_eq_lem D (S.w d) c ^ 4 = (tensor_liouville_eq_lem D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold IsCoreArithmeticLtPred20
    refine max_le (max_le ?_ ?_) ?_
    · rw [matrix_linear_eq_lem_662]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold coreArithmeticDef
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (absDef (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc absDef (S.w d) c ^ 2 = absDef (S.w d) c * absDef (S.w d) c := sq _
          _ ≤ absDef (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = absDef (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [matrix_linear_eq_lem_662]; exact pow_le_pow_left₀ zero_le h_step_hyp_13406 2
      · exact zero_le
  have h_log_height_finrank_le_hyp : (polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply abs_eq_lem_858
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (tensor_liouville_le_lem_58 hzu) ?_
    rw [map_pow, map_pow, h_step_hyp_14514, artin_galois_eq_lem_2538, max_eq_left h_step_hyp_6484]
  · refine le_trans ?_ (tensor_liouville_le_lem_58 h_log_height_finrank_le_hyp)
    rw [map_pow, map_pow, artin_galois_eq_lem_2538, max_eq_left h_step_hyp_6484, map_mul, h_step_hyp_29304, h_step_hyp_14514, ← sq, ← pow_mul]

theorem artin_galois_prop_lem_2944 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : ConvexMeasureNs14 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : ConvexMeasureNs14 2 w δ' := by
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

theorem artin_galois_eq_lem_5382 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold mvpoly_poly_coeff_ne_zero_lem; field_simp [hc i, hc j]

theorem artin_galois_eq_lem_7108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c)
    (ht : polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c) : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
  set N := norm_le_lem w c with h_step_hyp_57466
  have hN : N ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := tensor_liouville_eq_lem D w c with hE
  have h_step_hyp_4904 : 0 < E := zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [artin_galois_eq_lem_5382 D c hs.ne i j, map_mul, map_mul, core_arithmetic_eq_lem_7230 i, core_arithmetic_eq_lem_7230 j, sq]
  have small : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← matrix_linear_eq_lem_8968, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ i j, w (x j - x i) < E → w (mvpoly_poly_coeff_ne_zero_lem D c i j) < E * N ^ 2 := by
    intro i j h
    rw [matrix_linear_eq_lem_8968, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold polynomial_rings_eq_lem_2 at this
    rwa [div_lt_iff₀ hN2] at this
  have matrix_linear_le_lem_662 := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (artin_galois_le_lem_3524 w c hN 1 3) ?_
  by_contra h_eq_hyp_2564
  rw [not_le] at h_eq_hyp_2564
  have h13 := small 1 3 h_eq_hyp_2564
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact matrix_linear_le_lem_662) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact h_step_hyp_4904
  have h_step_hyp_2242 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) < E * N ^ 2 := by
    intro i j
    apply matrix_linear_mem_of_mvpoly_poly_lem_134
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have h_le_hyp_11748 : E * N ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2) := by
    rw [hE]; unfold tensor_liouville_eq_lem; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (h_le_hyp_11748 ▸ h_step_hyp_2242 p.1 p.2)

theorem artin_galois_eq_lem_6490 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) : artinGaloisDef_44 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold artinGaloisDef_44
  field_simp
  linear_combination hs.eq

theorem artin_galois_lt_lem_694 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem artin_galois_lt_lem_116 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (h_dvd_hyp_98 : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have witt_subspace_eq_lem_3180 : w (B ^ 4 - 1) < 1 := artin_galois_lt_lem_694 w h2 _ (witt_subspace_le_of_fin_place_ideal_lem_2 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact h_dvd_hyp_98)
  have s2 : w (B ^ 2 - 1) < 1 := artin_galois_lt_lem_694 w h2 _ (witt_subspace_le_of_fin_place_ideal_lem_2 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact witt_subspace_eq_lem_3180)
  have s1 : w (B - 1) < 1 := artin_galois_lt_lem_694 w h2 _ (by simpa using witt_subspace_le_of_fin_place_ideal_lem_2 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, witt_subspace_eq_lem_3180⟩

theorem artin_galois_eq_lem_9120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← artin_galois_eq_lem_6490 D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold artinGaloisDef_44; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with h_step_hyp_16512
  set h := c 1 / c 3 with h_nat_deg_le_hyp_12
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_nat_deg_le_hyp_12]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have h_eq_hyp_986 : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have val_fld_4140 : lam D c = D h / h := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : artinGaloisDef_44 c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← artin_galois_eq_lem_6490 D c hs]; field_simp
  unfold coreArithmeticDef_576
  rw [artin_galois_eq_lem_6490 D c hs, ← h_step_hyp_16512, ← h_nat_deg_le_hyp_12, val_fld_4140, hbe, hc1]
  unfold symbol
  rw [h_eq_hyp_986]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = polynomialRingsDef_188
  generalize δ B = h_le_hyp_2858
  generalize D h = contDerivSumDef
  generalize D B = sumDef_148
  field_simp
  ring

theorem artin_galois_eq_lem_9802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ c 0 = 4 * (δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + δ (c 3) * mvpoly_poly_coeff_ne_zero_lem D c 1 2) ∧
    polynomial_rings_eq_lem D δ c 1 = 4 * (δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 + δ (c 3) * mvpoly_poly_coeff_ne_zero_lem D c 0 2) ∧
    polynomial_rings_eq_lem D δ c 2 = 4 * (δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 + δ (c 3) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) ∧
    polynomial_rings_eq_lem D δ c 3 = 4 * (δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 - δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 + δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold polynomial_rings_eq_lem; rw [artin_galois_eq_lem_662]; rfl)

theorem artin_galois_eq_lem_1720 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = polynomial_rings_eq_lem D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with h_step_hyp_16512
  set h := c 1 / c 3 with h_nat_deg_le_hyp_12
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_nat_deg_le_hyp_12]; field_simp
  have norm_le_lem_26 : c 2 = B * c 3 := by rw [h_step_hyp_16512]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have val_fld_5152 : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [norm_le_lem_26, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(artin_galois_eq_lem_9802 D δ c).1]
  unfold mvpoly_poly_coeff_ne_zero_lem
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = matrix_linear_eq_lem_9940 at *
  generalize δ h = polynomialRingsDef_188
  generalize δ B = h_le_hyp_2858
  rw [hD1, val_fld_5152]
  clear_value B h
  rw [hc1, norm_le_lem_26]
  generalize D h = contDerivSumDef
  generalize D B = sumDef_148
  generalize D (c 3) = MatrixLinearNs238
  field_simp
  ring

theorem artin_galois_eq_lem_1700 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * polynomial_rings_eq_lem D δ c 1 - c 1 ^ 7 * polynomial_rings_eq_lem D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
  rw [(artin_galois_eq_lem_9802 D δ c).1, (artin_galois_eq_lem_9802 D δ c).2.1]
  unfold mvpoly_poly_coeff_ne_zero_lem
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem artin_galois_eq_lem_5942 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 + c 2 ^ 7 * polynomial_rings_eq_lem D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
  rw [(artin_galois_eq_lem_9802 D δ c).1, (artin_galois_eq_lem_9802 D δ c).2.2.1]
  unfold mvpoly_poly_coeff_ne_zero_lem
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem artin_galois_eq_lem_4322 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * polynomial_rings_eq_lem D δ c 3 + c 3 ^ 7 * polynomial_rings_eq_lem D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        mvpoly_poly_coeff_ne_zero_lem D c 1 2 := by
  rw [(artin_galois_eq_lem_9802 D δ c).1, (artin_galois_eq_lem_9802 D δ c).2.2.2]
  unfold mvpoly_poly_coeff_ne_zero_lem
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem artin_galois_eq_lem_5604 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = mvpoly_poly_coeff_ne_zero_lem D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold mvpoly_poly_coeff_ne_zero_lem
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem artin_galois_prop_lem_844 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < norm_le_lem w c ^ 8)
    (hj1 : matrix_linear_ne_zero_lem_760 D w δ c ≤ tensor_liouville_eq_lem D w c) (hj2 : tensor_liouville_eq_lem D w c ≤ matrix_linear_ne_zero_lem_760 D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (polynomial_rings_eq_lem D δ c 0) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
  set N := norm_le_lem w c with h_tot_deg_le_hyp_6
  have hN : N ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have prop_fld_854 : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have val_fld_5110 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := tensor_liouville_eq_lem D w c with h_tot_deg_le_hyp_34
  have hE : 0 < E := zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 w c hs)
  have h_le_hyp_8370 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with h_step_hyp_17474
  have matrix_linear_mem_lem_1976 : w (polynomial_rings_eq_lem D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (artin_galois_le_lem_518 w δ c 0) hj1
    unfold mvpolyPolySumDef_62 at this
    rwa [div_le_iff₀ prop_fld_854] at this
  refine le_antisymm matrix_linear_mem_lem_1976 ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * polynomial_rings_eq_lem D δ c m + s * polynomial_rings_eq_lem D δ c 0 = σ * mvpoly_poly_coeff_ne_zero_lem D c i j → mvpolyPolySumDef_62 D w δ c m < E := by
    intro m s i j h_step_hyp_45920 e
    have h0 : w (c 0 ^ 7 * polynomial_rings_eq_lem D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * polynomial_rings_eq_lem D δ c m = σ * mvpoly_poly_coeff_ne_zero_lem D c i j - s * polynomial_rings_eq_lem D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (artin_galois_le_lem_3524 w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ h_le_hyp_8370
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, h_step_hyp_45920]; exact mul_lt_mul_of_pos_left hlt val_fld_5110
    rw [map_mul, map_pow, core_arithmetic_eq_lem_7230 0] at h0
    unfold mvpolyPolySumDef_62
    rw [div_lt_iff₀ prop_fld_854]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, core_arithmetic_eq_lem_7230 1])
    (by rw [← artin_galois_eq_lem_1700 D δ c hX hY]; ring)
  have log_sum_prod_exists_lem := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, core_arithmetic_eq_lem_7230 2]) (artin_galois_eq_lem_5942 D δ c hX hY)
  have abelian_heights_eq_lem_2914 := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, core_arithmetic_eq_lem_7230 3]) (artin_galois_eq_lem_4322 D δ c hX hY)
  have m0 : mvpolyPolySumDef_62 D w δ c 0 < E := by
    unfold mvpolyPolySumDef_62; rw [div_lt_iff₀ prop_fld_854]; exact hlt
  have : matrix_linear_ne_zero_lem_760 D w δ c < E := by
    unfold matrix_linear_ne_zero_lem_760
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact log_sum_prod_exists_lem
    · exact abelian_heights_eq_lem_2914
  exact absurd hj2 (not_le.mpr this)

theorem artin_galois_eq_lem_2852 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D c)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (c i) = norm_le_lem w c) (hnb : absDef w c < 1) (ht : polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c)
    (hj1 : matrix_linear_ne_zero_lem_760 D w δ c ≤ tensor_liouville_eq_lem D w c) (hj2 : tensor_liouville_eq_lem D w c ≤ matrix_linear_ne_zero_lem_760 D w δ c) :
    w (coreArithmeticDef_576 D δ c) = tensor_liouville_eq_lem D w c ^ 2 := by
  obtain ⟨ArtinGaloisNs1956, ArtinGaloisNs2232⟩ := core_arithmetic_eq_lem_21646 K F w δ h2 hap
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_ne_zero_hyp_760 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := norm_le_lem w c with h_tot_deg_le_hyp_6
  have hN : N ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have h_lt_hyp_628 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := tensor_liouville_eq_lem D w c with h_tot_deg_le_hyp_34
  have hE : 0 < E := zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have h_mem_hyp_2510 : w (c 2 / c 3) = 1 := by rw [map_div₀, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self hN]
  have h_weighted_homog_hyp_4 : w (c 1 / c 3) = 1 := by rw [map_div₀, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self hN]
  have h_step_hyp_54350 : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← artin_galois_eq_lem_6490 D c hs, map_div₀, map_pow, core_arithmetic_eq_lem_7230 3]
    exact hnb
  obtain ⟨hB1, val_fld_3474⟩ := artin_galois_lt_lem_116 w h2 _ h_mem_hyp_2510 h_step_hyp_54350
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (ArtinGaloisNs2232 _ hB1) (max_lt ?_ (max_lt h4 h_step_hyp_54350))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, h_mem_hyp_2510, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have h_eq_hyp_1426 : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have coreArithmeticDef_660 : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (h_eq_hyp_1426 0).le (h_eq_hyp_1426 1).le)) (not_lt.mp hP')
    have hb : artinGaloisDef_44 c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold artinGaloisDef_44; ring
    have h_step_hyp_60864 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [coreArithmeticDef_660, map_mul, h_eq_hyp_1426]; exact mul_lt_of_lt_one_left (h_lt_hyp_628 4) h2
    have : absDef w c = 1 := by
      unfold absDef
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ h_step_hyp_60864, coreArithmeticDef_660, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (h_eq_hyp_1426 0).le (h_eq_hyp_1426 2).le)
  have h_lt_hyp_2108 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (h_eq_hyp_1426 0).le (h_eq_hyp_1426 3).le)) (h_eq_hyp_1426 1).le))
      (h_eq_hyp_1426 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (h_lt_hyp_628 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra matrix_linear_eq_zero_lem_1192
    have matrix_linear_eq_lem_662 := le_antisymm h_lt_hyp_2108 (not_lt.mp matrix_linear_eq_zero_lem_1192)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, matrix_linear_eq_lem_662, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (h_lt_hyp_628 8) h2)
      rw [map_mul, matrix_linear_eq_lem_662, h_eq_hyp_1426, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ h_ne_zero_hyp_556]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, h_eq_hyp_1426, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (h_lt_hyp_628 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := ArtinGaloisNs1956 c hs.eq
    rw [← h_tot_deg_le_hyp_6] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (h_lt_hyp_628 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have h_le_hyp_11256 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, h_le_hyp_11256, h_le_hyp_11256, h_le_hyp_11256, h_le_hyp_11256] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h_ne_zero_hyp_760
  have hm0 := artin_galois_prop_lem_844 D w δ c hs core_arithmetic_eq_lem_7230 hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [artin_galois_eq_lem_5604 D c hs 1, map_div₀, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230,
      show mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg,
      artin_galois_eq_lem_7108 D w c hs core_arithmetic_eq_lem_7230 ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_step_hyp_62512 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [artin_galois_eq_lem_5604 D c hs 2, map_div₀, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← sq,
      div_le_iff₀ (h_lt_hyp_628 2)]
    exact artin_galois_le_lem_3524 w c hN 3 2
  have matrix_eq_zero_lem_168 : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [artin_galois_eq_lem_1720 D δ c hs]
    have h_eq_hyp_1326 : w (polynomial_rings_eq_lem D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, h_mem_hyp_2510, core_arithmetic_eq_lem_7230, one_mul] at this
    have matrix_linear_eq_lem_6442 : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, h_weighted_homog_hyp_4, core_arithmetic_eq_lem_7230, one_mul] at this
    have h_sum_hyp_8 : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have mvpoly_poly_eq_lem_1986 : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, core_arithmetic_eq_lem_7230, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have polynomial_rings_eq_lem_4406 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, core_arithmetic_eq_lem_7230]
        refine mul_le_mul' ?_ h_step_hyp_62512
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact matrix_linear_eq_lem_6442
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)) _
        _ = w 8 * E := by rw [artin_galois_ne_zero_lem_80]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (artin_galois_lt_lem_110 w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (h_eq_hyp_1326 ▸ h_sum_hyp_8), h_eq_hyp_1326]
  rw [artin_galois_eq_lem_9120 D δ c hs h_ne_zero_hyp_556]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, h_mem_hyp_2510, matrix_eq_zero_lem_168, h_weighted_homog_hyp_4, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, h_weighted_homog_hyp_4, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt val_fld_3474 hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem artin_galois_eq_lem_10222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D c i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
  unfold mvpoly_poly_coeff_ne_zero_lem
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem artin_galois_eq_lem_3142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : norm_le_lem w c = norm_le_lem w a) : tensor_liouville_eq_lem D w c = tensor_liouville_eq_lem D w a := by
  have e : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := fun i j => by
    rw [artin_galois_eq_lem_10222 D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2) = w (mvpoly_poly_coeff_ne_zero_lem D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem artin_galois_eq_lem_704 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    lin_indep_exists_lem ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [lin_indep_exists_lem]

theorem artin_galois_eq_lem_7836 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    lin_indep_exists_lem ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [lin_indep_exists_lem]

theorem artin_galois_eq_lem_3518 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hn : ∀ i, norm_le_lem w (lin_indep_exists_lem ζ i a) = norm_le_lem w a := fun i => by
    have := artin_galois_eq_lem_6098 w a ζ hζ (i, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  have hf : ∀ i, tensor_liouville_eq_lem D w (lin_indep_exists_lem ζ i a) = tensor_liouville_eq_lem D w a := by
    intro i
    fin_cases i
    · rfl
    · exact artin_galois_eq_lem_3142 D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (artin_galois_eq_lem_704 ζ a) (hn 1)
    · refine artin_galois_eq_lem_3142 D w a _ _ _ ?_ ?_ (by decide) (artin_galois_eq_lem_7836 ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, ite_true]
    rw [artin_galois_eq_lem_3250]; exact hf i

theorem artin_galois_eq_lem_9426 {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem artin_galois_le_lem_1112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 1 a) := by
  have hn : norm_le_lem w (lin_indep_exists_lem ζ 1 a) = norm_le_lem w a := by
    have := artin_galois_eq_lem_6098 w a ζ hζ (1, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = lin_indep_exists_lem ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have matrix_linear_eq_lem_12938 : c 3 = a 3 := by rw [hcd]; rfl
  have m := artin_galois_eq_lem_9802 D δ a
  have m' := artin_galois_eq_lem_9802 D δ c
  have e : ∀ k k' (s : F), w s = 1 → polynomial_rings_eq_lem D δ c k' = s * polynomial_rings_eq_lem D δ a k →
      mvpolyPolySumDef_62 D w δ a k ≤ matrix_linear_ne_zero_lem_760 D w δ c := by
    intro k k' s hs h
    have : mvpolyPolySumDef_62 D w δ a k = mvpolyPolySumDef_62 D w δ c k' := by
      unfold mvpolyPolySumDef_62; rw [artin_galois_eq_lem_9426 w _ _ s hs h, hn]
    rw [this]; exact artin_galois_le_lem_518 _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938]; ring)
  have matrix_linear_eq_lem_9940 := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact matrix_linear_eq_lem_9940

theorem artin_galois_le_lem_1788 {F : Type} [Field F] (w : Valuation F Γ) (r1 matrix_linear_le_lem_238 X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * matrix_linear_le_lem_238) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + matrix_linear_le_lem_238 * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + matrix_linear_le_lem_238 * Y) = (4 * r1) * X + (4 * matrix_linear_le_lem_238) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr IsConvexMeasureExistsPred82
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr IsConvexMeasureExistsPred82
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem artin_galois_le_lem_3646 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (h_step_hyp_11988 : w (4 * δ ζ) ≤ 1) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ 2 a)) (tensor_liouville_eq_lem D w a) := by
  have hw1 := artin_galois_eq_lem_706 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : norm_le_lem w (lin_indep_exists_lem ζ 2 a) = norm_le_lem w a := by
    have := artin_galois_eq_lem_6098 w a ζ hζ (2, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  have hep : tensor_liouville_eq_lem D w (lin_indep_exists_lem ζ 2 a) = tensor_liouville_eq_lem D w a := by
    have := artin_galois_eq_lem_3518 D w a ζ hζ hD (2, false)
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = lin_indep_exists_lem ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := norm_le_lem w a with h_tot_deg_le_hyp_6
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold mvpolyPolySumDef_62; rw [← h_tot_deg_le_hyp_6, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have matrix_linear_eq_lem_12938 : c 3 = ζ * a 1 := by rw [hcd]; rfl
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
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le h_step_hyp_11988) hx
  have r1 := hr (a 3) (artin_galois_le_lem_954 w a 3)
  have matrix_linear_le_lem_238 := hr (a 1) (artin_galois_le_lem_954 w a 1)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w a * N ^ 2 := fun i j => by
    have := artin_galois_le_lem_3524 (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have h_step_hyp_37182 : ∀ i j, w (-mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact matrix_linear_eq_lem_8968 i j
  have h0 : w (0 : F) ≤ tensor_liouville_eq_lem D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := artin_galois_eq_lem_9802 D δ a
  have m' := artin_galois_eq_lem_9802 D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ tensor_liouville_eq_lem D w a * N ^ 2 → w Y ≤ tensor_liouville_eq_lem D w a * N ^ 2 →
      polynomial_rings_eq_lem D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * polynomial_rings_eq_lem D δ a k → mvpolyPolySumDef_62 D w δ a k ≤ max (matrix_linear_ne_zero_lem_760 D w δ c) (tensor_liouville_eq_lem D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (polynomial_rings_eq_lem D δ a k) ≤ max (w (polynomial_rings_eq_lem D δ c k')) (tensor_liouville_eq_lem D w a * N ^ 3) := by
      rw [artin_galois_eq_lem_9426 w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (artin_galois_le_lem_1788 w _ _ X Y N _ r1 matrix_linear_le_lem_238 hX hY))
    have := abs_le_lem_518 (pow_ne_zero 3 hN) hb
    unfold mvpolyPolySumDef_62
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (polynomial_rings_eq_lem D δ c k') / N ^ 3 = mvpolyPolySumDef_62 D w δ c k' := by unfold mvpolyPolySumDef_62; rw [hn]
    rw [this]; exact artin_galois_le_lem_518 _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (mvpoly_poly_coeff_ne_zero_lem D c 2 3) (mvpoly_poly_coeff_ne_zero_lem D c 1 2) (by simp [hw1]) (matrix_linear_eq_lem_8968 2 3) (matrix_linear_eq_lem_8968 1 2)
    (by rw [m.1, m'.1]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938, hDz]; ring)
  have matrix_linear_eq_lem_9940 := e 3 1 (-ζ) 0 (mvpoly_poly_coeff_ne_zero_lem D c 0 2) (by simp [hw1]) h0 (matrix_linear_eq_lem_8968 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-mvpoly_poly_coeff_ne_zero_lem D c 0 3) (mvpoly_poly_coeff_ne_zero_lem D c 0 1) (by simp [hw1]) (h_step_hyp_37182 0 3) (matrix_linear_eq_lem_8968 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-mvpoly_poly_coeff_ne_zero_lem D c 0 2) 0 (by simp [hw1]) (h_step_hyp_37182 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold mvpoly_poly_coeff_ne_zero_lem; simp only [c0, c1, c2, matrix_linear_eq_lem_12938, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact matrix_linear_eq_lem_9940

theorem artin_galois_le_lem_3680 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := artin_galois_eq_lem_706 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have matrix_linear_eq_lem_4104 : b 0 = 1 := by rw [hb]; rfl
  have mvpoly_poly_eq_lem_1986 : b 1 = 0 := by rw [hb]; rfl
  have polynomial_rings_eq_lem_4406 : b 2 = 0 := by rw [hb]; rfl
  have polynomial_rings_eq_lem_3516 : b 3 = ζ := by rw [hb]; rfl
  have r := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).1 b (by rw [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, hζ]; ring)
  have hnb : norm_le_lem w b = 1 := by
    rw [artin_galois_eq_lem_6050, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ h_ne_zero_hyp_556] at r
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ 1 := by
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
    · rw [map_mul]; exact mul_le_one' h4 core_arithmetic_eq_lem_3242
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem artin_galois_le_lem_1812 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (h_step_hyp_11988 : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (complex_analytic_eq_lem_4 a ζ q)) (tensor_liouville_eq_lem D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : matrix_linear_ne_zero_lem_760 D w δ a ≤ max (matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem ζ i a)) (tensor_liouville_eq_lem D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (artin_galois_le_lem_1112 D w δ a ζ hζ)
    · exact artin_galois_le_lem_3646 D w δ a ζ hζ hD h2 hap h_step_hyp_11988
  cases s
  · simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using hf
  · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, ite_true]
    rw [artin_galois_eq_lem_10096]; exact hf

theorem artin_galois_eq_lem_3484 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (complex_analytic_eq_lem_4 a ζ q i) = norm_le_lem w a) :
    ∀ j, w (a j) = norm_le_lem w a := by
  have hw1 := artin_galois_eq_lem_706 w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem artin_galois_eq_lem_842 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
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

theorem artin_galois_le_lem_1128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (he : IsCoreArithmeticEqPred w c = 1) (hnb : absDef w c ≤ 1) :
    max ((polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2) (coreArithmeticDef D w c) ≤ tensor_liouville_eq_lem D w c ^ 4 := by
  have hN : norm_le_lem w c ≠ 0 := artin_galois_ne_zero_lem_90 w c hs.ne
  have hnn : polynomial_rings_eq_lem_2 D w c ≤ tensor_liouville_eq_lem D w c := by
    unfold polynomial_rings_eq_lem_2
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (artin_galois_le_lem_3524 w c hN 0 1) (artin_galois_le_lem_3524 w c hN 2 3)
  refine max_le ?_ ?_
  · calc (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 ≤ (tensor_liouville_eq_lem D w c * tensor_liouville_eq_lem D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = tensor_liouville_eq_lem D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold coreArithmeticDef
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (absDef w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem artin_galois_prop_lem_624 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_tot_deg_le_hyp_34 : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hn : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (ht : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with h_diff_hyp_8
  have hζ : ζ ^ 8 = -1 := by rw [h_diff_hyp_8, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q) := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q) :=
    ((h_card_hyp_78 K F D (S.w d) (S.δ d) a ζ h_step_hyp_43548 (S.ap d) hζ ha q).2 h_step_hyp_33862).1
  set c := complex_analytic_eq_lem_4 a ζ q with hcd
  have h_step_hyp_30852 : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (abs_lt_lem_28 hy hx h') (not_lt.mpr h)
  have h_step_hyp_49254 : IsCoreArithmeticEqPred (S.w d) c = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp h_tot_deg_le_hyp_34)
  have ConvexMeasureNs1340 := h_step_hyp_33862
  unfold CombinatoricsGraphNs72 at ConvexMeasureNs1340
  rw [if_neg h_tot_deg_le_hyp_34] at ConvexMeasureNs1340
  obtain ⟨convexMeasureDef_866, h_step_hyp_3942, -, h_step_hyp_6662⟩ := ConvexMeasureNs1340
  have artin_galois_exists_lem_1028 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _)
    (h_step_hyp_30852 artin_galois_eq_lem_2282 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) (by rw [map_one, ← artin_galois_eq_lem_4772 S.polynomial_rings_lt_lem_158 (S.w d) H c, h_step_hyp_49254, map_one]))
  have h_step_hyp_49430 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _)
    (h_step_hyp_30852 artin_galois_eq_lem_2282 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) (by rw [map_one, ← artin_galois_eq_lem_4772 S.polynomial_rings_lt_lem_158 (S.w d) H (core_arithmetic_prop_lem_170 c), convexMeasureDef_866, map_one]))
  have hj0 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c := by
    by_contra h
    apply h_step_hyp_14068
    refine ⟨q, ?_⟩
    unfold CombinatoricsGraphNs72
    rw [if_neg (by rw [artin_galois_exists_lem_1028]; exact lt_irrefl 1)]
    exact ⟨h_step_hyp_49430, hn, ht, not_le.mp h⟩
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := artin_galois_ne_zero_lem_90 _ c hs.ne
  have h_lt_hyp_838 : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := zero_lt_iff.mpr (artin_galois_ne_zero_lem_492 _ c hs)
  have h_le_hyp_13216 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) c ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c :=
    h_step_hyp_30852 (artin_galois_eq_lem_2020 _ IsConvexMeasureExistsPred82 _ _) (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _)
      (by rw [← artin_galois_eq_lem_3030 S.polynomial_rings_lt_lem_158 (S.w d) H, ← artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H]; exact tensor_liouville_le_lem_58 h_step_hyp_6662.le)
  have h_le_hyp_14402 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := artin_galois_le_lem_3108 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' c val_fld_4070
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left h_lt_hyp_838 (artin_galois_lt_lem_110 _ h2)))))
  have core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have h_step_hyp_40066 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      have := artin_galois_exists_lem_1028; unfold IsCoreArithmeticEqPred at this; exact (div_eq_one_iff_eq val_fld_4070).mp this
    have h_step_hyp_3360 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      have := h_step_hyp_49430; unfold IsCoreArithmeticEqPred at this
      rw [artin_galois_eq_lem_1660] at this
      exact (div_eq_one_iff_eq val_fld_4070).mp this
    have coreArithmeticDef_1294 : S.polynomial_rings_lt_lem_158 (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
      have := hn; unfold absDef artinGaloisDef_44 at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070))] at this
    have IsMatrixIffPred2 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact coreArithmeticDef_1294
    obtain ⟨p0, p1⟩ := artin_galois_eq_lem_842 S.polynomial_rings_lt_lem_158 _ _ _ h_step_hyp_40066 coreArithmeticDef_1294
    obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := artin_galois_eq_lem_842 S.polynomial_rings_lt_lem_158 _ _ _ h_step_hyp_3360 IsMatrixIffPred2
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact core_arithmetic_ne_zero_lem_70
  have h_step_hyp_21544 : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) := artin_galois_prop_lem_2944 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ S.matrix_linear_eq_lem_1908 hc
  have core := artin_galois_eq_lem_2852 K F D S.polynomial_rings_lt_lem_158 (S.δ d) c core_arithmetic_eq_lem_21646 h2 h_step_hyp_21544 hs core_arithmetic_eq_lem_7230 hn ht h_le_hyp_13216 h_le_hyp_14402
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 c = norm_le_lem S.polynomial_rings_lt_lem_158 a := artin_galois_eq_lem_6098 S.polynomial_rings_lt_lem_158 a ζ hζ q
  have h_eq_hyp_7204 := artin_galois_eq_lem_3484 S.polynomial_rings_lt_lem_158 a ζ hζ q (fun i => by rw [← hnc]; exact core_arithmetic_eq_lem_7230 i)
  have h_step_hyp_62530 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  have h_step_hyp_4904 : ¬ ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [artin_galois_iff_lem_430 S.polynomial_rings_lt_lem_158 a ζ hζ h_step_hyp_62530] at h
    exact absurd h.1 (by rw [h_eq_hyp_7204]; exact lt_irrefl _)
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ = max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278; rw [dif_neg h_step_hyp_14068, dif_neg h_step_hyp_4904]
  have h_step_hyp_51800 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := artin_galois_eq_lem_3518 D S.polynomial_rings_lt_lem_158 a ζ hζ hD q
  have hjc : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c :=
    le_trans (artin_galois_le_lem_3108 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' c val_fld_4070)
      (max_le h_le_hyp_13216 (mul_le_of_le_one_left zero_le (artin_galois_lt_lem_110 _ h2).le))
  have h_step_hyp_11988 := artin_galois_le_lem_3680 K F S.polynomial_rings_lt_lem_158 S.δ0 ζ core_arithmetic_eq_lem_21646 h2 S.matrix_linear_eq_lem_1908 hζ
  have h_ne_hyp_46 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    refine le_trans (artin_galois_le_lem_1812 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ hζ hD h2 S.matrix_linear_eq_lem_1908 h_step_hyp_11988 q) (max_le ?_ le_rfl)
    rw [← h_step_hyp_51800]; exact hjc
  apply abs_eq_lem_858
  rw [hxd, hx0, max_eq_left h_ne_hyp_46]
  unfold IsCoreArithmeticLtPred20
  rw [if_pos (by rw [h_step_hyp_49254, one_pow]; exact h_step_hyp_3942)]
  have hle := artin_galois_le_lem_1128 D (S.w d) c hs h_step_hyp_49254 h_step_hyp_3942.le
  have abs_exists_lem_488 : L (S.w d (coreArithmeticDef_576 D (S.δ d) c) ^ 2) = L (tensor_liouville_eq_lem D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H, ← pow_mul]
  rw [artin_galois_eq_lem_2538, abs_exists_lem_488, max_eq_right (tensor_liouville_le_lem_58 hle), map_pow, map_pow, artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H, h_step_hyp_51800]


lemma artin_galois_exists_lem_184 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (abs_lt_lem_28 hy hx h') h

lemma artin_galois_eq_lem_6080 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, complex_analytic_eq_lem_4 a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]

lemma artin_galois_eq_lem_5344 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D b i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma artin_galois_eq_lem_3162 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q0) = tensor_liouville_eq_lem D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := artin_galois_eq_lem_6080 a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, artin_galois_eq_lem_706 w ζ hζ]
  have h_step_hyp_36800 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q0) i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (π i) (π j)) := fun i j => by
    rw [artin_galois_eq_lem_5344 a _ u π hc h_step_hyp_36800, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_6098 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) = w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma artin_galois_le_lem_2406 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have matrix_linear_le_lem_250 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have prop_fld_1244 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have h_step_hyp_46482 : w (δ (-1)) ≤ w 2 := by
    have := matrix_linear_le_lem_250 1 (-1)
    simp only [add_neg_cancel, prop_fld_1244, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have matrix_linear_eq_lem_9940 := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have h_le_hyp_5664 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [h_le_hyp_5664] at matrix_linear_eq_lem_9940
  simp only [map_mul, h1, mul_one] at e1 e2 matrix_linear_eq_lem_9940
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have core_arithmetic_exists_lem_718 : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have complexAnalyticDef_66 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h_val_le_hyp_16 h_val_le_hyp_16
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_hyp_46482 ?_) ?_) ?_
    · exact matrix_linear_eq_lem_9940
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le h_val_le_hyp_16)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le complexAnalyticDef_66) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at core_arithmetic_exists_lem_718
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h_le_hyp_11598, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right core_arithmetic_exists_lem_718 _
    _ = 1 := inv_mul_cancel₀ h_le_hyp_11598

lemma artin_galois_le_lem_3248 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_le_lem w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (polynomial_rings_eq_lem D δ (complex_analytic_eq_lem_4 a ζ q0) 2) ≤ max (matrix_linear_ne_zero_lem_760 D w δ a) (tensor_liouville_eq_lem D w a) * norm_le_lem w a ^ 3 := by
  set M := max (matrix_linear_ne_zero_lem_760 D w δ a) (tensor_liouville_eq_lem D w a) * norm_le_lem w a ^ 3 with hM
  have h1 := artin_galois_eq_lem_706 w ζ hζ
  have hk : ∀ k, w (polynomial_rings_eq_lem D δ a k) ≤ M := fun k => by
    have := artin_galois_le_lem_518 (D := D) w δ a k
    unfold mvpolyPolySumDef_62 at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have h_eq_hyp_6414 : tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ norm_le_lem w a → w (x * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ h_eq_hyp_6414
    calc w x * w (mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ norm_le_lem w a * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) :=
          mul_le_mul' hx (artin_galois_le_lem_3524 w a hn j l)
      _ = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := artin_galois_le_lem_2406 w δ hap h2 h_le_hyp_11598 ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * mvpoly_poly_coeff_ne_zero_lem D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (artin_galois_le_lem_954 w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have h_dvd_hyp_98 : w 8 ≤ 1 := (artin_galois_lt_lem_110 w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ h_eq_hyp_6414
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (mvpoly_poly_coeff_ne_zero_lem D a j l))
          ≤ w 4 * ((w 2 * norm_le_lem w a) * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (artin_galois_le_lem_954 w a i) _))
              (artin_galois_le_lem_3524 w a hn j l)) _
        _ = w 8 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) := by rw [artin_galois_ne_zero_lem_80, pow_succ' _ 2]; ac_rfl
        _ ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := mul_le_of_le_one_left zero_le h_dvd_hyp_98
  have hneg : ∀ k, w (-(ζ ^ 2 * polynomial_rings_eq_lem D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  · convert hk 0 using 2
    exact matrix_det_eq_lem_6 δ a
  · convert hk 1 using 2
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Fin.succAbove]
    ring
  · calc w (polynomial_rings_eq_lem D δ (complex_analytic_eq_lem_4 a ζ _) 2) = w (-(ζ ^ 2 * polynomial_rings_eq_lem D δ a 2) + 4 * δ ζ * (ζ * (a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 0 1)))) := by
          congr 1
          simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_1460]
          simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (polynomial_rings_eq_lem D δ (complex_analytic_eq_lem_4 a ζ _) 2) = w (-(ζ ^ 2 * polynomial_rings_eq_lem D δ a 0) + 4 * δ ζ * (ζ * (a 2 * mvpoly_poly_coeff_ne_zero_lem D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 2 3)))) := by
          congr 1
          simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_1460]
          simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem artin_galois_prop_lem_524 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_4904 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (h_tot_deg_le_hyp_34 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (matrix_eq_zero_lem_168 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by
    have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_556
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  have h_step_hyp_9328 := h_tot_deg_le_hyp_34.choose_spec
  have he1 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) h_tot_deg_le_hyp_34.choose) = 1 :=
    le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp fun h => h_step_hyp_4904 ⟨_, h⟩)
  have hep := artin_galois_eq_lem_3162 S.polynomial_rings_lt_lem_158 a _ hζ hD h_tot_deg_le_hyp_34.choose
  have h_le_hyp_12520 : ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) h_tot_deg_le_hyp_34.choose) := fun h => h_step_hyp_33862 ⟨_, h⟩
  unfold CombinatoricsGraphNs72 at h_le_hyp_12520
  rw [if_pos h_step_hyp_9328, not_and_or, not_lt, not_lt] at h_le_hyp_12520
  unfold IsCoreArithmeticExistsPred278
  rw [dif_neg h_step_hyp_33862, dif_pos h_tot_deg_le_hyp_34, dif_neg h_step_hyp_14068, dif_neg h_step_hyp_4904]
  apply abs_eq_lem_858
  rw [artin_galois_eq_lem_7132 S.polynomial_rings_lt_lem_158 (S.w d) H]
  congr 1
  rw [max_eq_left matrix_eq_zero_lem_168]
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) h_tot_deg_le_hyp_34.choose with h_step_hyp_53444
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a with h_step_hyp_48986
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [h_step_hyp_53444, artin_galois_eq_lem_6098 S.polynomial_rings_lt_lem_158 a _ hζ]; exact hn
  have hmn0 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ≤ e := by
    unfold mvpolyPolySumDef_62
    rw [h_step_hyp_53444, artin_galois_eq_lem_6098 S.polynomial_rings_lt_lem_158 a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (artin_galois_le_lem_3248 S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 h2 h_le_hyp_11598 a _ hζ hD hn _) ?_
    rw [max_eq_right matrix_eq_zero_lem_168]
  have h_step_hyp_48358 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 ≤ e := by
    refine le_trans (artin_galois_le_lem_1354 S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [h_step_hyp_53444, hep]
    exact mul_le_of_le_one_left zero_le (artin_galois_lt_lem_110 S.polynomial_rings_lt_lem_158 h2).le
  have mvpoly_poly_ideal_exists_lem_42 : max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * e) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le h_step_hyp_48358 2)
    rw [sq]
    exact mul_le_mul_left (artin_galois_le_lem_2486 S.polynomial_rings_lt_lem_158 a _ hζ hD hn _) _
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : e ^ 2 ≤ max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * e) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) c 2 ^ 2) := by
    rcases h_le_hyp_12520 with h | h
    · have hL := tensor_liouville_le_lem_58 h
      rw [map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_3948 _ _ H, he1, map_one, one_mul] at hL
      have h' := artin_galois_exists_lem_184 (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_1706 _ IsConvexMeasureExistsPred82 _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := tensor_liouville_le_lem_58 h
      rw [map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_9164 _ _ H, he1, map_one, one_mul] at hL
      have h' := artin_galois_exists_lem_184 (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_8268 _ IsConvexMeasureExistsPred82 _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152, ← pow_mul]

lemma abs_ne_zero_lem_316 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (abs_lt_lem_28 hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (abs_lt_lem_28 hy hx h'))

lemma artin_galois_le_lem_2452 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := artin_galois_le_lem_2824 (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma artin_galois_ne_lem_166 (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma artin_galois_eq_lem_2088 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      polynomial_rings_eq_lem D δ a i * a j ^ 7 = ε * (polynomial_rings_eq_lem D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          mvpoly_poly_coeff_ne_zero_lem D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma artin_galois_le_lem_2230 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : ConvexMeasureNs14 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      norm_le_lem w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ norm_le_lem w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (artin_galois_le_lem_954 w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ norm_le_lem w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ norm_le_lem w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ norm_le_lem w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have h_le_hyp_5664 : norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4 = norm_le_lem w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ norm_le_lem w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← h_le_hyp_5664]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← h_le_hyp_5664]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * norm_le_lem w a ^ 8 ≤ norm_le_lem w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma artin_galois_le_lem_224 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : ConvexMeasureNs14 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with core_arithmetic_eq_lem_15176
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have h_le_hyp_7926 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hA).1 v h_le_hyp_7926
  have h_eq_hyp_8556 : norm_le_lem w v = 1 := by
    rw [artin_galois_eq_lem_6050, v0, v1, v2, v3, map_one, map_zero, artin_galois_eq_lem_706 w ζ hζ]; simp
  rw [v0, v1, v2, v3, h_eq_hyp_8556] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have matrix_linear_eq_lem_13028 := artin_galois_eq_lem_706 w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' h_step_hyp_21354 core_arithmetic_eq_lem_3242
    · rw [map_pow, matrix_linear_eq_lem_13028, one_pow]
  rwa [map_mul, map_pow, matrix_linear_eq_lem_13028, one_pow, one_mul] at hb

lemma artin_galois_le_lem_78 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : ConvexMeasureNs14 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, artin_galois_eq_lem_706 w ζ hζ, one_mul] at hm
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_step_hyp_21354 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma artin_galois_le_lem_3162 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : norm_le_lem w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ norm_le_lem w a) (hy : w y ≤ norm_le_lem w a) :
    w (ζ * (x * mvpoly_poly_coeff_ne_zero_lem D a i j - y * mvpoly_poly_coeff_ne_zero_lem D a k l)) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
  have e : norm_le_lem w a * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, artin_galois_eq_lem_706 w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (artin_galois_le_lem_3524 w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (artin_galois_le_lem_3524 w a hn k l)

lemma artin_galois_le_lem_1358 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : norm_le_lem w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 ∧ polynomial_rings_eq_lem D δ (complex_analytic_eq_lem_4 a ζ q) 2 = u * polynomial_rings_eq_lem D δ a k + E := by
  have matrix_linear_eq_lem_13028 := artin_galois_eq_lem_706 w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ norm_le_lem w a := fun i =>
    le_trans (artin_galois_le_lem_78 w δ h2 hA ζ hζ h4 (a i)) (artin_galois_le_lem_954 w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, matrix_linear_eq_lem_13028, one_pow]
  have h0 : w (0 : F) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, matrix_det_eq_lem_6]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 0 1), hu,
      artin_galois_le_lem_3162 w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 2 3), hu,
      artin_galois_le_lem_3162 w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem,
      Derivation.leibniz, hD] <;> ring

lemma artin_galois_eq_lem_7214 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (a : Fin 4 → F) (ha : CoreArithmeticOneNs D a) (k : Fin 4)
    (hk : w (a k) = norm_le_lem w a) (matrix_eq_zero_lem_168 : tensor_liouville_eq_lem D w a < matrix_linear_ne_zero_lem_760 D w δ a) : mvpolyPolySumDef_62 D w δ a k = matrix_linear_ne_zero_lem_760 D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : norm_le_lem w a ≠ 0 := artin_galois_ne_zero_lem_90 w a ha.ne
  have val_fld_5152 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := artin_galois_le_lem_2230 (K := K) core_arithmetic_eq_lem_21646 w δ h2 hA a ha.eq
  have h_le_hyp_1504 : w (a k ^ 7) = norm_le_lem w a ^ 7 := by rw [map_pow, hk]
  have artin_galois_ne_zero_lem_828 : norm_le_lem w a ^ 8 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3 * norm_le_lem w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, mvpolyPolySumDef_62 D w δ a j ≤ max (mvpolyPolySumDef_62 D w δ a k) (tensor_liouville_eq_lem D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := artin_galois_eq_lem_2088 δ a ha.eq val_fld_5152 j k hjk
    have prop_fld_734 : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (polynomial_rings_eq_lem D δ a j) * norm_le_lem w a ^ 7 ≤
        max (w (polynomial_rings_eq_lem D δ a k)) (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) * norm_le_lem w a ^ 7 := by
      rw [← h_le_hyp_1504, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, prop_fld_734, one_mul, map_mul, h_le_hyp_1504, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (artin_galois_le_lem_954 w a j) 7)
      · rw [map_mul, h_le_hyp_1504]
        refine le_trans (mul_le_mul' hh (artin_galois_le_lem_3524 w a hn k' l')) ?_
        rw [artin_galois_ne_zero_lem_828]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact abs_le_lem_518 (pow_ne_zero 3 hn) (artin_galois_le_lem_2452 (pow_ne_zero 7 hn) hm)
  refine le_antisymm (artin_galois_le_lem_518 w δ a k) ?_
  have hj : matrix_linear_ne_zero_lem_760 D w δ a ≤ max (mvpolyPolySumDef_62 D w δ a k) (tensor_liouville_eq_lem D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr matrix_eq_zero_lem_168)

theorem CombinatoricsGraphNs684 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice)
    (h_step_hyp_14068 : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_33862 : ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_4904 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (h_tot_deg_le_hyp_34 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (matrix_eq_zero_lem_168 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a < matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) :
    matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z)) = matrixLinearDef_900 (IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  have hnd : norm_le_lem (S.w d) a ≠ 0 := artin_galois_ne_zero_lem_90 _ a ha.ne
  unfold IsCoreArithmeticExistsPred278
  rw [dif_neg h_step_hyp_33862, dif_pos h_tot_deg_le_hyp_34, dif_neg h_step_hyp_14068, dif_neg h_step_hyp_4904]
  set q := h_tot_deg_le_hyp_34.choose with h_step_hyp_4582
  have h_step_hyp_9328 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := h_tot_deg_le_hyp_34.choose_spec
  have h_le_hyp_1674 := artin_galois_le_lem_224 (K := K) core_arithmetic_eq_lem_21646 (S.w d) (S.δ d) h_step_hyp_43548 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, u, E, hu, hE, hmi⟩ :=
    artin_galois_le_lem_1358 (S.w d) (S.δ d) h_step_hyp_43548 (S.ap d) a (algebraMap K F z) hζ hD h_le_hyp_1674 hnd q
  have hq := (artin_galois_iff_lem_430 (S.w d) a (algebraMap K F z) hζ hnd q).mp h_step_hyp_9328
  have abs_exists_lem_270 : S.w d (a k) = norm_le_lem (S.w d) a := le_antisymm (artin_galois_le_lem_954 _ a k) (not_lt.mp fun h =>
    primeCardDef (S.w d) a ha.eq hnd _ _ _ (artin_galois_ne_lem_166 q) schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 hq.1 hq.2 h)
  have core_arithmetic_exists_lem_758 : S.polynomial_rings_lt_lem_158 (a k) = norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    abs_ne_zero_lem_316 (IsConvexMeasureExistsPred82 _) (artin_galois_eq_lem_1430 _ IsConvexMeasureExistsPred82 a) (by rw [← H, abs_exists_lem_270, artin_galois_eq_lem_10550 S.polynomial_rings_lt_lem_158 (S.w d) H])
  have h_norm_lt_hyp_26 := artin_galois_eq_lem_7214 core_arithmetic_eq_lem_21646 S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 a ha k core_arithmetic_exists_lem_758 matrix_eq_zero_lem_168
  have h_step_hyp_35968 : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a < matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (artin_galois_lt_lem_110 S.polynomial_rings_lt_lem_158 h2).le) matrix_eq_zero_lem_168
  have e1 := artin_galois_le_lem_1354 S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ hc a hn k
  have e2 := artin_galois_le_lem_1354 S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [h_norm_lt_hyp_26] at e1 e2
  have h_finrank_le_hyp_74 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 (S.δ d) a k = matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl h_step_hyp_35968.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_step_hyp_35968)
  have hnc : norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = norm_le_lem (S.w d) a :=
    artin_galois_eq_lem_6098 _ a (algebraMap K F z) hζ q
  have mvpoly_poly_eq_lem_1986 : mvpolyPolySumDef_62 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2 ≤
      max (mvpolyPolySumDef_62 D (S.w d) (S.δ d) a k) (tensor_liouville_eq_lem D (S.w d) a) := by
    unfold mvpolyPolySumDef_62
    rw [hnc]
    apply abs_le_lem_518 (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have polynomial_rings_eq_lem_4406 : mvpolyPolySumDef_62 D (S.w d) (S.δ d) a k ≤
      max (mvpolyPolySumDef_62 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2) (tensor_liouville_eq_lem D (S.w d) a) := by
    unfold mvpolyPolySumDef_62
    rw [hnc]
    apply abs_le_lem_518 (pow_ne_zero 3 hnd)
    have e : polynomial_rings_eq_lem D (S.δ d) a k = u⁻¹ * (polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (tensor_liouville_eq_lem D (S.w d) a) < L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) := by
    rw [artin_galois_eq_lem_3538 S.polynomial_rings_lt_lem_158 (S.w d) H]; exact abs_lt_lem_28 (artin_galois_eq_lem_3736 _ IsConvexMeasureExistsPred82 a) (artin_galois_eq_lem_2020 _ IsConvexMeasureExistsPred82 _ a) matrix_eq_zero_lem_168
  have MatrixLinearNs260 : L (mvpolyPolySumDef_62 D (S.w d) (S.δ d) a k) = L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) := by
    rw [artin_galois_eq_lem_9164 S.polynomial_rings_lt_lem_158 (S.w d) H, h_finrank_le_hyp_74]
  have MatrixLinearNs748 : L (mvpolyPolySumDef_62 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 2) = L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) := by
    apply le_antisymm
    · have := tensor_liouville_le_lem_58 mvpoly_poly_eq_lem_1986
      rw [artin_galois_eq_lem_2538, MatrixLinearNs260] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := tensor_liouville_le_lem_58 polynomial_rings_eq_lem_4406
      rw [artin_galois_eq_lem_2538, MatrixLinearNs260] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have IsMatrixLinearIffPred88 : L (suppCoeffSumDef_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ≤ L (tensor_liouville_eq_lem D (S.w d) a) :=
    tensor_liouville_le_lem_58 (artin_galois_le_lem_2486 _ a (algebraMap K F z) hζ hD hnd q)
  apply abs_eq_lem_858
  rw [max_eq_right matrix_eq_zero_lem_168.le]
  simp only [map_pow, artin_galois_eq_lem_2538, map_mul, MatrixLinearNs748]
  have hle : L (suppCoeffSumDef_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) * L (tensor_liouville_eq_lem D (S.w d) a) ≤
      L (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans IsMatrixLinearIffPred88 LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem matrix_linear_eq_lem_10870 : MatrixLinearNs1024 := by
  intro K F _ _ _ _ _ D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 abelianHeightsDef_526 matrix_linear_exists_lem_470 h_step_hyp_10670
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have IsConvexMeasureExistsPred82 : ∀ g, Z (S.polynomial_rings_lt_lem_158 g) := fun g => abs_lt_lem_148 (S.prop_fld_810 g)
  have H : ∀ g, L (S.w d g) = L (S.polynomial_rings_lt_lem_158 g) := fun g =>
    abs_eq_lem_232 (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_iff_lem_212 (by
    rw [H, map_one]; simpa using abs_lt_lem_28 (IsConvexMeasureExistsPred82 2) artin_galois_eq_lem_2282 h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha q).1
  have combinatoricsGraphDef_90 : L (max ((polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) (coreArithmeticDef D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) =
      L (max ((polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) (coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
    simp only [artin_galois_eq_lem_2538, map_pow, map_mul, artin_galois_eq_lem_8082 _ _ H, artin_galois_eq_lem_3538 _ _ H, artin_galois_eq_lem_988 _ _ H]
  unfold IsCoreArithmeticLtPred20
  rw [if_pos h_step_hyp_10670]
  by_cases h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8
  · rw [if_pos h_ne_zero_hyp_1982]
    have hA := artin_galois_le_lem_3494 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ _ h2 hc hs abelianHeightsDef_526 h_ne_zero_hyp_1982
    apply abs_eq_lem_858
    have e : L (S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) = L (S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [artin_galois_eq_lem_2538, combinatoricsGraphDef_90, e, ← artin_galois_eq_lem_2538]
    congr 1
    apply abs_iff_lem_104 _ _ hA
    · calc S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
          = S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) + (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) - coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.polynomial_rings_lt_lem_158.map_add _ _
    · calc S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
          = S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) - (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) - coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.polynomial_rings_lt_lem_158.map_sub _ _
  · rw [if_neg h_ne_zero_hyp_1982, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = 1 := le_antisymm (artin_galois_eq_zero_lem_940 _ _) (not_lt.mp h)
      have submodule_mem_lem_106 := abelianHeightsDef_526
      unfold CombinatoricsGraphNs72 at submodule_mem_lem_106
      rw [if_neg h] at submodule_mem_lem_106
      exact h_ne_zero_hyp_1982 (by rw [he, one_pow]; exact submodule_mem_lem_106.2.1)
    have h_step_hyp_8340 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := artin_galois_iff_lem_212 (by
      rw [artin_galois_eq_lem_4772 _ _ H, map_one]; simpa using abs_lt_lem_28 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) artin_galois_eq_lem_2282 h_ne_zero_hyp_598)
    have h_step_hyp_16512 := artin_galois_le_lem_2324 K F D (S.w d) (S.δ d) _ core_arithmetic_eq_lem_21646 h_step_hyp_43548 (S.ap d) hs matrix_linear_exists_lem_470 h_step_hyp_8340 h_step_hyp_10670
    have h_exists_hyp_8 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp h_ne_zero_hyp_1982)
      by_contra hlt
      have h1 := abs_lt_lem_28 (abs_eq_lem_742 (artin_galois_eq_lem_2920 _ IsConvexMeasureExistsPred82 _) 8) (artin_galois_eq_lem_912 _ IsConvexMeasureExistsPred82 _) (not_le.mp hlt)
      have h3 : L (absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ≤ L (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8) := tensor_liouville_le_lem_58 h_step_hyp_10670.le
      rw [artin_galois_eq_lem_10518 _ _ H, map_pow, artin_galois_eq_lem_4772 _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at h_exists_hyp_8
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 8) h_exists_hyp_8
        simp only [absDef, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (artin_galois_ne_zero_lem_90 _ _ hs.ne))] at this)
    have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
      have matrix_linear_eq_lem_662 : (4 : F) = 2 * 2 := by norm_num
      rw [matrix_linear_eq_lem_662, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 4 := by
      unfold coreArithmeticDef
      rw [h_exists_hyp_8, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply abs_eq_lem_858
    have hle : L (S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) (coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
      have := tensor_liouville_le_lem_58 h_step_hyp_16512
      have e2 : L ((IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 4) = L (coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, artin_galois_eq_lem_4772 _ _ H, artin_galois_eq_lem_3538 _ _ H]
      rw [artin_galois_eq_lem_2538, combinatoricsGraphDef_90, e2] at this
      exact le_trans this (max_le le_rfl (tensor_liouville_le_lem_58 (le_max_right _ _)))
    rw [artin_galois_eq_lem_2538, combinatoricsGraphDef_90, max_eq_left hle]

theorem artin_galois_eq_lem_742 : ArtinGaloisStruct442 := by
  intro K F _ _ _ _ _ D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862
  obtain ⟨q, hq⟩ := h_step_hyp_33862
  have hB := fun w δ c h2 hap hs hr hem hnb => artin_galois_le_lem_2324 K F D w δ c core_arithmetic_eq_lem_21646 h2 hap hs hr hem hnb
  by_cases h_step_hyp_4904 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
  · by_cases hp : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
    · exact artin_galois_prop_lem_3096 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 hq hB h_step_hyp_4904 hp
    · exact artin_galois_prop_lem_2148 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 hq hB h_step_hyp_4904 hp
  · by_cases h_tot_deg_le_hyp_34 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
    · exact artin_galois_prop_lem_2448 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 hq hB h_step_hyp_4904 h_tot_deg_le_hyp_34
    · by_cases hn : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
      · by_cases ht : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
        · exact artin_galois_prop_lem_624 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 hq h_tot_deg_le_hyp_34 hn ht
        · exact artin_galois_prop_lem_194 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 hq h_tot_deg_le_hyp_34 hn ht
      · exact artin_galois_prop_lem_840 K F D S a z d q hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 hq h_tot_deg_le_hyp_34 hn

theorem artin_galois_le_lem_2946 : CoreArithmeticStruct4 := by
  intro K F _ _ _ _ _ D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_step_hyp_4904 h_tot_deg_le_hyp_34
  by_cases matrix_eq_zero_lem_168 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a
  · exact artin_galois_prop_lem_524 K F D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_step_hyp_4904 h_tot_deg_le_hyp_34 matrix_eq_zero_lem_168
  · exact CombinatoricsGraphNs684 K F D S a z d hz ha core_arithmetic_eq_lem_21646 h_card_hyp_78 h_step_hyp_14068 h_step_hyp_33862 h_step_hyp_4904 h_tot_deg_le_hyp_34 (not_le.mp matrix_eq_zero_lem_168)

end ArtinGaloisNs338

theorem ArtinGaloisNs338 : IsWittSubspaceEqPred772 := by
  exact ArtinGaloisNs338.artin_galois_lt_lem_582 ArtinGaloisNs338.matrix_linear_eq_lem_10870 ArtinGaloisNs338.artin_galois_eq_lem_742 ArtinGaloisNs338.artin_galois_le_lem_2946

end Arithmetic2.ArtinGaloisNs1284
