import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CombinatoricsGraphNs896

def matrix_linear_le_lem_4 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (matrixLinearDef_900 γ)

def coreArithmeticDef_1216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / artinGaloisDef_26 D U

def IsCombinatoricsGraphLePred66 {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (matrix_linear_le_lem_4 (w (b 0)) * matrix_linear_le_lem_4 (w (b 1))) ^ (1 / 4 : ℝ) / matrix_linear_le_lem_4 (norm_le_lem w b) ^ (1 / 2 : ℝ)

def ackermannBound (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def IsCombinatoricsGraphLtPred10 {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def CombinatoricsGraphNs820 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b))) (ω' * N (absDef_186 D δ (core_arithmetic_prop_lem_170 b) (IsCombinatoricsGraphLtPred10 N (core_arithmetic_prop_lem_170 b)))))

def ConvexMeasureNs2232 {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (artinGaloisDef_970 D b) ≤ κ * θ ∧
  ω * N (IsAbsPropPred2 D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (artinGaloisDef_970 D b) < 1 ∧ N (2 * mvpolyPolyDef_1070 D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (artinGaloisDef_970 D b) ≤ κ * ω')

theorem combinatorics_graph_eq_lem_384 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem combinatorics_graph_eq_lem_1696 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_4032 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_3352 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem combinatorics_graph_eq_lem_4994 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : matrixLinearDef_900 (γ * η) = matrixLinearDef_900 γ + matrixLinearDef_900 η := by
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_384 hγ
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_384 hη
  rw [combinatorics_graph_eq_lem_3352, combinatorics_graph_eq_lem_1696, combinatorics_graph_eq_lem_1696, combinatorics_graph_eq_lem_1696]

theorem exp_abs_eq_lem_28 (a b : Γ) : matrix_linear_le_lem_4 (a * b) = matrix_linear_le_lem_4 a * matrix_linear_le_lem_4 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [matrix_linear_le_lem_4]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [matrix_linear_le_lem_4]
  rw [matrix_linear_le_lem_4, matrix_linear_le_lem_4, matrix_linear_le_lem_4, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, combinatorics_graph_eq_lem_4994 ha hb,
    Real.exp_add]

theorem combinatorics_graph_eq_lem_140 : matrix_linear_le_lem_4 (1 : Γ) = 1 := by
  have h := exp_abs_eq_lem_28 1 1
  rw [one_mul] at h
  have hp : matrix_linear_le_lem_4 (1 : Γ) ≠ 0 := by
    rw [matrix_linear_le_lem_4, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem abs_eq_lem_1176 (a b : Γ) : matrix_linear_le_lem_4 (a / b) = matrix_linear_le_lem_4 a / matrix_linear_le_lem_4 b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [matrix_linear_le_lem_4]
  have hi : matrix_linear_le_lem_4 b⁻¹ * matrix_linear_le_lem_4 b = 1 := by
    rw [← exp_abs_eq_lem_28, inv_mul_cancel₀ hb, combinatorics_graph_eq_lem_140]
  rw [div_eq_mul_inv, exp_abs_eq_lem_28, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem abs_le_lem_1630 (a : Γ) (n : ℕ) : matrix_linear_le_lem_4 (a ^ n) = matrix_linear_le_lem_4 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, combinatorics_graph_eq_lem_140]
  | succ n ih => rw [pow_succ, pow_succ, exp_abs_eq_lem_28, ih]

theorem exp_iff_lem_20 (a : Γ) : 0 ≤ matrix_linear_le_lem_4 a := by
  unfold matrix_linear_le_lem_4
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem exp_iff_lem_22 (a : Γ) : matrix_linear_le_lem_4 a = 0 ↔ a = 0 := by
  unfold matrix_linear_le_lem_4
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem combinatorics_graph_le_lem_312 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : matrixLinearDef_900 γ ≤ matrixLinearDef_900 η := by
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_384 hγ
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_384 hη
  rw [combinatorics_graph_eq_lem_1696, combinatorics_graph_eq_lem_1696]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem abs_ne_zero_lem_174 {a b : Γ} (h : a ≤ b) : matrix_linear_le_lem_4 a ≤ matrix_linear_le_lem_4 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(exp_iff_lem_22 0).2 rfl]
    exact exp_iff_lem_20 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [matrix_linear_le_lem_4, matrix_linear_le_lem_4, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (combinatorics_graph_le_lem_312 ha hb h)

theorem combinatorics_graph_lt_lem_490 {a b : Γ} (h : matrix_linear_le_lem_4 a < matrix_linear_le_lem_4 b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (abs_ne_zero_lem_174 h'))

theorem abs_iff_lem_16 (a b : Γ) : matrix_linear_le_lem_4 (max a b) = max (matrix_linear_le_lem_4 a) (matrix_linear_le_lem_4 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (abs_ne_zero_lem_174 h)]
  · rw [max_eq_left h, max_eq_left (abs_ne_zero_lem_174 h)]

theorem exp_iff_lem_26 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 a = matrixLinearDef_900 b ↔ matrix_linear_le_lem_4 a = matrix_linear_le_lem_4 b := by
  rw [matrix_linear_le_lem_4, matrix_linear_le_lem_4, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem combinatorics_graph_le_lem_2334 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b)
    (hs : matrix_linear_le_lem_4 a ≤ matrix_linear_le_lem_4 b) : a ≤ b := by
  rw [matrix_linear_le_lem_4, matrix_linear_le_lem_4, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_384 ha
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_384 hb
  rw [combinatorics_graph_eq_lem_1696, combinatorics_graph_eq_lem_1696] at hs
  rw [combinatorics_graph_eq_lem_4032, combinatorics_graph_eq_lem_4032] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem log_exp_ne_zero_lem (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ IsPolynomialRingsIffPred48 a = 0 ∧ matrix_linear_le_lem_4 a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [combinatorics_graph_eq_lem_4032, neg_zero]
  · rw [matrix_linear_le_lem_4, if_neg WithZero.coe_ne_zero, combinatorics_graph_eq_lem_1696, Real.exp_log hr]

theorem combinatorics_graph_le_lem_104 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    matrix_linear_le_lem_4 (w (g + h)) ≤ max (matrix_linear_le_lem_4 (w g)) (matrix_linear_le_lem_4 (w h)) := by
  rw [← abs_iff_lem_16]
  exact abs_ne_zero_lem_174 (w.map_add g h)

theorem combinatorics_graph_eq_lem_2756 (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = matrix_linear_le_lem_4 (w g) := by
  refine ⟨{ toFun := fun g => matrix_linear_le_lem_4 (w g)
            map_mul' := fun g h => by
              show matrix_linear_le_lem_4 (w (g * h)) = matrix_linear_le_lem_4 (w g) * matrix_linear_le_lem_4 (w h)
              rw [w.map_mul, exp_abs_eq_lem_28]
            nonneg' := fun g => exp_iff_lem_20 _
            eq_zero' := fun g => by
              show matrix_linear_le_lem_4 (w g) = 0 ↔ g = 0
              rw [exp_iff_lem_22, Valuation.zero_iff]
            add_le' := fun g h => by
              show matrix_linear_le_lem_4 (w (g + h)) ≤ matrix_linear_le_lem_4 (w g) + matrix_linear_le_lem_4 (w h)
              exact (combinatorics_graph_le_lem_104 w g h).trans
                (max_le_add_of_nonneg (exp_iff_lem_20 _) (exp_iff_lem_20 _)) },
    fun g h => combinatorics_graph_le_lem_104 w g h, fun g => rfl⟩

theorem combinatorics_graph_eq_lem_4720 (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) : IsCombinatoricsGraphLePred66 (fun g => matrix_linear_le_lem_4 (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := abs_ne_zero_lem_174 (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [exp_abs_eq_lem_28, abs_iff_lem_16] at this
  · have := abs_ne_zero_lem_174 (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [exp_abs_eq_lem_28, exp_abs_eq_lem_28] at this
  · have := abs_ne_zero_lem_174 hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [exp_abs_eq_lem_28] at this

theorem combinatorics_graph_exists_lem_318 (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, norm_le_lem w b = w (b i)) ∧ ∀ j, w (b j) ≤ norm_le_lem w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem combinatorics_graph_eq_lem_196 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) : matrix_linear_le_lem_4 (S.w d g) = matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [matrix_linear_le_lem_4, matrix_linear_le_lem_4, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem combinatorics_graph_iff_lem_470 :
    (∀ a b : Γ, matrix_linear_le_lem_4 (a * b) = matrix_linear_le_lem_4 a * matrix_linear_le_lem_4 b) ∧ (∀ a b : Γ, matrix_linear_le_lem_4 (a / b) = matrix_linear_le_lem_4 a / matrix_linear_le_lem_4 b) ∧
    (∀ (a : Γ) (n : ℕ), matrix_linear_le_lem_4 (a ^ n) = matrix_linear_le_lem_4 a ^ n) ∧ (∀ a : Γ, 0 ≤ matrix_linear_le_lem_4 a) ∧
    (∀ a : Γ, matrix_linear_le_lem_4 a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → matrix_linear_le_lem_4 a ≤ matrix_linear_le_lem_4 b) ∧
    (∀ a b : Γ, matrix_linear_le_lem_4 a < matrix_linear_le_lem_4 b → a < b) ∧ (∀ a b : Γ, matrix_linear_le_lem_4 (max a b) = max (matrix_linear_le_lem_4 a) (matrix_linear_le_lem_4 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (matrixLinearDef_900 a = matrixLinearDef_900 b ↔ matrix_linear_le_lem_4 a = matrix_linear_le_lem_4 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b → matrix_linear_le_lem_4 a ≤ matrix_linear_le_lem_4 b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ IsPolynomialRingsIffPred48 a = 0 ∧ matrix_linear_le_lem_4 a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = matrix_linear_le_lem_4 (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      ConvexMeasureNs14 2 w δ → IsCombinatoricsGraphLePred66 (fun g => matrix_linear_le_lem_4 (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, norm_le_lem w b = w (b i)) ∧ ∀ j, w (b j) ≤ norm_le_lem w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : CoreArithmeticNs212 2 K F D) d g, matrix_linear_le_lem_4 (S.w d g) = matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 g)) := by
  exact ⟨exp_abs_eq_lem_28, abs_eq_lem_1176, abs_le_lem_1630, exp_iff_lem_20,
    exp_iff_lem_22, fun _ _ h => abs_ne_zero_lem_174 h, fun _ _ h => combinatorics_graph_lt_lem_490 h,
    abs_iff_lem_16, fun _ _ ha hb => exp_iff_lem_26 ha hb,
    fun _ _ ha hb ho hs => combinatorics_graph_le_lem_2334 ha hb ho hs, log_exp_ne_zero_lem,
    fun F _ w => combinatorics_graph_eq_lem_2756 F w, fun F _ w δ hA => combinatorics_graph_eq_lem_4720 F w δ hA,
    fun F _ w b => combinatorics_graph_exists_lem_318 F w b, fun K F _ _ _ D S d g => combinatorics_graph_eq_lem_196 K F D S d g⟩

theorem combinatorics_graph_le_lem_768 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem combinatorics_graph_eq_zero_lem_40 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : IsCombinatoricsGraphLePred66 N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem combinatorics_graph_le_lem_1778 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (combinatorics_graph_le_lem_768 N hN _ _).trans (max_le (combinatorics_graph_eq_zero_lem_40 N δ hδ).2.1 h)

theorem combinatorics_graph_eq_lem_600 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : artinGaloisDef_26 D U⁻¹ = -artinGaloisDef_26 D U := by
  unfold artinGaloisDef_26
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_6200 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    absDef_186 D δ b c = δ (artinGaloisDef_970 D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (artinGaloisDef_970 D b) / lam D b +
      c * artinGaloisDef_970 D b * (δ (b 0 / b 1) / (b 0 / b 1) - artinGaloisDef_970 D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have h_coeff_ne_zero_hyp_14 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam artinGaloisDef_26; field_simp
  have h_eq_hyp_8248 : D (b 0 / b 1) = artinGaloisDef_970 D b * lam D b * (b 0 / b 1) := by
    unfold artinGaloisDef_970 artinGaloisDef_26; field_simp
  unfold absDef_186 mvpolyPolyDef_1070 combinatoricsGraphDef_306 symbol
  rw [h_coeff_ne_zero_hyp_14, h_eq_hyp_8248]
  field_simp

theorem combinatorics_graph_eq_lem_2496 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    absDef_186 D δ' b c - absDef_186 D δ b c =
      (δ' (artinGaloisDef_970 D b) - δ (artinGaloisDef_970 D b) - φ * D (artinGaloisDef_970 D b)) +
      c * artinGaloisDef_970 D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (IsAbsPropPred2 D b c - artinGaloisDef_970 D b) := by
  rw [combinatorics_graph_eq_lem_6200 D δ' b c h2 hb hl, combinatorics_graph_eq_lem_6200 D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have h_coeff_ne_zero_hyp_14 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam artinGaloisDef_26; field_simp
  have h_eq_hyp_8248 : D (b 0 / b 1) = artinGaloisDef_970 D b * lam D b * (b 0 / b 1) := by
    unfold artinGaloisDef_970 artinGaloisDef_26; field_simp
  unfold IsAbsPropPred2
  rw [h_coeff_ne_zero_hyp_14, h_eq_hyp_8248]
  field_simp
  ring

theorem combinatorics_graph_ne_zero_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (coreArithmeticDef_1216 D δ U (g * h) - g * coreArithmeticDef_1216 D δ U h - h * coreArithmeticDef_1216 D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (coreArithmeticDef_1216 D δ U (g + h) - coreArithmeticDef_1216 D δ U g - coreArithmeticDef_1216 D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → artinGaloisDef_26 D U ≠ 0 → coreArithmeticDef_1216 D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → artinGaloisDef_26 D U ≠ 0 → N (coreArithmeticDef_1216 D δ U⁻¹ g - coreArithmeticDef_1216 D δ U g) ≤ N 2 * N (D g / artinGaloisDef_26 D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (absDef_186 D δ' b c - absDef_186 D δ b c) ≤ N 2 * max (N (artinGaloisDef_970 D b)) (N (IsAbsPropPred2 D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (coreArithmeticDef_1216 D δ (b 1 / b 3) (artinGaloisDef_26 D (b 2 / b 3) / lam D b) + absDef_186 D δ (core_arithmetic_prop_lem_170 b) 0) ≤
        N 2 * max (N (artinGaloisDef_26 D (b 2 / b 3) / lam D b))
          (N (D (artinGaloisDef_26 D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := combinatorics_graph_eq_zero_lem_40 N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : coreArithmeticDef_1216 D δ U (g * h) - g * coreArithmeticDef_1216 D δ U h - h * coreArithmeticDef_1216 D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold coreArithmeticDef_1216; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : coreArithmeticDef_1216 D δ U (g + h) - coreArithmeticDef_1216 D δ U g - coreArithmeticDef_1216 D δ U h = δ (g + h) - δ g - δ h := by
      unfold coreArithmeticDef_1216; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold artinGaloisDef_26; rw [h, zero_div]
    unfold coreArithmeticDef_1216 artinGaloisDef_26
    field_simp
    ring
  · intro U g hU hom
    have e : coreArithmeticDef_1216 D δ U⁻¹ g - coreArithmeticDef_1216 D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / artinGaloisDef_26 D U) := by
      unfold coreArithmeticDef_1216; rw [combinatorics_graph_eq_lem_600 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_1778 N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have h_step_hyp_18246 : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have prop_fld_1140 : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have h_mem_hyp_4052 := hb 3
      have h_coeff_ne_zero_hyp_14 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam artinGaloisDef_26; field_simp
      have e : absDef_186 D δ' b c - absDef_186 D δ b c = 0 := by
        unfold absDef_186
        simp only [prop_fld_1140, h2, mul_zero, zero_mul, add_zero]
        rw [h_coeff_ne_zero_hyp_14]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [combinatorics_graph_eq_lem_2496 D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (artinGaloisDef_970 D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have IsConvexMeasureExistsPred82 := combinatorics_graph_le_lem_768 N hN (IsAbsPropPred2 D b c) (artinGaloisDef_970 D b)
      refine (combinatorics_graph_le_lem_768 N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h_step_hyp_18246)
      · rw [map_mul, map_mul]
        calc N c * N (artinGaloisDef_970 D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (artinGaloisDef_970 D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (artinGaloisDef_970 D b) := by ring
          _ ≤ N 2 * max (N (artinGaloisDef_970 D b)) (N (IsAbsPropPred2 D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) h_step_hyp_18246
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (IsAbsPropPred2 D b c)) (N (artinGaloisDef_970 D b)) := mul_le_mul hC IsConvexMeasureExistsPred82 (N.nonneg _) h_step_hyp_18246
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : core_arithmetic_prop_lem_170 b 1 / core_arithmetic_prop_lem_170 b 3 = (b 1 / b 3)⁻¹ := by simp [core_arithmetic_prop_lem_170]
    have ha' : core_arithmetic_prop_lem_170 b 0 / core_arithmetic_prop_lem_170 b 1 = b 2 / b 3 := by simp [core_arithmetic_prop_lem_170]
    have h_norm_lt_hyp_6 : lam D (core_arithmetic_prop_lem_170 b) = -lam D b := by
      unfold lam; rw [hx', combinatorics_graph_eq_lem_600 D _ hx]
    have h_step_hyp_22192 : artinGaloisDef_970 D (core_arithmetic_prop_lem_170 b) = -(artinGaloisDef_26 D (b 2 / b 3) / lam D b) := by
      unfold artinGaloisDef_970; rw [ha', h_norm_lt_hyp_6, div_neg]
    have e : coreArithmeticDef_1216 D δ (b 1 / b 3) (artinGaloisDef_26 D (b 2 / b 3) / lam D b) + absDef_186 D δ (core_arithmetic_prop_lem_170 b) 0 =
        (δ (-(artinGaloisDef_26 D (b 2 / b 3) / lam D b)) + δ (artinGaloisDef_26 D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (artinGaloisDef_26 D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold coreArithmeticDef_1216 absDef_186
      rw [h_step_hyp_22192, hx', h_norm_lt_hyp_6, map_neg, div_inv_eq_mul, show artinGaloisDef_26 D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (combinatorics_graph_le_lem_768 N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (combinatorics_graph_le_lem_1778 N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem combinatorics_graph_eq_lem_3730 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_1212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    artinGaloisDef_970 D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (artinGaloisDef_970 D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam artinGaloisDef_26
    rw [combinatorics_graph_eq_lem_3730 D _ _ h3]
    field_simp
  have ht : artinGaloisDef_970 D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold artinGaloisDef_970
    rw [hl]
    unfold artinGaloisDef_26
    rw [combinatorics_graph_eq_lem_3730 D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [combinatorics_graph_eq_lem_3730 D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem sum_ne_zero_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → artinGaloisDef_970 D (core_arithmetic_prop_lem_170 b) = (b 0 * artinGaloisDef_970 D b + (b 0 + b 1)) / b 2 ∧
      IsAbsPropPred2 D (core_arithmetic_prop_lem_170 b) 1 = -(b 0 / b 2) * IsAbsPropPred2 D b 1) ∧
    (1 + artinGaloisDef_970 D b ≠ 0 → artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(artinGaloisDef_970 D b / (1 + artinGaloisDef_970 D b)) ∧
      IsAbsPropPred2 D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(IsAbsPropPred2 D b 1 / (1 + artinGaloisDef_970 D b) ^ 3) + (c - 1) * (artinGaloisDef_970 D b / (1 + artinGaloisDef_970 D b)) ^ 2) ∧
    (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b ≠ 0 →
      artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) = artinGaloisDef_970 D b / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ∧
      IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (IsAbsPropPred2 D b c - artinGaloisDef_970 D b * (artinGaloisDef_26 D (b 2 / b 3) / lam D b) +
          artinGaloisDef_970 D b * (D (artinGaloisDef_26 D (b 2 / b 3) / lam D b) / lam D b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) /
          (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * combinatoricsGraphDef_558 D δ b / lam D b = -(coreArithmeticDef_1216 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨convexMeasureDef_642, t0, d0⟩ := combinatorics_graph_eq_lem_1212 D b hb
  have ha : ∀ i, core_arithmetic_prop_lem_170 b i ≠ 0 := by
    intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hb]
  obtain ⟨l1, t1, d1⟩ := combinatorics_graph_eq_lem_1212 D (core_arithmetic_prop_lem_170 b) ha
  have h_step_hyp_25128 : core_arithmetic_prop_lem_170 b 0 = b 2 := rfl
  have h_step_hyp_44594 : core_arithmetic_prop_lem_170 b 1 = b 3 := rfl
  have h_step_hyp_56558 : core_arithmetic_prop_lem_170 b 3 = b 1 := rfl
  rw [h_step_hyp_25128, h_step_hyp_44594, h_step_hyp_56558] at t1 d1
  rw [h_step_hyp_44594, h_step_hyp_56558] at l1
  obtain ⟨q, h_step_hyp_9328⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [h_step_hyp_9328]; ring
  rw [← h_step_hyp_9328] at convexMeasureDef_642 t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [convexMeasureDef_642, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have has_deriv_eq_lem_62 : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have matrix_linear_eq_lem_6442 : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold IsAbsPropPred2
    rw [d1, d0, t1, t0, l1, convexMeasureDef_642]
    constructor
    · field_simp
      rw [h_step_hyp_9328, has_deriv_eq_lem_62, hx2]
      ring
    · field_simp
      rw [h_step_hyp_9328, matrix_linear_eq_lem_6442, has_deriv_eq_lem_62, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨sqrtNormIntegralDef, t2, d2⟩ := combinatorics_graph_eq_lem_1212 D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have h_eq_hyp_3672 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have polynomial_rings_eq_lem_5636 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have polynomial_rings_eq_lem_6428 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [h_eq_hyp_3672, polynomial_rings_eq_lem_5636, polynomial_rings_eq_lem_6428] at t2 d2
    rw [polynomial_rings_eq_lem_5636, polynomial_rings_eq_lem_6428] at sqrtNormIntegralDef
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 sqrtNormIntegralDef
    have h_step_hyp_19634 : 1 + artinGaloisDef_970 D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, h_step_hyp_9328]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [h_step_hyp_19634, h, mul_zero, zero_div]
    unfold IsAbsPropPred2
    rw [h_step_hyp_19634, d2, d0, t2, t0, sqrtNormIntegralDef, convexMeasureDef_642]
    constructor
    · field_simp
      subst h_step_hyp_9328 hrd
      ring
    · field_simp
      subst h_step_hyp_9328 hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨core_arithmetic_le_lem_1308, matrix_linear_le_lem_2088, d3⟩ := combinatorics_graph_eq_lem_1212 D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have h_eq_hyp_3672 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have polynomial_rings_eq_lem_5636 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have polynomial_rings_eq_lem_6428 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [h_eq_hyp_3672, polynomial_rings_eq_lem_5636, polynomial_rings_eq_lem_6428] at matrix_linear_le_lem_2088 d3
    rw [polynomial_rings_eq_lem_5636, polynomial_rings_eq_lem_6428] at core_arithmetic_le_lem_1308
    obtain ⟨s, artin_galois_eq_lem_3870⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← artin_galois_eq_lem_3870] at matrix_linear_le_lem_2088 d3 core_arithmetic_le_lem_1308
    have h_step_hyp_23630 : artinGaloisDef_26 D (b 2 / b 3) / lam D b = -artinGaloisDef_970 D (core_arithmetic_prop_lem_170 b) := by
      rw [t1, convexMeasureDef_642]
      unfold artinGaloisDef_26
      rw [combinatorics_graph_eq_lem_3730 D _ _ h3]
      field_simp
    have h1B : 1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [h_step_hyp_23630, t1]
      field_simp
      rw [artin_galois_eq_lem_3870, h_step_hyp_9328]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold IsAbsPropPred2
    rw [h1B, h_step_hyp_23630, map_neg, d3, d1, d0, matrix_linear_le_lem_2088, t1, t0, core_arithmetic_le_lem_1308, convexMeasureDef_642]
    constructor
    · field_simp
    · field_simp
      subst h_step_hyp_9328 artin_galois_eq_lem_3870
      ring
  · intro matrix_linear_le_lem_662
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam artinGaloisDef_26; rw [h, zero_div]
    unfold combinatoricsGraphDef_558 combinatoricsGraphDef_306 symbol coreArithmeticDef_1216 lam artinGaloisDef_26
    field_simp
    ring

theorem combinatorics_graph_le_lem_612 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem combinatorics_graph_eq_lem_5388 {F : Type} [Field F] (m : F → F) (U s v0 v2 artinGaloisDef_970 h_step_hyp_26802 Y Y' : F)
    (abs_sum_le_lem_246 : v0 = s - U) (matrix_linear_eq_lem_4296 : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m artinGaloisDef_970) (h0 : m 0 = 0)
    (hG : v2 * h_step_hyp_26802 = v0 * artinGaloisDef_970 + s) :
    U * Y - Y' - (1 + artinGaloisDef_970 + h_step_hyp_26802) * m s - s * (Y + Y') =
      (1 + s) * (m h_step_hyp_26802 - Y') +
        h_step_hyp_26802 * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * h_step_hyp_26802) - v2 * m h_step_hyp_26802 - h_step_hyp_26802 * m v2) - artinGaloisDef_970 * (m (v0 + U) - m v0 - m U) +
        (m (v0 * artinGaloisDef_970) - v0 * m artinGaloisDef_970 - artinGaloisDef_970 * m v0) + (m (v0 * artinGaloisDef_970 + s) - m (v0 * artinGaloisDef_970) - m s) := by
  have e1 : m (v2 * h_step_hyp_26802) = m (v0 * artinGaloisDef_970 + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [abs_sum_le_lem_246, sub_add_cancel]
  have matrix_linear_eq_lem_9940 : m (v2 + (1 + s)) = 0 := by rw [matrix_linear_eq_lem_4296, neg_add_cancel, h0]
  rw [e1, e2, matrix_linear_eq_lem_9940, hU, hY]
  subst abs_sum_le_lem_246 matrix_linear_eq_lem_4296
  ring

theorem combinatorics_graph_prop_of_sum_lem_72 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * absDef_186 D δ u 0 - absDef_186 D δ (core_arithmetic_prop_lem_170 u) 0 -
        (1 + artinGaloisDef_970 D u + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) * coreArithmeticDef_1216 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (absDef_186 D δ u 0 + absDef_186 D δ (core_arithmetic_prop_lem_170 u) 0)) ≤
      N 2 * max (max (N (artinGaloisDef_970 D u)) (N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) / lam D u))) := by
  obtain ⟨⟨prop_fld_1244, hδ1, -⟩, hmul, matrix_linear_le_lem_250, h_step_hyp_31472, hinv, -, -⟩ := combinatorics_graph_ne_zero_lem_334 D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := sum_ne_zero_lem_80 D δ u 0 hu hl
  have prop_fld_854 : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self prop_fld_854.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one prop_fld_854]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have h_le_hyp_6554 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : absDef_186 D δ (core_arithmetic_prop_lem_170 u) 0 = coreArithmeticDef_1216 D δ (u 1 / u 3)⁻¹ (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) := by
    have a1 : core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
    have a3 : core_arithmetic_prop_lem_170 u 3 = u 1 := rfl
    simp only [absDef_186, coreArithmeticDef_1216, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := combinatorics_graph_eq_lem_5388 (coreArithmeticDef_1216 D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (artinGaloisDef_970 D u) (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) (absDef_186 D δ u 0) (absDef_186 D δ (core_arithmetic_prop_lem_170 u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (h_step_hyp_31472 _ h_le_hyp_6554 hl)
    (by simp only [absDef_186, coreArithmeticDef_1216, lam, zero_mul, add_zero])
    (by simp only [coreArithmeticDef_1216, prop_fld_1244, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (artinGaloisDef_970 D u)) (N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (artinGaloisDef_970 D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have h_eq_hyp_594 : N (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have prop_fld_1538 : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (coreArithmeticDef_1216 D δ (u 1 / u 3) (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) - absDef_186 D δ (core_arithmetic_prop_lem_170 u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) h_le_hyp_6554 hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left h_eq_hyp_594 t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (coreArithmeticDef_1216 D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [coreArithmeticDef_1216, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have MatrixLinearNs352 : N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) * (coreArithmeticDef_1216 D δ (u 1 / u 3) 1 +
      (coreArithmeticDef_1216 D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        coreArithmeticDef_1216 D δ (u 1 / u 3) (u 2 / u 3) -
        coreArithmeticDef_1216 D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (coreArithmeticDef_1216 D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - coreArithmeticDef_1216 D δ (u 1 / u 3) 1 -
        coreArithmeticDef_1216 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) prop_fld_1538
    have matrix_linear_eq_lem_8308 := (matrix_linear_le_lem_250 (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have core_arithmetic_eq_lem_18972 := (matrix_linear_le_lem_250 (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (combinatorics_graph_le_lem_612 N hN (combinatorics_graph_le_lem_612 N hN hm1 matrix_linear_eq_lem_8308).1 core_arithmetic_eq_lem_18972).1
  have PolynomialRingsNs1402 : N (coreArithmeticDef_1216 D δ (u 1 / u 3) (u 2 / u 3 * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) -
      u 2 / u 3 * coreArithmeticDef_1216 D δ (u 1 / u 3) (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) -
      artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) * coreArithmeticDef_1216 D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have PolynomialRingsNs736 : N (artinGaloisDef_970 D u * (coreArithmeticDef_1216 D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      coreArithmeticDef_1216 D δ (u 1 / u 3) (u 0 / u 3) - coreArithmeticDef_1216 D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) prop_fld_1538
    exact (matrix_linear_le_lem_250 _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (coreArithmeticDef_1216 D δ (u 1 / u 3) (u 0 / u 3 * artinGaloisDef_970 D u) -
      u 0 / u 3 * coreArithmeticDef_1216 D δ (u 1 / u 3) (artinGaloisDef_970 D u) - artinGaloisDef_970 D u * coreArithmeticDef_1216 D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have MatrixLinearNs2380 : N (coreArithmeticDef_1216 D δ (u 1 / u 3) (u 0 / u 3 * artinGaloisDef_970 D u + (u 0 + u 1) / u 3) -
      coreArithmeticDef_1216 D δ (u 1 / u 3) (u 0 / u 3 * artinGaloisDef_970 D u) - coreArithmeticDef_1216 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (matrix_linear_le_lem_250 _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (combinatorics_graph_le_lem_612 N hN (combinatorics_graph_le_lem_612 N hN (combinatorics_graph_le_lem_612 N hN (combinatorics_graph_le_lem_612 N hN
    (combinatorics_graph_le_lem_612 N hN T1 MatrixLinearNs352).1 PolynomialRingsNs1402).2 PolynomialRingsNs736).2 T5).1 MatrixLinearNs2380).1

theorem combinatorics_graph_le_lem_2266 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem combinatorics_graph_le_lem_2816 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_le_lem_2266 hN hx (by rwa [AbsoluteValue.map_neg])

theorem combinatorics_graph_eq_lem_3072 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem combinatorics_graph_eq_lem_930 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (h_eq_hyp_6942 : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (combinatoricsGraphDef_306 D δ g h / artinGaloisDef_26 D h) = δ g / g - δ h / h * (artinGaloisDef_26 D g / artinGaloisDef_26 D h) := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  field_simp

theorem combinatorics_graph_le_lem_1936 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : IsCombinatoricsGraphLePred66 N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem combinatorics_graph_le_lem_1968 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : IsCombinatoricsGraphLePred66 N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem combinatorics_graph_le_lem_2948 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : IsCombinatoricsGraphLePred66 N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem combinatorics_graph_le_lem_2064 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : IsCombinatoricsGraphLePred66 N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact combinatorics_graph_le_lem_2816 hN (combinatorics_graph_le_lem_1936 hδ) h

theorem combinatorics_graph_le_lem_2718 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : IsCombinatoricsGraphLePred66 N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := combinatorics_graph_eq_lem_3072 hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have matrix_linear_exists_lem_1318 : 0 ≤ N t := N.nonneg t
  have core_arithmetic_eq_lem_1284 : N t ≤ 1 := ht.le
  have CoreArithmeticNs3744 := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at CoreArithmeticNs3744
  have E2 := combinatorics_graph_le_lem_1968 hδ t
  have PolynomialRingsNs606 := combinatorics_graph_le_lem_2064 hN hδ hs0
  have CoreArithmeticNs2568 := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left core_arithmetic_eq_lem_1284, mul_one] at CoreArithmeticNs2568
  have ArtinGaloisNs896 := combinatorics_graph_le_lem_1936 hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine combinatorics_graph_le_lem_2266 hN (combinatorics_graph_le_lem_2816 hN (combinatorics_graph_le_lem_2266 hN CoreArithmeticNs3744 ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left PolynomialRingsNs606 matrix_linear_exists_lem_1318
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_2266 hN CoreArithmeticNs2568 ArtinGaloisNs896) matrix_linear_exists_lem_1318

theorem combinatorics_graph_prop_lem_1202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (artinGaloisDef_970 D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (absDef_186 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (absDef_186 D δ b c - 2 * mvpolyPolyDef_1070 D δ b * (D (artinGaloisDef_970 D b) / (lam D b * (1 + artinGaloisDef_970 D b)) + (c + c') * artinGaloisDef_970 D b)) /
          (1 + artinGaloisDef_970 D b) ^ 2) ≤
      N 2 * max (N (artinGaloisDef_970 D b)) (N (IsAbsPropPred2 D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have polynomial_rings_eq_lem_496 := hb 0
  have hb1 := hb 1
  have h_mem_hyp_4052 := hb 3
  have hs := combinatorics_graph_eq_lem_3072 hN ht
  have hs0 : 1 + artinGaloisDef_970 D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have h_le_hyp_11494 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have h_mem_hyp_2798 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero polynomial_rings_eq_lem_496 hb1
  have h_le_hyp_6554 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_mem_hyp_4052
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [h_le_hyp_11494, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, h_mem_hyp_2798]
    field_simp
  have h_step_hyp_40914 : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have val_fld_4140 : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + artinGaloisDef_970 D b) := by
    show artinGaloisDef_26 D (_ / _) = artinGaloisDef_26 D (b 1 / b 3) * (1 + artinGaloisDef_26 D (b 0 / b 1) / artinGaloisDef_26 D (b 1 / b 3))
    rw [hU]
    unfold artinGaloisDef_26
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [val_fld_4140]
    exact mul_ne_zero hl hs0
  have h_step_hyp_40560 : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have h_ne_zero_hyp_42 : artinGaloisDef_26 D (b 0 / b 1)⁻¹ = -artinGaloisDef_26 D (b 0 / b 1) := by
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1) = -artinGaloisDef_970 D b / (1 + artinGaloisDef_970 D b) := by
    show artinGaloisDef_26 D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, h_ne_zero_hyp_42, val_fld_4140]
    show -artinGaloisDef_26 D (b 0 / b 1) / (lam D b * (1 + artinGaloisDef_970 D b)) =
      -(artinGaloisDef_26 D (b 0 / b 1) / lam D b) / (1 + artinGaloisDef_970 D b)
    rw [neg_div, neg_div, div_div]
  have h_step_hyp_34164 : D (artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (artinGaloisDef_970 D b) / (1 + artinGaloisDef_970 D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have h_step_hyp_18514 : 2 * mvpolyPolyDef_1070 D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * artinGaloisDef_970 D b :=
    combinatorics_graph_eq_lem_930 D δ _ _ ha0 h_le_hyp_6554 h_step_hyp_40914 h2'
  have h_step_hyp_49898 : 2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (combinatoricsGraphDef_306 D δ (_ / _) (_ / _) / artinGaloisDef_26 D (_ / _)) = _ - _ * (artinGaloisDef_26 D (_ / _) / artinGaloisDef_26 D (_ / _))
    rw [hA, hU]
    exact combinatorics_graph_eq_lem_930 D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 h_le_hyp_6554) h_step_hyp_40560 h2'
  have hyc : absDef_186 D δ b c = δ (artinGaloisDef_970 D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (artinGaloisDef_970 D b) / lam D b +
      c * artinGaloisDef_970 D b * (2 * mvpolyPolyDef_1070 D δ b) := by
    unfold absDef_186
    ring
  have h_dvd_hyp_194 : absDef_186 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold absDef_186
    rw [hU]
    ring
  have deriv_card_coeff_prop_lem : IsAbsPropPred2 D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (artinGaloisDef_970 D b) / (1 + artinGaloisDef_970 D b) ^ 2 / (lam D b * (1 + artinGaloisDef_970 D b)) := by rw [h_step_hyp_34164, val_fld_4140]
  have e1 := combinatorics_graph_le_lem_2718 hN hδ ht
  have e2 := combinatorics_graph_le_lem_2948 hδ ha0 h_le_hyp_6554
  have matrix_linear_eq_lem_9940 := combinatorics_graph_le_lem_2064 hN hδ ha0
  rw [h_dvd_hyp_194, hyc, h_step_hyp_49898, h_step_hyp_18514, deriv_card_coeff_prop_lem]
  generalize D (artinGaloisDef_970 D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-artinGaloisDef_970 D b / (1 + artinGaloisDef_970 D b)) = h_step_hyp_5832 at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at matrix_linear_eq_lem_9940 ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 matrix_linear_eq_lem_9940 ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (artinGaloisDef_970 D b) = dt at e1 ⊢
  generalize D (artinGaloisDef_970 D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize artinGaloisDef_970 D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have matrix_linear_exists_lem_1318 : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have h_le_hyp_11880 : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine combinatorics_graph_le_lem_2816 hN (combinatorics_graph_le_lem_2816 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ matrix_linear_exists_lem_1318 ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) matrix_linear_exists_lem_1318]
  calc _ = N ((h_step_hyp_5832 + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine combinatorics_graph_le_lem_2266 hN (combinatorics_graph_le_lem_2816 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 h_le_hyp_11880 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine combinatorics_graph_le_lem_2816 hN matrix_linear_eq_lem_9940 ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc matrix_linear_exists_lem_1318) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem combinatorics_graph_le_lem_3034 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem combinatorics_graph_le_lem_2382 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨matrix_linear_le_lem_250, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have core_arithmetic_exists_lem_828 : δ 0 = 0 := by
    have := matrix_linear_le_lem_250 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have core_arithmetic_eq_lem_3242 : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := matrix_linear_le_lem_250 s (-s)
    rw [add_neg_cancel, core_arithmetic_exists_lem_828, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := matrix_linear_le_lem_250 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this core_arithmetic_eq_lem_3242)) hneg)
  have h_le_hyp_10326 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have h_eq_hyp_1590 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, h_le_hyp_10326, hr, mul_one, mul_one] at h_eq_hyp_1590
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, h_le_hyp_10326, one_mul]
  refine (combinatorics_graph_le_lem_3034 N hN _ _).trans (max_le ((combinatorics_graph_le_lem_3034 N hN _ _).trans
    (max_le core_arithmetic_eq_lem_3242 h_eq_hyp_1590)) ?_)
  rw [N.map_mul, h_le_hyp_10326, one_mul]; exact hsub

theorem combinatorics_graph_le_lem_1482 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := combinatorics_graph_le_lem_2382 N hN δ hδ s hs
  have h_le_hyp_10326 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [h_le_hyp_10326, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem combinatorics_graph_eq_lem_688 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    absDef_186 D δ u c = δ (artinGaloisDef_970 D u) - δ (u 1 / u 3) / (u 1 / u 3) * (IsAbsPropPred2 D u c - artinGaloisDef_970 D u) +
      c * artinGaloisDef_970 D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have h_step_hyp_40914 : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * artinGaloisDef_970 D u * 2 * mvpolyPolyDef_1070 D δ u = c * artinGaloisDef_970 D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * artinGaloisDef_970 D u ^ 2) := by
    simp only [mvpolyPolyDef_1070, combinatoricsGraphDef_306, symbol, artinGaloisDef_970, lam, artinGaloisDef_26]
    field_simp
  simp only [absDef_186, IsAbsPropPred2]
  rw [hj]
  ring

theorem combinatorics_graph_prop_lem_978 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (artinGaloisDef_26 D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - absDef_186 D δ b c' / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) -
        artinGaloisDef_970 D b * coreArithmeticDef_1216 D δ (b 1 / b 3) (artinGaloisDef_26 D (b 2 / b 3) / lam D b) /
          (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ^ 2 -
        coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (artinGaloisDef_970 D b)) (N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have val_fld_2436 := hb 2; have val_fld_5392 := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have witt_subspace_eq_lem_2272 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := combinatorics_graph_le_lem_2382 N hN δ hδ _ ht
  have hr0 : (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨val_fld_6406, hZ2⟩ := (sum_ne_zero_lem_80 D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_le_hyp_3910 : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have h_mem_hyp_2012 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) := by
    have h_step_hyp_40914 : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [h_le_hyp_3910, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) = lam D b - artinGaloisDef_26 D (b 2 / b 3) by
      field_simp]
    simp only [lam, artinGaloisDef_26, s1, witt_subspace_eq_lem_2272]
    rw [h_step_hyp_40914, h_le_hyp_3910]
    field_simp
    ring
  have h_mem_hyp_2646 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [h_mem_hyp_2012]; exact mul_ne_zero hl hr0
  have h_eq_hyp_1982 := combinatorics_graph_eq_lem_688 D δ _ c' hbs h_mem_hyp_2646 h2
  rw [s0, s1, witt_subspace_eq_lem_2272] at h_eq_hyp_1982
  have hyc := combinatorics_graph_eq_lem_688 D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have polynomial_rings_le_lem_644 : b 1 / b 2 ≠ 0 := div_ne_zero hB1 val_fld_2436
    have core_arithmetic_eq_lem_15176 : b 2 / b 3 ≠ 0 := div_ne_zero val_fld_2436 val_fld_5392
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 val_fld_5392
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← h_le_hyp_3910, ← N.map_mul, ← h_le_hyp_3910] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [h_le_hyp_3910]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := combinatorics_graph_le_lem_1482 N hN δ hδ (artinGaloisDef_970 D b) _ ht
  have hZT : N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      artinGaloisDef_970 D b / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) ≤
      max (N (artinGaloisDef_970 D b)) (N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (combinatorics_graph_le_lem_3034 N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have h_step_hyp_43102 : D (b 2 / b 3) = artinGaloisDef_26 D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [artinGaloisDef_26]; field_simp
  have key : absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      absDef_186 D δ b c' / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) -
      artinGaloisDef_970 D b * coreArithmeticDef_1216 D δ (b 1 / b 3) (artinGaloisDef_26 D (b 2 / b 3) / lam D b) /
        (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ^ 2 -
      coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (artinGaloisDef_970 D b / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) -
        δ (artinGaloisDef_970 D b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) -
        artinGaloisDef_970 D b * δ (artinGaloisDef_26 D (b 2 / b 3) / lam D b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - artinGaloisDef_970 D b / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) := by
    rw [h_eq_hyp_1982, hyc, val_fld_6406, hZ2]
    simp only [coreArithmeticDef_1216]
    rw [show artinGaloisDef_26 D (b 1 / b 3) = lam D b from rfl, h_step_hyp_43102]
    generalize δ (artinGaloisDef_970 D b / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) = h_step_hyp_25668
    generalize δ (artinGaloisDef_26 D (b 2 / b 3) / lam D b) = h_step_hyp_29360
    generalize D (artinGaloisDef_26 D (b 2 / b 3) / lam D b) = h_step_hyp_52624
    generalize δ (b 1 / b 2) = polynomial_rings_eq_lem_5398
    generalize δ (b 1 / b 3) = h_step_hyp_6212
    generalize δ (b 2 / b 3) = h_step_hyp_27486
    generalize δ (b 0 / b 1) = mvpoly_poly_fld_10
    generalize δ (artinGaloisDef_970 D b) = deriv_coeff_nat_deg_le_lem_2
    generalize IsAbsPropPred2 D b c' = MatrixLinearNs332 at *
    generalize artinGaloisDef_970 D b = T at *
    generalize artinGaloisDef_26 D (b 2 / b 3) / lam D b = matrix_linear_le_lem_412 at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := combinatorics_graph_le_lem_3034 N hN _ _
    _ ≤ N 2 * max (N (artinGaloisDef_970 D b)) (N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem combinatorics_graph_le_lem_2664 (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ ackermannBound t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have schemes_curves_mem_lem_272 : t * θ ^ (1 / 7 : ℝ) ≤ ackermannBound t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have core_arithmetic_eq_lem_1694 : θ ≤ ackermannBound t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have core_arithmetic_exists_lem_758 : 0 ≤ ackermannBound t θ := le_trans hθ core_arithmetic_eq_lem_1694
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg core_arithmetic_exists_lem_758 hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (ackermannBound t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (ackermannBound t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 hθ) 7

theorem combinatorics_graph_le_lem_446 (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have h_ne_zero_hyp_2012 : 0 ≤ m := hm0.le
  have h_step_hyp_25766 : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ h_ne_zero_hyp_2012 hm) (pow_nonneg h_ne_zero_hyp_2012 _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ h_step_hyp_25766 h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg h_ne_zero_hyp_2012 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem sqrt_le_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (h_le_hyp_2356 : Θ < 1)
    (h_le_hyp_11598 : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = norm_le_lem w b) (hH : MatrixLinearNs2836 D w δ b Θ)
    (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0) :
    Real.sqrt (matrix_linear_le_lem_4 Θ) ^ 2 ≤ matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3)) ∧
    matrix_linear_le_lem_4 (w ((b 0 + b 1) / b 3)) ≤ ackermannBound (matrix_linear_le_lem_4 (w 2)) (Real.sqrt (matrix_linear_le_lem_4 Θ)) * Real.sqrt (matrix_linear_le_lem_4 Θ) ∧
    wt w b * matrix_linear_le_lem_4 (w (artinGaloisDef_970 D b)) ≤ ackermannBound (matrix_linear_le_lem_4 (w 2)) (Real.sqrt (matrix_linear_le_lem_4 Θ)) * Real.sqrt (matrix_linear_le_lem_4 Θ) ∧
    matrix_linear_le_lem_4 (w (b 0 / b 1)) ^ 2 * matrix_linear_le_lem_4 (w (mvpolyPolyDef_1070 D δ b)) ^ 14 ≤ max (matrix_linear_le_lem_4 (w 2) ^ 7) (matrix_linear_le_lem_4 (w (b 0 / b 1)) ^ 2) ∧
    (matrix_linear_le_lem_4 (w (b 0)) = matrix_linear_le_lem_4 (w (b 1)) → matrix_linear_le_lem_4 (w (artinGaloisDef_970 D b)) < 1) ∧
    (matrix_linear_le_lem_4 (w (b 0 + b 1)) < matrix_linear_le_lem_4 (w (b 1)) →
      matrix_linear_le_lem_4 (w (coreArithmeticDef_1216 D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        matrix_linear_le_lem_4 (w 2) * Real.sqrt (matrix_linear_le_lem_4 Θ) * Real.sqrt (matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3)))) := by
  obtain ⟨hmul, log_height_le_lem_26, deriv_coeff_nat_deg_le_lem_6, hnn, hz, hmono, hlt, hmax, -, matrix_linear_eq_lem_1488, -, -, -, hnA, -⟩ := combinatorics_graph_iff_lem_470
  obtain ⟨H1, H2, MatrixLinearNs1458, ArtinGaloisNs2688, PolynomialRingsNs1640⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < matrix_linear_le_lem_4 (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have h_eq_zero_hyp_76 : matrix_linear_le_lem_4 1 = 1 := by simpa using deriv_coeff_nat_deg_le_lem_6 1 0
  have h_lt_hyp_556 : 0 < matrix_linear_le_lem_4 Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have h_step_hyp_16452 : Real.sqrt (matrix_linear_le_lem_4 Θ) ^ 2 = matrix_linear_le_lem_4 Θ := Real.sq_sqrt (hnn _)
  have h_ne_zero_hyp_2022 : 0 ≤ Real.sqrt (matrix_linear_le_lem_4 Θ) := Real.sqrt_nonneg _
  have matrix_linear_exists_lem_1318 : 0 ≤ matrix_linear_le_lem_4 (w 2) := hnn _
  have core_arithmetic_eq_lem_1284 : matrix_linear_le_lem_4 (w 2) ≤ 1 := h_eq_zero_hyp_76 ▸ hmono _ _ h2.le
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]; rfl
  have h_le_hyp_10286 : matrix_linear_le_lem_4 Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      matrix_linear_eq_lem_1488 1 Θ one_ne_zero hΘ (by rw [h_step_hyp_15772, h_step_hyp_4370]) (by rw [h_eq_zero_hyp_76]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 h_le_hyp_2356) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : matrix_linear_le_lem_4 (w (b 0)) ≤ matrix_linear_le_lem_4 (w (b 1)) := hmono _ _ hs
  have hBC : matrix_linear_le_lem_4 (w (b 1)) ≤ matrix_linear_le_lem_4 (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : matrix_linear_le_lem_4 (w (b 1 / b 3)) = matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3)) := by rw [map_div₀, log_height_le_lem_26]
  have val_fld_2938 : matrix_linear_le_lem_4 Θ ≤ matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3)) := div_pos hB hC
  have hm1 : matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ matrix_linear_le_lem_4 (w (b 0)) / matrix_linear_le_lem_4 (w (b 1)) := (div_pos hA hB).le
  have polynomial_rings_lt_lem_106 : matrix_linear_le_lem_4 (w (b 0)) / matrix_linear_le_lem_4 (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have h_eq_hyp_8198 := hmono _ _ MatrixLinearNs1458
  simp only [map_mul, map_div₀, map_pow, hmul, log_height_le_lem_26, deriv_coeff_nat_deg_le_lem_6, hmax] at h_eq_hyp_8198
  have val_fld_2864 : 0 ≤ matrix_linear_le_lem_4 (w (artinGaloisDef_970 D b)) := hnn _
  refine ⟨by rw [h_step_hyp_16452]; exact val_fld_2938, ?_, ?_, ?_, ?_, ?_⟩
  · have h_eq_hyp_4120 := hmono _ _ H2
    simp only [hmul, deriv_coeff_nat_deg_le_lem_6, hmax] at h_eq_hyp_4120
    rw [← h_step_hyp_16452] at h_eq_hyp_4120
    exact combinatorics_graph_le_lem_2664 _ _ _ matrix_linear_exists_lem_1318 h_ne_zero_hyp_2022 h_eq_hyp_4120
  · have h_le_hyp_2570 : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have h_step_hyp_30174 : wt w b ^ 4 =
        matrix_linear_le_lem_4 (w (b 0)) / matrix_linear_le_lem_4 (w (b 1)) * (matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3))) ^ 2 := by
      have e1 : ((matrix_linear_le_lem_4 (w (b 0)) * matrix_linear_le_lem_4 (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          matrix_linear_le_lem_4 (w (b 0)) * matrix_linear_le_lem_4 (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (matrix_linear_le_lem_4 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = matrix_linear_le_lem_4 (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have matrix_linear_eq_lem_9940 : (matrix_linear_le_lem_4 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = matrix_linear_le_lem_4 (w (b 3)) ^ 2 := by
        calc _ = ((matrix_linear_le_lem_4 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, matrix_linear_eq_lem_9940]
      field_simp
    have key := combinatorics_graph_le_lem_446 _ _ _ (matrix_linear_le_lem_4 (w 2) ^ 7 * (Real.sqrt (matrix_linear_le_lem_4 Θ) ^ 2) ^ 4)
      ((Real.sqrt (matrix_linear_le_lem_4 Θ) ^ 2) ^ 7) ha0 polynomial_rings_lt_lem_106 hm0 hm1 val_fld_2864 (by positivity) (by positivity)
      (by rw [h_step_hyp_16452]; exact h_eq_hyp_8198)
    rw [← h_step_hyp_30174] at key
    apply combinatorics_graph_le_lem_2664 _ _ _ matrix_linear_exists_lem_1318 h_ne_zero_hyp_2022
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * matrix_linear_le_lem_4 (w (artinGaloisDef_970 D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * matrix_linear_le_lem_4 (w (artinGaloisDef_970 D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have h_eq_hyp_5882 := hmono _ _ ArtinGaloisNs2688
    simp only [map_mul, map_pow, hmul, deriv_coeff_nat_deg_le_lem_6, hmax] at h_eq_hyp_5882
    exact h_eq_hyp_5882
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at h_eq_hyp_8198
    by_contra hc
    have h1 : 1 ≤ matrix_linear_le_lem_4 (w (artinGaloisDef_970 D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have h_le_hyp_13608 : matrix_linear_le_lem_4 Θ ^ 3 ≤ (matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3))) ^ 3 := pow_le_pow_left₀ h_lt_hyp_556.le val_fld_2938 3
    have hP : matrix_linear_le_lem_4 (w 2) ^ 7 * matrix_linear_le_lem_4 Θ ^ 4 / (matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3))) ^ 3 < 1 := by
      calc matrix_linear_le_lem_4 (w 2) ^ 7 * matrix_linear_le_lem_4 Θ ^ 4 / (matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3))) ^ 3
          ≤ matrix_linear_le_lem_4 (w 2) ^ 7 * matrix_linear_le_lem_4 Θ ^ 4 / matrix_linear_le_lem_4 Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_hyp_13608
        _ = matrix_linear_le_lem_4 (w 2) ^ 7 * matrix_linear_le_lem_4 Θ := by field_simp
        _ ≤ 1 * matrix_linear_le_lem_4 Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284) h_lt_hyp_556.le
        _ < 1 := by rw [one_mul]; exact h_le_hyp_10286
    have hQ : matrix_linear_le_lem_4 Θ ^ 7 < 1 := pow_lt_one₀ h_lt_hyp_556.le h_le_hyp_10286 (by norm_num)
    exact absurd (h1.trans h_eq_hyp_8198) (not_le.2 (max_lt hP hQ))
  · intro matrix_linear_le_lem_662
    have hw01 := hlt _ _ matrix_linear_le_lem_662
    simp only [hw01, ↓reduceIte] at PolynomialRingsNs1640
    have hC' := (sum_ne_zero_lem_80 D δ b 0 hb hl).2.2.2 hb01
    have h_step_hyp_16344 : coreArithmeticDef_1216 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * combinatoricsGraphDef_558 D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : matrix_linear_le_lem_4 (w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b)) =
        Real.sqrt (matrix_linear_le_lem_4 Θ) * Real.sqrt (matrix_linear_le_lem_4 (w (b 1)) / matrix_linear_le_lem_4 (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← PolynomialRingsNs1640, deriv_coeff_nat_deg_le_lem_6, Real.sqrt_sq (hnn _)]
    rw [h_step_hyp_16344, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem combinatorics_graph_le_lem_1040 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem combinatorics_graph_le_lem_894 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem combinatorics_graph_le_lem_1194 (a b : ℝ) (ha : a ≤ 1) (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb polynomial_rings_eq_lem_496 zero_le_one).trans_eq (one_mul 1)

theorem combinatorics_graph_le_lem_2726 (t θ : ℝ) (core_arithmetic_eq_lem_1284 : t < 1) (hθ : 0 < θ) (h_le_hyp_10488 : θ < 1) (matrix_linear_exists_lem_1318 : 0 ≤ t) :
    0 < ackermannBound t θ ∧ ackermannBound t θ < 1 ∧ t ^ 2 ≤ ackermannBound t θ ∧ θ ≤ ackermannBound t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le h_le_hyp_10488.le (by norm_num)
  have h_le_hyp_13338 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), h_le_hyp_10488,
    matrix_linear_exists_lem_1318⟩
  unfold ackermannBound
  refine max_lt (max_lt ?_ h_le_hyp_10488) core_arithmetic_eq_lem_1284
  nlinarith [mul_le_mul_of_nonneg_left h7 matrix_linear_exists_lem_1318]

theorem combinatorics_graph_eq_lem_3340 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * mvpolyPolyDef_1070 D δ b = coreArithmeticDef_1216 D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, artinGaloisDef_26, h]
  unfold mvpolyPolyDef_1070 combinatoricsGraphDef_306 symbol lam coreArithmeticDef_1216 artinGaloisDef_26
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem combinatorics_graph_eq_lem_5098 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_lt_lem_540 {F : Type} (b : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_eq_lem_5006 {F : Type} (b : Fin 4 → F) :
    core_arithmetic_prop_lem_170 b 0 = b 2 ∧ core_arithmetic_prop_lem_170 b 1 = b 3 ∧ core_arithmetic_prop_lem_170 b 2 = b 0 ∧ core_arithmetic_prop_lem_170 b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem combinatorics_graph_eq_lem_1704 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (core_arithmetic_prop_lem_170 b) = -lam D b := by
  have : core_arithmetic_prop_lem_170 b 1 / core_arithmetic_prop_lem_170 b 3 = (b 1 / b 3)⁻¹ := by
    simp only [combinatorics_graph_eq_lem_5006, inv_div]
  unfold lam
  rw [this, combinatorics_graph_eq_lem_5098 D _ (div_ne_zero (hb 1) (hb 3))]

theorem combinatorics_graph_eq_lem_1332 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [norm_le_lem, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem combinatorics_graph_eq_lem_4672 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : coreArithmeticDef_1216 D δ U (-g) + coreArithmeticDef_1216 D δ U g = δ (-g) + δ g := by
  unfold coreArithmeticDef_1216; rw [map_neg]; ring

theorem combinatorics_graph_eq_lem_4494 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : coreArithmeticDef_1216 D δ U (-1) = δ (-1) := by
  unfold coreArithmeticDef_1216; simp

theorem combinatorics_graph_prop_of_sum_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (core_arithmetic_eq_lem_1284 : N 2 < 1) (hθ : 0 < θ) (h_ne_zero_hyp_728 : θ < 1)
    (matrix_linear_le_lem_662 : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (h_step_hyp_2520 : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ ackermannBound (N 2) θ * θ)
    (coreArithmeticDef_2204 : ω * N (artinGaloisDef_970 D B) ≤ ackermannBound (N 2) θ * θ)
    (artin_galois_eq_lem_10278 : N (B 0 / B 1) ^ 2 * N (mvpolyPolyDef_1070 D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (artin_galois_eq_lem_1364 : N (B 0) = N (B 1) → N (artinGaloisDef_970 D B) < 1)
    (hz : ω * N (IsAbsPropPred2 D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ ackermannBound (N 2) θ * θ) :
    ConvexMeasureNs2232 N D δ B ω 1 (N 2) θ (ackermannBound (N 2) θ) ∧ ConvexMeasureNs2232 N D δ (core_arithmetic_prop_lem_170 B) 1 ω (N 2) θ (ackermannBound (N 2) θ) := by
  obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_17526, h_le_hyp_10016, h_le_hyp_10488, matrix_linear_exists_lem_1318⟩ := combinatorics_graph_le_lem_2726 (N 2) θ core_arithmetic_eq_lem_1284 hθ h_ne_zero_hyp_728 (N.nonneg 2)
  set t := N 2 with ht
  set κ := ackermannBound t θ with hκ
  obtain ⟨⟨prop_fld_1244, hδ1, h_step_hyp_35480⟩, hmul, matrix_linear_le_lem_250, h_step_hyp_31472, hinv, -, -⟩ := combinatorics_graph_ne_zero_lem_334 D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have val_fld_2436 := hB 2
  have val_fld_5392 := hB 3
  have h_lt_hyp_2216 : κ * θ < 1 := (mul_lt_mul'' schemes_curves_mem_lem_272 h_le_hyp_10488 core_arithmetic_exists_lem_758.le hθ.le).trans_eq (one_mul 1)
  have h_le_hyp_8728 : κ * θ ≤ 1 := h_lt_hyp_2216.le
  have h_le_hyp_10132 : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with h_step_hyp_7778
  set x1 := N (B 1) / N (B 3) with h_mem_hyp_1960
  have hx0 : 0 ≤ x0 := by positivity
  have h_ne_zero_hyp_1472 : x0 ≤ x1 := div_le_div_of_nonneg_right matrix_linear_le_lem_662 n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have h_step_hyp_18596 : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h_step_hyp_2520 ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (h_ne_zero_hyp_1472.trans hx1) (by norm_num)).trans h_ne_zero_hyp_1472
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have h_le_hyp_6416 : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1472 hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ matrix_linear_le_lem_662 (N.nonneg _)
  have h_measurable_hyp_12 : N (B 0 / B 1) * N (mvpolyPolyDef_1070 D δ B) ≤ 1 := by
    have h_step_hyp_27294 : (N (B 0 / B 1) * N (mvpolyPolyDef_1070 D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (mvpolyPolyDef_1070 D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (mvpolyPolyDef_1070 D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := artin_galois_eq_lem_10278
        _ ≤ 1 := max_le (pow_le_one₀ matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h_step_hyp_27294
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have core_arithmetic_eq_lem_15176 : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have h_step_hyp_12122 : artinGaloisDef_26 D (B 1 / B 3) = lam D B := rfl
  have h_step_hyp_40914 : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← h_step_hyp_12122]; simp [artinGaloisDef_26, h]
  have h_step_hyp_11874 : coreArithmeticDef_1216 D δ (B 1 / B 3) (B 1 / B 3) = 0 := h_step_hyp_31472 _ hU (by rwa [h_step_hyp_12122])
  have h_step_hyp_5472 : coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * mvpolyPolyDef_1070 D δ B) := by
    rw [combinatorics_graph_eq_lem_3340 D δ B hB hl h2]; field_simp
  have h_step_hyp_38658 : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have h_step_hyp_43338 : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have h_ne_zero_hyp_90 : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (matrix_linear_le_lem_662.trans h13) n0.le
  have h_supp_mem_hyp_60 : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans h_le_hyp_8728
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (coreArithmeticDef_1216 D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := matrix_linear_le_lem_250 (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : coreArithmeticDef_1216 D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - coreArithmeticDef_1216 D δ (B 1 / B 3) (B 1 / B 3)) +
        (coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * coreArithmeticDef_1216 D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * h_step_hyp_11874
    rw [key]
    have h_step_hyp_35760 : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      combinatorics_graph_le_lem_1194 _ _ hα1 (N.nonneg _) (h_step_hyp_43338 ▸ hx1)
    refine combinatorics_graph_le_lem_894 N hN _ _ t (combinatorics_graph_le_lem_894 N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right matrix_linear_exists_lem_1318 (max_le ?_ (h_step_hyp_43338 ▸ hx1)))
      rw [map_mul]; exact h_step_hyp_35760
    · exact e2.trans (mul_le_of_le_one_right matrix_linear_exists_lem_1318 h_step_hyp_35760)
    · rw [h_step_hyp_5472, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (mvpolyPolyDef_1070 D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (mvpolyPolyDef_1070 D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ matrix_linear_exists_lem_1318
          exact combinatorics_graph_le_lem_1194 _ _ (h_step_hyp_43338 ▸ hx1) (by positivity) h_measurable_hyp_12
        _ = t := mul_one t
  have h_cont_hyp_126 : N (coreArithmeticDef_1216 D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := matrix_linear_le_lem_250 (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := h_step_hyp_35480 ((B 0 + B 1) / B 3)
    have matrix_linear_eq_lem_9940 := h_step_hyp_35480 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine combinatorics_graph_le_lem_1040 N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using matrix_linear_eq_lem_9940
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : coreArithmeticDef_1216 D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (coreArithmeticDef_1216 D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - coreArithmeticDef_1216 D δ (B 1 / B 3) (-1) -
          coreArithmeticDef_1216 D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        coreArithmeticDef_1216 D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← combinatorics_graph_eq_lem_4672 D δ (B 1 / B 3), combinatorics_graph_eq_lem_4494]; ring
    rw [key, sub_eq_add_neg]
    refine combinatorics_graph_le_lem_894 N hN _ _ t
      (combinatorics_graph_le_lem_894 N hN _ _ t (combinatorics_graph_le_lem_894 N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right matrix_linear_exists_lem_1318 (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact h_supp_mem_hyp_60
    · exact e2.trans (mul_le_of_le_one_right matrix_linear_exists_lem_1318 h_supp_mem_hyp_60)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl core_arithmetic_eq_lem_1284.le)
  have core_arithmetic_eq_lem_23628 : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right matrix_linear_exists_lem_1318 h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have h_le_hyp_11184 : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨val_fld_5610, -, -, -⟩ := sum_ne_zero_lem_80 D δ B 1 hB hl
  obtain ⟨h_step_hyp_9960, h_step_hyp_56420⟩ := val_fld_5610 hs
  have h_mem_hyp_672 : ∀ r, x0 * N (artinGaloisDef_970 D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 B)) ≤ r := by
    intro r h1 h2'
    rw [h_step_hyp_9960, add_div]
    refine combinatorics_graph_le_lem_894 N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have h_step_hyp_25730 : N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 B)) ≤ κ * θ :=
    h_mem_hyp_672 _ ((mul_le_mul_of_nonneg_right h_step_hyp_18596 (N.nonneg _)).trans coreArithmeticDef_2204) g2
  have h_step_hyp_52056 : N (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 B)) < 1 := lt_of_le_of_lt h_step_hyp_25730 h_lt_hyp_2216
  have h_log_hyp_438 : lam D (core_arithmetic_prop_lem_170 B) ≠ 0 := by
    rw [combinatorics_graph_eq_lem_1704 D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, core_arithmetic_prop_lem_170 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, coreArithmeticDef_2204, hz, ?_, ?_⟩, ⟨h_log_hyp_438, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨artin_galois_eq_lem_1364 heq, ?_⟩
    have h_step_hyp_62530 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [h_step_hyp_62530, one_mul] at h_measurable_hyp_12
    rw [map_mul]; exact mul_le_of_le_one_right matrix_linear_exists_lem_1318 h_measurable_hyp_12
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, h_step_hyp_38658, div_one]; exact h_cont_hyp_126
    · exact coreArithmeticDef_2204.trans (mul_le_mul_of_nonneg_left h_le_hyp_10488.le core_arithmetic_exists_lem_758.le)
  · rw [one_mul]; exact h_step_hyp_25730
  · have hif : (if N (core_arithmetic_prop_lem_170 B 0) < N (core_arithmetic_prop_lem_170 B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, h_step_hyp_56420, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have h_eq_hyp_3808 : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have h_le_hyp_4630 : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_eq_hyp_3808]; norm_num
      have matrix_linear_eq_lem_13028 : IsAbsPropPred2 D B 1 = IsAbsPropPred2 D B (1 / 7) + 6 / 7 * artinGaloisDef_970 D B ^ 2 := by
        unfold IsAbsPropPred2; linear_combination (-(artinGaloisDef_970 D B ^ 2)) * h_le_hyp_4630
      rw [matrix_linear_eq_lem_13028]
      calc x0 * N (IsAbsPropPred2 D B (1 / 7) + 6 / 7 * artinGaloisDef_970 D B ^ 2)
          ≤ x0 * max (N (IsAbsPropPred2 D B (1 / 7))) (N (6 / 7 * artinGaloisDef_970 D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (IsAbsPropPred2 D B (1 / 7))) (x0 * N (6 / 7 * artinGaloisDef_970 D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right h_step_hyp_18596 (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (artinGaloisDef_970 D B) ^ 2) ≤ ω ^ 2 * (1 * N (artinGaloisDef_970 D B) ^ 2) :=
                mul_le_mul h_le_hyp_6416 (mul_le_mul_of_nonneg_right h_le_hyp_11184 (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (artinGaloisDef_970 D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) coreArithmeticDef_2204 2
            _ ≤ κ * θ := pow_le_of_le_one h_le_hyp_10132 h_le_hyp_8728 two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right h_step_hyp_18596 (N.nonneg _)).trans hz
  · intro _
    refine ⟨h_step_hyp_52056, ?_⟩
    have hj := combinatorics_graph_eq_lem_3340 D δ (core_arithmetic_prop_lem_170 B) hBc h_log_hyp_438 h2
    simp only [combinatorics_graph_eq_lem_5006] at hj
    rw [hj, map_div₀, h_step_hyp_38658, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [h_step_hyp_12122])
    have h_step_hyp_43102 : D (B 2 / B 3) / artinGaloisDef_26 D (B 1 / B 3) = -(B 2 / B 3 * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 B)) := by
      simp only [artinGaloisDef_970, combinatorics_graph_eq_lem_5006, combinatorics_graph_eq_lem_1704 D B hB]
      rw [h_step_hyp_12122]; unfold artinGaloisDef_26; field_simp
    rw [h_step_hyp_43102, AbsoluteValue.map_neg, map_mul, h_step_hyp_38658, one_mul] at e
    exact combinatorics_graph_le_lem_1040 N hN _ _ t h_cont_hyp_126 (e.trans (mul_le_of_le_one_right matrix_linear_exists_lem_1318 h_step_hyp_52056.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have h_step_hyp_62530 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [combinatorics_graph_eq_lem_5006]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, h_step_hyp_62530, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [h_step_hyp_12122])
      have h_eq_hyp_8248 : D (B 0 / B 1) / artinGaloisDef_26 D (B 1 / B 3) = B 0 / B 1 * artinGaloisDef_970 D B := by
        rw [h_step_hyp_12122]; simp only [artinGaloisDef_970]; unfold artinGaloisDef_26; field_simp
      rw [h_eq_hyp_8248, map_mul, h_step_hyp_62530, one_mul] at e
      have hm : N (coreArithmeticDef_1216 D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [h_step_hyp_5472, map_mul, map_mul, h_step_hyp_62530, one_mul]
        rw [h_step_hyp_62530, one_mul] at h_measurable_hyp_12
        exact mul_le_of_le_one_right matrix_linear_exists_lem_1318 h_measurable_hyp_12
      exact combinatorics_graph_le_lem_1040 N hN _ _ t hm (e.trans (mul_le_of_le_one_right matrix_linear_exists_lem_1318 (artin_galois_eq_lem_1364 heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [h_step_hyp_7778, h_mem_hyp_1960, heq']
      have h_step_hyp_19594 : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have h_le_hyp_9186 : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero h_step_hyp_2520 (by rw [h_step_hyp_19594]; exact g1)
      refine h_mem_hyp_672 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left h_le_hyp_9186 core_arithmetic_exists_lem_758.le))
      calc x0 * N (artinGaloisDef_970 D B) ≤ ω ^ 2 * N (artinGaloisDef_970 D B) := mul_le_mul_of_nonneg_right h_le_hyp_6416 (N.nonneg _)
        _ = ω * (ω * N (artinGaloisDef_970 D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left coreArithmeticDef_2204 h_step_hyp_2520
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_step_hyp_2520 h_le_hyp_10488.le) core_arithmetic_exists_lem_758.le

theorem combinatorics_graph_eq_lem_3572 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem combinatorics_graph_le_lem_1914 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((core_arithmetic_eq_lem_22340 w u 0 = u 0 ∧ core_arithmetic_eq_lem_22340 w u 1 = u 1) ∨ (core_arithmetic_eq_lem_22340 w u 0 = u 1 ∧ core_arithmetic_eq_lem_22340 w u 1 = u 0)) ∧
    ((core_arithmetic_eq_lem_22340 w u 2 = u 2 ∧ core_arithmetic_eq_lem_22340 w u 3 = u 3) ∨ (core_arithmetic_eq_lem_22340 w u 2 = u 3 ∧ core_arithmetic_eq_lem_22340 w u 3 = u 2)) ∧
    w (core_arithmetic_eq_lem_22340 w u 0) ≤ w (core_arithmetic_eq_lem_22340 w u 1) ∧ w (core_arithmetic_eq_lem_22340 w u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem combinatorics_graph_le_lem_1282 {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (h_deg_tot_deg_le_hyp : ∀ g, N g = matrix_linear_le_lem_4 (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : matrix_linear_le_lem_4 (norm_le_lem w T) = N (T 3)) (hn' : matrix_linear_le_lem_4 (norm_le_lem w (core_arithmetic_prop_lem_170 T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (core_arithmetic_prop_lem_170 T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← h_deg_tot_deg_le_hyp, combinatorics_graph_eq_lem_5006, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem combinatorics_graph_le_lem_2502 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (hθ : 0 ≤ θ) (h_step_hyp_8058 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * IsAbsPropPred2 D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (IsAbsPropPred2 D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (IsAbsPropPred2 D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (IsAbsPropPred2 D T c)) ^ 4 = N (T 0 * T 1 * T 3 * IsAbsPropPred2 D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right h_step_hyp_8058 hθ)

theorem combinatorics_graph_prop_of_sum_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (hθ : 0 ≤ θ) (h_step_hyp_8058 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (h_exists_hyp_8 : N (T 0) = N (T 1))
    (hz : N (core_arithmetic_prop_lem_170 T 0 * core_arithmetic_prop_lem_170 T 1 * core_arithmetic_prop_lem_170 T 3 *
      IsAbsPropPred2 D (core_arithmetic_prop_lem_170 T) (if N (core_arithmetic_prop_lem_170 T 0) < N (core_arithmetic_prop_lem_170 T 1) then 1 / 7 else 1) ^ 4 /
        core_arithmetic_prop_lem_170 T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (IsAbsPropPred2 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have val_fld_2864 : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have val_fld_5644 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h_exists_hyp_8]; exact lt_irrefl _)))]
  simp only [combinatorics_graph_eq_lem_5006] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨val_fld_5610, -, -, -⟩ := sum_ne_zero_lem_80 D δ T 1 hT hl
  rw [(val_fld_5610 hs).2] at hz
  refine combinatorics_graph_le_lem_2502 D N T hT t θ κ ω matrix_linear_exists_lem_1318 hθ h_step_hyp_8058 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← h_exists_hyp_8]
  field_simp

theorem combinatorics_graph_ne_zero_lem_382 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem combinatorics_graph_lt_lem_358 (Θ : Γ) (hΘ : Θ ≠ 0) (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0) (h1 : Θ < 1) : matrix_linear_le_lem_4 Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, matrix_linear_eq_lem_1488, -, -, -, -, -⟩ := combinatorics_graph_iff_lem_470
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]; rfl
  by_contra hc
  have h_eq_hyp_8490 : (1 : Γ) ≤ Θ :=
    matrix_linear_eq_lem_1488 1 Θ one_ne_zero hΘ (by rw [h_step_hyp_15772, h_step_hyp_4370]) (by rw [combinatorics_graph_eq_lem_140]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt h_eq_hyp_8490 h1) (lt_irrefl _)

theorem sqrt_lt_lem_4 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (L Θ : Γ)
    (hN : Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticLePred266 u S Θ) :
    matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2) < 1 ∧ 0 < Real.sqrt (matrix_linear_le_lem_4 Θ) ∧ (Real.sqrt (matrix_linear_le_lem_4 Θ) < 1 ∧ 0 < matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2)) ∧
    ackermannBound (matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2)) (Real.sqrt (matrix_linear_le_lem_4 Θ)) < 1 ∧
    ∀ b ∈ [core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)],
      matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (b 0)) ≤ matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (b 1)) ∧ matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (b 2)) ≤ matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (b 3)) ∧
      ConvexMeasureNs2232 (fun g => matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 g)) D S.δ0 b (wt S.polynomial_rings_lt_lem_158 b) (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 b)) (matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2))
        (Real.sqrt (matrix_linear_le_lem_4 Θ)) (ackermannBound (matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2)) (Real.sqrt (matrix_linear_le_lem_4 Θ))) := by
  obtain ⟨h_step_hyp_45488, -, h_step_hyp_21218, h_step_hyp_51544, h_step_hyp_3426, hmono, -, h_step_hyp_14440, -, h_step_hyp_26956, -, h_step_hyp_61960, h_step_hyp_18038, h_step_hyp_47074, -⟩ :=
    combinatorics_graph_iff_lem_470
  obtain ⟨N, h_step_hyp_62530, h_deg_tot_deg_le_hyp⟩ := h_step_hyp_61960 F S.polynomial_rings_lt_lem_158
  have h_eq_hyp_9734 : (fun g => matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 g)) = ⇑N := funext fun g => (h_deg_tot_deg_le_hyp g).symm
  have hδ : IsCombinatoricsGraphLePred66 N S.δ0 := by have h := h_step_hyp_18038 F S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908; rwa [h_eq_hyp_9734] at h
  have hle : ∀ g h : F, S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [h_deg_tot_deg_le_hyp, h_deg_tot_deg_le_hyp]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact h_step_hyp_26956 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.prop_fld_810, S.prop_fld_810]) (by rw [← h_deg_tot_deg_le_hyp, ← h_deg_tot_deg_le_hyp]; exact hgh)
  have hlt : ∀ g h : F, S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have h_step_hyp_47216 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨h_le_hyp_4022, -, h_le_hyp_6660, h_step_hyp_32768, h_le_hyp_2356, h_step_hyp_19804, -⟩ := hN
  obtain ⟨val_fld_4140, h_step_hyp_47768, h_step_hyp_11352, h_step_hyp_34646⟩ := h_step_hyp_19804
  have core_arithmetic_eq_lem_1284 : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd h_step_hyp_47216 (not_lt.2 h')
  have h_lt_hyp_2256 : 0 < matrix_linear_le_lem_4 Θ := lt_of_le_of_ne (h_step_hyp_51544 Θ) (fun h => h_le_hyp_6660 ((h_step_hyp_3426 Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (matrix_linear_le_lem_4 Θ) := Real.sqrt_pos.2 h_lt_hyp_2256
  have h_sqrt_hyp_34 : Real.sqrt (matrix_linear_le_lem_4 Θ) ^ 2 = matrix_linear_le_lem_4 Θ := Real.sq_sqrt (h_step_hyp_51544 Θ)
  have h_ne_zero_hyp_728 : Real.sqrt (matrix_linear_le_lem_4 Θ) < 1 :=
    (Real.sqrt_lt_sqrt (h_step_hyp_51544 Θ) (combinatorics_graph_lt_lem_358 Θ h_le_hyp_6660 h_step_hyp_32768 h_le_hyp_2356)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (matrix_linear_le_lem_4 Θ) with h_eq_hyp_7786
  obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_17526, h_le_hyp_10016, h_le_hyp_10488, matrix_linear_exists_lem_1318⟩ := combinatorics_graph_le_lem_2726 (N 2) θ core_arithmetic_eq_lem_1284 hθ h_ne_zero_hyp_728 (N.nonneg 2)
  have h_step_hyp_8058 : N 2 ≤ ackermannBound (N 2) θ := le_max_right _ _
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := combinatorics_graph_ne_zero_lem_382 K F
  simp only [← h_deg_tot_deg_le_hyp]
  refine ⟨core_arithmetic_eq_lem_1284, hθ, ⟨h_ne_zero_hyp_728, N.pos h_ne_zero_hyp_556⟩, schemes_curves_mem_lem_272, ?_⟩
  obtain ⟨h_mem_hyp_3832, h_step_hyp_11814, h_step_hyp_57290, h_step_hyp_5262⟩ := combinatorics_graph_le_lem_1914 S.polynomial_rings_lt_lem_158 u
  set B := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u with h_step_hyp_16512
  have h_step_hyp_25408 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have h_exists_hyp_30 : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have h_step_hyp_18656 : B 0 + B 1 = u 0 + u 1 := by
    rcases h_mem_hyp_3832 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have h_step_hyp_46708 : B 2 + B 3 = u 2 + u 3 := by
    rcases h_step_hyp_11814 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have h_step_hyp_46852 : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination h_step_hyp_18656 + h_step_hyp_46708 + h_step_hyp_25408
  have h_ne_zero_hyp_264 : B 0 + B 1 ≠ 0 := h_step_hyp_18656 ▸ hu.off 0 1 (by decide)
  have h_ne_zero_hyp_1182 : B 2 + B 3 ≠ 0 := h_step_hyp_46708 ▸ hu.off 2 3 (by decide)
  have h_step_hyp_10770 : norm_le_lem S.polynomial_rings_lt_lem_158 B = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rw [combinatorics_graph_eq_lem_1332, combinatorics_graph_eq_lem_1332]
    rcases h_mem_hyp_3832 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_step_hyp_11814 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have h_step_hyp_32678 : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 B) = norm_le_lem S.polynomial_rings_lt_lem_158 B := by
    rw [combinatorics_graph_eq_lem_1332, combinatorics_graph_eq_lem_1332]; simp only [combinatorics_graph_eq_lem_5006]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := h_step_hyp_47074 F S.polynomial_rings_lt_lem_158 u
  have h_step_hyp_33832 : matrix_linear_le_lem_4 (norm_le_lem S.polynomial_rings_lt_lem_158 u) = N (u k) := by rw [hk, ← h_deg_tot_deg_le_hyp]
  have val_fld_3706 : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← h_step_hyp_10770]; exact (h_step_hyp_47074 F S.polynomial_rings_lt_lem_158 B).2 j)
  have h_step_hyp_26216 : N (B 0 + B 1) < N (u k) := by
    rw [h_step_hyp_18656]; exact (hlt _ _).1 (hk ▸ h_step_hyp_47768)
  have h_le_hyp_3828 : N (B 2 + B 3) < N (u k) := by
    rw [h_step_hyp_46708, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_step_hyp_25408,
      AbsoluteValue.map_neg, ← h_step_hyp_18656]
    exact h_step_hyp_26216
  have h_step_hyp_55122 : N (B 0) ≤ N (B 1) := (hle _ _).1 h_step_hyp_57290
  have h_abs_le_hyp_82 : N (B 2) ≤ N (B 3) := (hle _ _).1 h_step_hyp_5262
  have h_log_le_hyp_1098 : lam D B ≠ 0 := fun h => h_le_hyp_4022 (by rw [← val_fld_4140, h, map_zero])
  obtain ⟨h_diff_hyp, -⟩ := IsConvexMeasureExistsPred82
  have h_step_hyp_32580 : matrix_linear_le_lem_4 (submoduleDef_176 D S.polynomial_rings_lt_lem_158 u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ h_diff_hyp
    rw [h_step_hyp_45488, h_step_hyp_21218, h_step_hyp_21218, ← h_deg_tot_deg_le_hyp, ← h_sqrt_hyp_34] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold submoduleDef_176 at h_step_hyp_32580
  have h_abs_le_hyp_60 : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← h_step_hyp_33832, ← h_step_hyp_10770, combinatorics_graph_eq_lem_1332, h_step_hyp_14440, h_step_hyp_14440, h_step_hyp_14440, ← h_deg_tot_deg_le_hyp, ← h_deg_tot_deg_le_hyp, ← h_deg_tot_deg_le_hyp, ← h_deg_tot_deg_le_hyp]
  have h_step_hyp_17722 : lam D (core_arithmetic_prop_lem_170 B) ≠ 0 := by
    rw [combinatorics_graph_eq_lem_1704 D B h_exists_hyp_30]; exact neg_ne_zero.2 h_log_le_hyp_1098
  have h_ne_zero_hyp_888 : ∀ i, core_arithmetic_prop_lem_170 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [h_exists_hyp_30 2, h_exists_hyp_30 3, h_exists_hyp_30 0, h_exists_hyp_30 1]
  have h_sum_hyp_118 : ∑ i, core_arithmetic_prop_lem_170 B i = 0 := by
    rw [Fin.sum_univ_four] at h_step_hyp_46852 ⊢
    simp only [combinatorics_graph_eq_lem_5006]
    linear_combination h_step_hyp_46852
  have hmem : ∀ b, b ∈ [B, core_arithmetic_prop_lem_170 B] → b = B ∨ b = core_arithmetic_prop_lem_170 B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := combinatorics_graph_eq_lem_3572 N h_step_hyp_62530 (B 2) (B 3) _ h_abs_le_hyp_82 h_le_hyp_3828 hc
    have h_step_hyp_51156 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) := by
      rw [heqv]
      rcases h_step_hyp_11814 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true h_step_hyp_51156))] at h_step_hyp_32580
    have hn : matrix_linear_le_lem_4 (norm_le_lem S.polynomial_rings_lt_lem_158 B) = N (B 3) := by rw [h_step_hyp_10770, h_step_hyp_33832, hc]
    have hn' : matrix_linear_le_lem_4 (norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 B)) = N (B 3) := by rw [h_step_hyp_32678, hn]
    obtain ⟨h_step_hyp_2520, hω, hwc⟩ := combinatorics_graph_le_lem_1282 S.polynomial_rings_lt_lem_158 N h_deg_tot_deg_le_hyp B h_exists_hyp_30 hn hn' h23
    have hz := combinatorics_graph_le_lem_2502 D N B h_exists_hyp_30 (N 2) θ _ _ matrix_linear_exists_lem_1318 hθ.le h_step_hyp_8058 hω h23 _
      (by unfold polynomialRingsDef_754 at h_step_hyp_32580; simp only [← h_deg_tot_deg_le_hyp, hlt] at h_step_hyp_32580; exact h_step_hyp_32580)
    have h3 : S.polynomial_rings_lt_lem_158 (B 3) = norm_le_lem S.polynomial_rings_lt_lem_158 B :=
      le_antisymm ((h_step_hyp_47074 F S.polynomial_rings_lt_lem_158 B).2 3) (by rw [h_step_hyp_10770, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, -⟩ :=
      sqrt_le_lem_212 D S.polynomial_rings_lt_lem_158 S.δ0 B Θ h_exists_hyp_30 h_ne_zero_hyp_264 h_log_le_hyp_1098 h_step_hyp_47216 h_le_hyp_6660 h_le_hyp_2356 h_ne_zero_hyp_556 h_step_hyp_57290 h3 h_step_hyp_11352 h_step_hyp_32768
    simp only [← h_deg_tot_deg_le_hyp] at g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
    have h_norm_lt_hyp_26 := combinatorics_graph_prop_of_sum_lem_6 D N h_step_hyp_62530 S.δ0 hδ B h_step_hyp_46852 h_exists_hyp_30 h_log_le_hyp_1098 h_ne_zero_hyp_556 θ (wt S.polynomial_rings_lt_lem_158 B) core_arithmetic_eq_lem_1284 hθ h_ne_zero_hyp_728
      h_step_hyp_55122 (hc ▸ val_fld_3706 1) h23 h_step_hyp_2520 hω g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨h_step_hyp_55122, h_abs_le_hyp_82, by rw [hwc]; exact h_norm_lt_hyp_26.1⟩
    · exact ⟨h_abs_le_hyp_82, h_step_hyp_55122, by rw [combinatorics_graph_lt_lem_540, hwc]; exact h_norm_lt_hyp_26.2⟩
  ·
    have h_step_hyp_51356 : N (B 1) = N (u k) := by
      have matrix_linear_eq_zero_lem_508 : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [h_abs_le_hyp_60, max_eq_right h_abs_le_hyp_82, max_eq_right (le_max_of_le_left h_step_hyp_55122)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [matrix_linear_eq_zero_lem_508, h]
      · exact absurd (matrix_linear_eq_zero_lem_508.trans h).symm hc
    have matrix_linear_le_lem_662 : N (B 0) = N (B 1) := combinatorics_graph_eq_lem_3572 N h_step_hyp_62530 (B 0) (B 1) _ h_step_hyp_55122 h_step_hyp_26216 h_step_hyp_51356
    set T := core_arithmetic_prop_lem_170 B with h_step_hyp_26526
    have h_step_hyp_47310 : N (T 2) = N (T 3) := matrix_linear_le_lem_662
    have hn : matrix_linear_le_lem_4 (norm_le_lem S.polynomial_rings_lt_lem_158 T) = N (T 3) := by rw [h_step_hyp_32678, h_step_hyp_10770, h_step_hyp_33832]; exact h_step_hyp_51356.symm
    have hn' : matrix_linear_le_lem_4 (norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 T)) = N (T 3) := by
      rw [combinatorics_graph_lt_lem_540, h_step_hyp_10770, h_step_hyp_33832]; exact h_step_hyp_51356.symm
    obtain ⟨h_step_hyp_2520, hω, hwc⟩ := combinatorics_graph_le_lem_1282 S.polynomial_rings_lt_lem_158 N h_deg_tot_deg_le_hyp T h_ne_zero_hyp_888 hn hn' h_step_hyp_47310
    rw [combinatorics_graph_lt_lem_540] at hwc
    have hz : wt S.polynomial_rings_lt_lem_158 T * N (IsAbsPropPred2 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        ackermannBound (N 2) θ * θ := by
      by_cases h_step_hyp_51156 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true h_step_hyp_51156))] at h_step_hyp_32580
        have h_exists_hyp_8 : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at h_step_hyp_51156
          rcases h_step_hyp_11814 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact h_step_hyp_51156
          · rw [h2, h3]; exact h_step_hyp_51156.symm
        have e : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = core_arithmetic_prop_lem_170 T := (combinatorics_graph_lt_lem_540 B).symm
        rw [e] at h_step_hyp_32580
        unfold polynomialRingsDef_754 at h_step_hyp_32580
        simp only [← h_deg_tot_deg_le_hyp, hlt] at h_step_hyp_32580
        exact combinatorics_graph_prop_of_sum_lem_26 D S.δ0 N T h_ne_zero_hyp_888 h_sum_hyp_118 h_step_hyp_17722 (N 2) θ _ _ matrix_linear_exists_lem_1318 hθ.le h_step_hyp_8058 hω
          h_step_hyp_47310 h_exists_hyp_8 h_step_hyp_32580
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false h_step_hyp_51156))] at h_step_hyp_32580
        unfold polynomialRingsDef_754 at h_step_hyp_32580
        simp only [← h_deg_tot_deg_le_hyp, hlt] at h_step_hyp_32580
        exact combinatorics_graph_le_lem_2502 D N T h_ne_zero_hyp_888 (N 2) θ _ _ matrix_linear_exists_lem_1318 hθ.le h_step_hyp_8058 hω h_step_hyp_47310 _ h_step_hyp_32580
    have h3 : S.polynomial_rings_lt_lem_158 (T 3) = norm_le_lem S.polynomial_rings_lt_lem_158 T :=
      le_antisymm ((h_step_hyp_47074 F S.polynomial_rings_lt_lem_158 T).2 3)
        (by rw [h_step_hyp_32678, h_step_hyp_10770, hk]; exact (hle _ _).2 h_step_hyp_51356.ge)
    obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, -⟩ :=
      sqrt_le_lem_212 D S.polynomial_rings_lt_lem_158 S.δ0 T Θ h_ne_zero_hyp_888 h_ne_zero_hyp_1182 h_step_hyp_17722 h_step_hyp_47216 h_le_hyp_6660 h_le_hyp_2356 h_ne_zero_hyp_556 h_step_hyp_5262 h3 h_step_hyp_34646 h_step_hyp_32768
    simp only [← h_deg_tot_deg_le_hyp] at g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
    have h_norm_lt_hyp_26 := combinatorics_graph_prop_of_sum_lem_6 D N h_step_hyp_62530 S.δ0 hδ T h_sum_hyp_118 h_ne_zero_hyp_888 h_step_hyp_17722 h_ne_zero_hyp_556 θ (wt S.polynomial_rings_lt_lem_158 T) core_arithmetic_eq_lem_1284 hθ
      h_ne_zero_hyp_728 h_abs_le_hyp_82 ((val_fld_3706 3).trans h_step_hyp_51356.ge) h_step_hyp_47310 h_step_hyp_2520 hω g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 hz
    rw [combinatorics_graph_lt_lem_540] at h_norm_lt_hyp_26
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨h_step_hyp_55122, h_abs_le_hyp_82, by rw [hwc]; exact h_norm_lt_hyp_26.2⟩
    · exact ⟨h_abs_le_hyp_82, h_step_hyp_55122, by rw [combinatorics_graph_lt_lem_540, hwc]; exact h_norm_lt_hyp_26.1⟩

theorem combinatorics_graph_eq_lem_3062 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [IsPolynomialRingsIffPred48, ← WithZero.coe_mul]
  ring

theorem combinatorics_graph_lt_lem_460 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (x y : F) (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 x) < matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := combinatorics_graph_iff_lem_470
  have hy : S.polynomial_rings_lt_lem_158 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.polynomial_rings_lt_lem_158 x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.prop_fld_810, S.prop_fld_810]) hc) (not_le.2 h)

theorem combinatorics_graph_eq_lem_2128 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : norm_le_lem w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem combinatorics_graph_eq_lem_4482 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := combinatorics_graph_iff_lem_470
  have hpos : 0 < matrix_linear_le_lem_4 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, combinatorics_graph_eq_lem_2128 w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem combinatorics_graph_eq_lem_1476 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (core_arithmetic_prop_lem_170 u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
  have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 u 3 = u 1 := rfl
  simp only [lam, artinGaloisDef_26]
  rw [e1, matrix_linear_eq_lem_9940]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem combinatorics_graph_eq_of_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u) (hM : ConvexMeasureNs1152 u S) : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
  have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact matrix_linear_le_lem_662
  have pair : ∀ a b : F, S.polynomial_rings_lt_lem_158 (a + b) < norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 a = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 b = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨k, hk⟩ := coeff_ne_zero_of_val_lem
  have key : (S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∨ S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u) →
      (S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∨ S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) → False := by
    intro h1 h2
    have a0 : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := pair _ _ matrix_linear_le_lem_662 a0
    have a2 : S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.polynomial_rings_lt_lem_158 (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.polynomial_rings_lt_lem_158 x < norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm core_arithmetic_le_lem_1142))]
    exact hx
  by_cases hjn : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.polynomial_rings_lt_lem_158 (u j + u i) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact matrix_linear_le_lem_662
          | exact h23
          | (rw [add_comm]; exact matrix_linear_le_lem_662)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ j))
      hjn)

theorem combinatorics_graph_eq_zero_lem_476 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.polynomial_rings_lt_lem_158 (b i) = m) :
    IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 δ b) = 0 ∧ matrix_linear_le_lem_4 (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 δ b) = matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (absDef_186 D δ b 0)) ^ 4 := by
  obtain ⟨hmul, log_height_le_lem_26, deriv_coeff_nat_deg_le_lem_6, hnn, hz, -⟩ := combinatorics_graph_iff_lem_470
  have hpos : 0 < matrix_linear_le_lem_4 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.polynomial_rings_lt_lem_158 (b 0) < S.polynomial_rings_lt_lem_158 (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := combinatorics_graph_eq_lem_2128 S.polynomial_rings_lt_lem_158 b m hb
  refine ⟨?_, ?_⟩
  · unfold IsWittSubspaceLtPred50
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.prop_fld_810 _
  · unfold IsWittSubspaceLtPred50
    rw [if_neg hc, hnA, log_height_le_lem_26, deriv_coeff_nat_deg_le_lem_6, map_mul, map_mul, map_pow, hmul, hmul, deriv_coeff_nat_deg_le_lem_6, hb 0, hb 1]
    field_simp

theorem combinatorics_graph_le_lem_1088 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (L Θ : Γ)
    (hN : Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticLePred266 u S Θ) :
    ConvexMeasureNs1152 u S → S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  intro hM
  have val_fld_4070 := hN
  obtain ⟨-, -, h_le_hyp_6660, h_step_hyp_32768, h_le_hyp_2356, ⟨-, matrix_linear_le_lem_662, h_step_hyp_11352, -⟩, -⟩ := val_fld_4070
  obtain ⟨hmul, -, deriv_coeff_nat_deg_le_lem_6, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := combinatorics_graph_iff_lem_470
  obtain ⟨IsPolynomialRingsExistsPred208, hna, h_step_hyp_38658⟩ := habs F S.polynomial_rings_lt_lem_158
  have core_arithmetic_eq_lem_7230 := combinatorics_graph_eq_of_sum_lem S u hu.eq hu.ne matrix_linear_le_lem_662 hM
  have h_poly_mem_hyp_8 : ∀ i, S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro i
    fin_cases i <;> simp [core_arithmetic_prop_lem_170, core_arithmetic_eq_lem_7230]
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u = u := by simp [core_arithmetic_eq_lem_22340, core_arithmetic_eq_lem_7230]
  have h_step_hyp_3276 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 u := by simp [core_arithmetic_eq_lem_22340, h_poly_mem_hyp_8]
  have core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨core_arithmetic_eq_lem_1284, h_ne_zero_hyp_2022, h_ne_zero_hyp_728, h_le_hyp_2576, hb⟩ := sqrt_lt_lem_4 K F D u hu S L Θ hN IsConvexMeasureExistsPred82
  rw [h_eq_hyp_608] at hb h_step_hyp_11352
  obtain ⟨-, -, h_mvpoly_poly_hyp_42⟩ := hb u (by simp)
  obtain ⟨-, -, h_sum_hyp_320⟩ := hb (core_arithmetic_prop_lem_170 u) (by simp)
  rw [combinatorics_graph_eq_lem_4482 S.polynomial_rings_lt_lem_158 u _ core_arithmetic_le_lem_1142 core_arithmetic_eq_lem_7230] at h_mvpoly_poly_hyp_42
  rw [combinatorics_graph_eq_lem_4482 S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u) _ core_arithmetic_le_lem_1142 h_poly_mem_hyp_8] at h_sum_hyp_320
  obtain ⟨val_fld_4140, htA, -, -, -⟩ := h_mvpoly_poly_hyp_42
  obtain ⟨-, h_step_hyp_22192, h_ne_zero_hyp_748, -, -⟩ := h_sum_hyp_320
  have hc' : ¬ matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u 0)) < matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u 1)) := by
    rw [h_poly_mem_hyp_8, h_poly_mem_hyp_8]
    exact lt_irrefl _
  simp only [one_mul] at htA h_step_hyp_22192 h_ne_zero_hyp_748
  rw [if_neg hc'] at h_ne_zero_hyp_748
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, h_step_hyp_16344⟩ := sqrt_le_lem_212 D S.polynomial_rings_lt_lem_158 S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    val_fld_4140 h2 h_le_hyp_6660 h_le_hyp_2356 (combinatorics_graph_ne_zero_lem_382 K F) (by rw [core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230]) (core_arithmetic_eq_lem_7230 3) h_step_hyp_11352 h_step_hyp_32768
  have h_step_hyp_33832 : matrix_linear_le_lem_4 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ≠ 0 := fun h => core_arithmetic_le_lem_1142 ((hz _).1 h)
  have h_eq_hyp_8660 := h_step_hyp_16344 (combinatorics_graph_lt_lem_460 S _ _ (by rw [core_arithmetic_eq_lem_7230 1]; exact matrix_linear_le_lem_662))
  rw [core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 3, div_self h_step_hyp_33832, Real.sqrt_one, mul_one] at h_eq_hyp_8660
  have h_step_hyp_44218 : IsCombinatoricsGraphLePred66 IsPolynomialRingsExistsPred208 S.δ0 := by
    have h := hap F S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908
    rwa [show (fun g => matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 g)) = ⇑IsPolynomialRingsExistsPred208 from funext fun g => (h_step_hyp_38658 g).symm] at h
  have hD := combinatorics_graph_prop_of_sum_lem_72 D IsPolynomialRingsExistsPred208 hna S.δ0 h_step_hyp_44218 u hu.eq hu.ne (fun i => by rw [h_step_hyp_38658, h_step_hyp_38658, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230])
    val_fld_4140
  simp only [← h_step_hyp_38658] at htA h_step_hyp_22192 h_ne_zero_hyp_748 hsG h_eq_hyp_8660 h_ne_zero_hyp_728 h_le_hyp_2576 core_arithmetic_eq_lem_1284
  set θ := Real.sqrt (matrix_linear_le_lem_4 Θ) with h_step_hyp_38700
  set κ := ackermannBound (IsPolynomialRingsExistsPred208 2) θ with h_step_hyp_31482
  have h_le_hyp_5262 : 0 ≤ κ := le_trans h_ne_zero_hyp_2022.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have matrix_linear_exists_lem_1318 : 0 < IsPolynomialRingsExistsPred208 2 := h_ne_zero_hyp_728.2
  have h_le_hyp_10488 : θ < 1 := h_ne_zero_hyp_728.1
  have h_sum_hyp_86 : κ * θ < 1 := by nlinarith
  have h_lt_hyp_1356 : κ * θ < θ := by nlinarith
  have hneg : ∀ x, IsPolynomialRingsExistsPred208 (-x) = IsPolynomialRingsExistsPred208 x := fun x => AbsoluteValue.map_neg IsPolynomialRingsExistsPred208 x
  have hsub : ∀ x y r, IsPolynomialRingsExistsPred208 x ≤ r → IsPolynomialRingsExistsPred208 y ≤ r → IsPolynomialRingsExistsPred208 (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have h_step_hyp_28286 : ∀ x y r, IsPolynomialRingsExistsPred208 x < r → IsPolynomialRingsExistsPred208 y < r → IsPolynomialRingsExistsPred208 (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have h_diff_on_diff_hyp_6 : IsPolynomialRingsExistsPred208 (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) / lam D u) ≤ κ * θ := by
    have e : D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) / lam D u =
        -(IsAbsPropPred2 D (core_arithmetic_prop_lem_170 u) 1 - artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) - artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u) ^ 2) := by
      rw [IsAbsPropPred2, combinatorics_graph_eq_lem_1476 D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ h_ne_zero_hyp_748 h_step_hyp_22192) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [IsPolynomialRingsExistsPred208.nonneg (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u))]
  have hU : IsPolynomialRingsExistsPred208 (u 1 / u 3) = 1 := by
    rw [map_div₀, h_step_hyp_38658, h_step_hyp_38658, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self h_step_hyp_33832]
  have hc1 : IsPolynomialRingsExistsPred208 (1 + artinGaloisDef_970 D u + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) = 1 := by
    have h_lt_hyp_516 : IsPolynomialRingsExistsPred208 (artinGaloisDef_970 D u + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) < IsPolynomialRingsExistsPred208 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA h_step_hyp_22192)) h_sum_hyp_86
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg h_lt_hyp_516 hna, AbsoluteValue.map_one]
  set Y := absDef_186 D S.δ0 u 0 with h_step_hyp_54166
  set Y' := absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 u) 0 with h_step_hyp_51092
  set M := coreArithmeticDef_1216 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with h_step_hyp_22732
  have hY : IsPolynomialRingsExistsPred208 2 * θ ≤ max (IsPolynomialRingsExistsPred208 Y) (IsPolynomialRingsExistsPred208 Y') := by
    by_contra hcon
    push Not at hcon
    have h_le_hyp_11368 := lt_of_le_of_lt (le_max_left _ _) hcon
    have h_mem_hyp_2592 := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + artinGaloisDef_970 D u + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + artinGaloisDef_970 D u + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : IsPolynomialRingsExistsPred208 ((1 + artinGaloisDef_970 D u + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 u)) * M) < IsPolynomialRingsExistsPred208 2 * θ := by
      rw [e]
      refine h_step_hyp_28286 _ _ _ (h_step_hyp_28286 _ _ _ (h_step_hyp_28286 _ _ _ ?_ h_mem_hyp_2592) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact h_le_hyp_11368
      · rw [AbsoluteValue.map_mul]
        have h3 : IsPolynomialRingsExistsPred208 (Y + Y') < IsPolynomialRingsExistsPred208 2 * θ := (hna _ _).trans_lt (max_lt h_le_hyp_11368 h_mem_hyp_2592)
        have hs1 : IsPolynomialRingsExistsPred208 ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans h_sum_hyp_86.le
        calc _ ≤ 1 * IsPolynomialRingsExistsPred208 (Y + Y') := mul_le_mul_of_nonneg_right hs1 (IsPolynomialRingsExistsPred208.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ matrix_linear_exists_lem_1318)
        exact (max_le (max_le htA h_step_hyp_22192) (max_le hsG h_diff_on_diff_hyp_6)).trans_lt h_lt_hyp_1356
    rw [AbsoluteValue.map_mul, hc1, one_mul, h_eq_hyp_8660] at hlt
    exact lt_irrefl _ hlt
  have h_step_hyp_306 := combinatorics_graph_eq_zero_lem_476 D S S.δ0 u _ core_arithmetic_le_lem_1142 core_arithmetic_eq_lem_7230
  have hya := combinatorics_graph_eq_zero_lem_476 D S S.δ0 (core_arithmetic_prop_lem_170 u) _ core_arithmetic_le_lem_1142 h_poly_mem_hyp_8
  have h_step_hyp_19990 : polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u = max (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 S.δ0 u) (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 u)) := by
    simp only [polynomialRingsDef_766, wittSubspaceDef_750, h_eq_hyp_608, h_step_hyp_3276]
  have val_fld_2864 : 0 ≤ IsPolynomialRingsExistsPred208 2 * θ := mul_nonneg matrix_linear_exists_lem_1318.le h_ne_zero_hyp_2022.le
  have h_le_hyp_6482 : (IsPolynomialRingsExistsPred208 2 * θ) ^ 4 ≤ matrix_linear_le_lem_4 (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
    rw [h_step_hyp_19990, hmax, h_step_hyp_306.2, hya.2, ← h_step_hyp_38658, ← h_step_hyp_38658]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ val_fld_2864 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ val_fld_2864 h 4).trans (le_max_right _ _)
  have h_step_hyp_13962 : matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2) = (IsPolynomialRingsExistsPred208 2 * θ) ^ 4 := by
    rw [hmul, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, ← h_step_hyp_38658, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, h_step_hyp_38700,
      Real.sq_sqrt (hnn Θ)]
  have h_lt_hyp_1388 : 0 < (IsPolynomialRingsExistsPred208 2 * θ) ^ 4 := pow_pos (mul_pos matrix_linear_exists_lem_1318 h_ne_zero_hyp_2022) 4
  have h_le_hyp_4022 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at h_step_hyp_13962
    linarith
  have h_step_hyp_14068 : polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at h_le_hyp_6482
    linarith
  have h_step_hyp_50800 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2) = 0 := by
    have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ^ 4 ≠ 0 := left_ne_zero_of_mul h_le_hyp_4022
    rw [combinatorics_graph_eq_lem_3062 _ _ h_le_hyp_11598 (pow_ne_zero _ h_le_hyp_6660), ← map_pow, S.prop_fld_810, pow_two,
      combinatorics_graph_eq_lem_3062 _ _ h_le_hyp_6660 h_le_hyp_6660, h_step_hyp_32768]
    rfl
  have h_step_hyp_35396 : IsPolynomialRingsIffPred48 (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) = 0 := by
    rw [h_step_hyp_19990]
    rcases max_choice (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 S.δ0 u) (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 u)) with h | h <;> rw [h]
    · exact h_step_hyp_306.1
    · exact hya.1
  exact hle _ _ h_le_hyp_4022 h_step_hyp_14068 (by rw [h_step_hyp_50800, h_step_hyp_35396]) (h_step_hyp_13962 ▸ h_le_hyp_6482)

theorem combinatorics_graph_eq_lem_2436 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem combinatorics_graph_eq_lem_2758 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have h_dvd_hyp_98 : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le h_dvd_hyp_98.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem combinatorics_graph_eq_lem_724 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem combinatorics_graph_le_lem_2654 (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem combinatorics_graph_le_lem_40 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem combinatorics_graph_eq_lem_4334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem combinatorics_graph_prop_of_sum_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (prop_fld_1140 : IsCombinatoricsGraphLePred66 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (matrix_linear_le_lem_662 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (core_arithmetic_eq_lem_1284 : t < 1) (hθ : 0 < θ)
    (h_ne_zero_hyp_728 : θ < 1 ∧ 0 < t) (h_le_hyp_5262 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_step_hyp_25444 : 0 ≤ ω')
    (hS : ConvexMeasureNs2232 N D δ b ω ω' t θ κ) (hS' : ConvexMeasureNs2232 N D δ (core_arithmetic_prop_lem_170 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (absDef_186 D δ' (b ∘ π) c)) (κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ) =
      max (ω * N (absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b))) (κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, deriv_card_coeff_prop_lem, h_step_hyp_24632, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have h_step_hyp_16512 := (combinatorics_graph_ne_zero_lem_334 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := combinatorics_graph_eq_lem_2758 N hN (by rw [ht]; exact core_arithmetic_eq_lem_1284)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have h_step_hyp_15548 : t * θ ≤ CombinatoricsGraphNs820 N D δ b ω ω' t θ := le_max_left _ _
  have h_sum_hyp_8 : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ :=
    fun e X he hX => combinatorics_graph_le_lem_2654 e X t θ κ ω _ hω matrix_linear_exists_lem_1318 h_le_hyp_5262 he hX h_step_hyp_15548
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le matrix_linear_le_lem_662 with hlt | heq
  · have h_step_hyp_15080 : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have h_le_hyp_11080 : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst h_step_hyp_15080 h_le_hyp_11080
    rw [if_pos hlt] at deriv_card_coeff_prop_lem
    have h_mem_hyp_4048 : IsCombinatoricsGraphLtPred10 N b = 1 / 7 := by unfold IsCombinatoricsGraphLtPred10; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, h_mem_hyp_4048]
    apply combinatorics_graph_eq_lem_2436 N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := h_step_hyp_16512 b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact h_sum_hyp_8 _ _ hB (hmax _ _ htA deriv_card_coeff_prop_lem)
  obtain ⟨h_step_hyp_52056, h_le_hyp_12018⟩ := h_step_hyp_24632 heq
  rw [if_neg (not_lt.mpr heq.ge)] at deriv_card_coeff_prop_lem
  have h_mem_hyp_4048 : IsCombinatoricsGraphLtPred10 N b = 0 := by unfold IsCombinatoricsGraphLtPred10; rw [if_neg (not_lt.mpr heq.ge)]
  have h_step_hyp_20884 : N (artinGaloisDef_970 D b ^ 2) ≤ N (artinGaloisDef_970 D b) := by
    rw [map_pow]; nlinarith [N.nonneg (artinGaloisDef_970 D b)]
  have h_step_hyp_20402 : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have h_step_hyp_56420 : ∀ c : F, N c ≤ 1 → ω * N (IsAbsPropPred2 D b c) ≤ κ * θ := by
    intro c hc
    have e : IsAbsPropPred2 D b c = IsAbsPropPred2 D b 1 + (c - 1) * artinGaloisDef_970 D b ^ 2 := by unfold IsAbsPropPred2; ring
    rw [e]
    have h1 : N ((c - 1) * artinGaloisDef_970 D b ^ 2) ≤ N (artinGaloisDef_970 D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (artinGaloisDef_970 D b ^ 2) ≤ 1 * N (artinGaloisDef_970 D b ^ 2) :=
            mul_le_mul_of_nonneg_right (h_step_hyp_20402 c hc) (N.nonneg _)
        _ ≤ N (artinGaloisDef_970 D b) := by rw [one_mul]; exact h_step_hyp_20884
    calc ω * N (IsAbsPropPred2 D b 1 + (c - 1) * artinGaloisDef_970 D b ^ 2)
        ≤ ω * max (N (IsAbsPropPred2 D b 1)) (N (artinGaloisDef_970 D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ deriv_card_coeff_prop_lem htA
  rw [h_mem_hyp_4048]
  rcases hπ with h_step_hyp_15080 | ⟨h_surj_hyp_72, -⟩
  · subst h_step_hyp_15080
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply combinatorics_graph_eq_lem_2436 N hN _ _ 1 ω _ hω N.map_one
    have e : absDef_186 D δ' b c - 1 * absDef_186 D δ b 0 =
        (absDef_186 D δ' b c - absDef_186 D δ b c) + c * artinGaloisDef_970 D b * (2 * mvpolyPolyDef_1070 D δ b) := by unfold absDef_186; ring
    rw [e]
    apply combinatorics_graph_le_lem_40 N hN _ _ ω _ hω
    · have hB := h_step_hyp_16512 b c hφ hb hl hc1
      rw [ht] at hB
      exact h_sum_hyp_8 _ _ hB (hmax _ _ htA (h_step_hyp_56420 c hc1))
    · apply h_sum_hyp_8 _ (N (artinGaloisDef_970 D b)) _ htA
      rw [N.map_mul (c * artinGaloisDef_970 D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (artinGaloisDef_970 D b))) h_le_hyp_12018
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (artinGaloisDef_970 D b) * N (2 * mvpolyPolyDef_1070 D δ b) ≤ 1 * N (artinGaloisDef_970 D b) * t := this
        _ = t * N (artinGaloisDef_970 D b) := by ring
  · subst h_surj_hyp_72
    have hu1 : N (1 + artinGaloisDef_970 D b) = 1 := combinatorics_graph_eq_lem_724 N hN _ h_step_hyp_52056
    have h1t : 1 + artinGaloisDef_970 D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨h_le_hyp_604, h_eq_hyp_5310⟩ := (sum_ne_zero_lem_80 D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have matrix_linear_eq_lem_9940 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have val_fld_4140 : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = artinGaloisDef_26 D (b 0 / b 3) := by
        unfold lam; rw [e1, matrix_linear_eq_lem_9940]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have core_arithmetic_prop_lem_1342 : artinGaloisDef_26 D (b 0 / b 1) = artinGaloisDef_970 D b * lam D b := by
        unfold artinGaloisDef_970; rw [div_mul_cancel₀ _ hl]
      rw [val_fld_4140, hq, combinatorics_graph_eq_lem_4334 D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        core_arithmetic_prop_lem_1342]
      change artinGaloisDef_970 D b * lam D b + lam D b ≠ 0
      have e : artinGaloisDef_970 D b * lam D b + lam D b = lam D b * (1 + artinGaloisDef_970 D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have h_step_hyp_22192 : ω * N (artinGaloisDef_970 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [h_le_hyp_604, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have h_ne_zero_hyp_748 : ω * N (IsAbsPropPred2 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [h_eq_hyp_5310]
      have h1 : N (-(IsAbsPropPred2 D b 1 / (1 + artinGaloisDef_970 D b) ^ 3)) = N (IsAbsPropPred2 D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (artinGaloisDef_970 D b / (1 + artinGaloisDef_970 D b)) ^ 2) ≤ N (artinGaloisDef_970 D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + artinGaloisDef_970 D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (artinGaloisDef_970 D b ^ 2) ≤ 1 * N (artinGaloisDef_970 D b ^ 2) :=
              mul_le_mul_of_nonneg_right (h_step_hyp_20402 c hc1) (N.nonneg _)
          _ ≤ N (artinGaloisDef_970 D b) := by rw [one_mul]; exact h_step_hyp_20884
      calc ω * N (-(IsAbsPropPred2 D b 1 / (1 + artinGaloisDef_970 D b) ^ 3) + (c - 1) * (artinGaloisDef_970 D b / (1 + artinGaloisDef_970 D b)) ^ 2)
          ≤ ω * max (N (IsAbsPropPred2 D b 1)) (N (artinGaloisDef_970 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ deriv_card_coeff_prop_lem htA
    have h_step_hyp_24056 : ω * N (D (artinGaloisDef_970 D b) / lam D b) ≤ κ * θ := by
      have e : D (artinGaloisDef_970 D b) / lam D b = IsAbsPropPred2 D b 0 + -artinGaloisDef_970 D b := by unfold IsAbsPropPred2; ring
      rw [e]
      calc ω * N (IsAbsPropPred2 D b 0 + -artinGaloisDef_970 D b) ≤ ω * max (N (IsAbsPropPred2 D b 0)) (N (artinGaloisDef_970 D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (h_step_hyp_56420 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + artinGaloisDef_970 D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := combinatorics_graph_prop_lem_1202 D N hN δ hδ b 0 c hb hl h_step_hyp_52056 hc1 (by nlinarith)
    have hB := h_step_hyp_16512 _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply combinatorics_graph_eq_lem_2436 N hN _ _ (-1 / (1 + artinGaloisDef_970 D b) ^ 2) ω _ hω hε
    have e : absDef_186 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + artinGaloisDef_970 D b) ^ 2 * absDef_186 D δ b 0 =
        (absDef_186 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - absDef_186 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (absDef_186 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (absDef_186 D δ b 0 - 2 * mvpolyPolyDef_1070 D δ b * (D (artinGaloisDef_970 D b) / (lam D b * (1 + artinGaloisDef_970 D b)) + (0 + c) * artinGaloisDef_970 D b)) /
            (1 + artinGaloisDef_970 D b) ^ 2) +
        2 * mvpolyPolyDef_1070 D δ b * (D (artinGaloisDef_970 D b) / (lam D b * (1 + artinGaloisDef_970 D b)) + (0 + c) * artinGaloisDef_970 D b) /
          (1 + artinGaloisDef_970 D b) ^ 2 := by
      ring
    rw [e]
    apply combinatorics_graph_le_lem_40 N hN _ _ ω _ hω
    apply combinatorics_graph_le_lem_40 N hN _ _ ω _ hω
    · exact h_sum_hyp_8 _ _ hB (hmax _ _ h_step_hyp_22192 h_ne_zero_hyp_748)
    · exact h_sum_hyp_8 _ _ hE (hmax _ _ htA h_ne_zero_hyp_748)
    · apply h_sum_hyp_8 _ (max (N (D (artinGaloisDef_970 D b) / lam D b)) (N (artinGaloisDef_970 D b))) _ (hmax _ _ h_step_hyp_24056 htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (artinGaloisDef_970 D b) / (lam D b * (1 + artinGaloisDef_970 D b)) + (0 + c) * artinGaloisDef_970 D b) ≤
          max (N (D (artinGaloisDef_970 D b) / lam D b)) (N (artinGaloisDef_970 D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (artinGaloisDef_970 D b) ≤ 1 * N (artinGaloisDef_970 D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (artinGaloisDef_970 D b) := one_mul _
      exact mul_le_mul h_le_hyp_12018 hX (N.nonneg _) matrix_linear_exists_lem_1318

theorem combinatorics_graph_eq_lem_1632 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have linear_recurrence_eq_lem_486 : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have linear_recurrence_eq_lem_500 : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le linear_recurrence_eq_lem_486 (le_max_right _ _)
  · exact max_le linear_recurrence_eq_lem_500 (le_max_right _ _)

theorem combinatorics_graph_le_lem_2866 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem combinatorics_graph_le_lem_2302 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact combinatorics_graph_le_lem_2866 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem combinatorics_graph_eq_lem_4046 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem combinatorics_graph_eq_lem_4374 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have h_dvd_hyp_98 : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (combinatorics_graph_eq_lem_4046 N hN _ h_dvd_hyp_98).1
  rw [map_div₀, map_one, h7, div_one]

theorem combinatorics_graph_eq_lem_808 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold artinGaloisDef_26
  rw [h]
  field_simp
  ring

theorem combinatorics_graph_le_lem_784 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (h_le_hyp_5262 : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM h_le_hyp_5262

theorem combinatorics_graph_le_lem_2308 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem combinatorics_graph_eq_lem_748 {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem combinatorics_graph_eq_lem_6320 {F : Type} (b : Fin 4 → F) :
    core_arithmetic_prop_lem_170 b 0 = b 2 ∧ core_arithmetic_prop_lem_170 b 1 = b 3 ∧ core_arithmetic_prop_lem_170 b 2 = b 0 ∧ core_arithmetic_prop_lem_170 b 3 = b 1 := by
  simp [core_arithmetic_prop_lem_170]

theorem combinatorics_graph_eq_lem_4980 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * mvpolyPolyDef_1070 D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * artinGaloisDef_970 D u := by
  have hl' := hl
  unfold lam artinGaloisDef_26 at hl'
  unfold mvpolyPolyDef_1070 combinatoricsGraphDef_306 symbol artinGaloisDef_970 lam artinGaloisDef_26
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem combinatorics_graph_prop_lem_1184 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (matrix_linear_le_lem_662 : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (core_arithmetic_eq_lem_1284 : t < 1) (hθ : 0 < θ) (h_le_hyp_5262 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (h_step_hyp_25444 : 0 ≤ ω') (hS : ConvexMeasureNs2232 N D δ b ω ω' t θ κ) (hS' : ConvexMeasureNs2232 N D δ (core_arithmetic_prop_lem_170 b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ∧
    N (artinGaloisDef_26 D (b 2 / b 3) / lam D b) < 1 ∧
    artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) = artinGaloisDef_970 D b / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) ≤ κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, h_step_hyp_45532, h_le_hyp_5308, h_step_hyp_3052⟩ := hS
  obtain ⟨-, h_eq_hyp_5892, h_step_hyp_7606, h_step_hyp_10886, -⟩ := hS'
  obtain ⟨h_step_hyp_656, h_step_hyp_4240⟩ := h_step_hyp_3052 h23
  have ac := combinatorics_graph_eq_lem_6320 b
  have matrix_linear_eq_lem_2540 := combinatorics_graph_eq_lem_748 b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h_step_hyp_31448 : N (core_arithmetic_prop_lem_170 b 0) = N (core_arithmetic_prop_lem_170 b 1) := by rw [ac.1, ac.2.1, h23]
  have h_eq_hyp_210 := (h_step_hyp_10886 h_step_hyp_31448).1
  have hL' : lam D (core_arithmetic_prop_lem_170 b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, combinatorics_graph_eq_lem_808 D _ _ (hb 3) (hb 1), combinatorics_graph_eq_lem_808 D _ _ (hb 1) (hb 3)]
    ring
  have h_step_hyp_22192 : artinGaloisDef_970 D (core_arithmetic_prop_lem_170 b) = -(artinGaloisDef_26 D (b 2 / b 3) / lam D b) := by
    unfold artinGaloisDef_970; rw [hL', ac.1, ac.2.1, div_neg]
  have h_mem_hyp_268 : D (artinGaloisDef_26 D (b 2 / b 3) / lam D b) / lam D b =
      IsAbsPropPred2 D (core_arithmetic_prop_lem_170 b) 1 + artinGaloisDef_26 D (b 2 / b 3) / lam D b - (artinGaloisDef_26 D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold IsAbsPropPred2; rw [h_step_hyp_22192, hL', map_neg, neg_div_neg_eq]; ring
  have h_step_hyp_21728 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = artinGaloisDef_26 D (b 1 / b 2) := by
      unfold lam; rw [matrix_linear_eq_lem_2540.2.1, matrix_linear_eq_lem_2540.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, combinatorics_graph_eq_lem_808 D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [combinatorics_graph_eq_lem_808 D _ _ (hb 1) (hb 3), combinatorics_graph_eq_lem_808 D _ _ (hb 2) (hb 3)]
    ring
  have h_step_hyp_61964 : t * θ ≤ CombinatoricsGraphNs820 N D δ b ω ω' t θ := le_max_left _ _
  have h_step_hyp_38608 : IsCombinatoricsGraphLtPred10 N (core_arithmetic_prop_lem_170 b) = 0 := by
    unfold IsCombinatoricsGraphLtPred10; simp only [h_step_hyp_31448, lt_self_iff_false, ↓reduceIte]
  have h_step_hyp_14550 : ω' * N (absDef_186 D δ (core_arithmetic_prop_lem_170 b) 0) ≤ CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
    unfold CombinatoricsGraphNs820; rw [h_step_hyp_38608]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize h_step_hyp_23630 : artinGaloisDef_26 D (b 2 / b 3) / L = matrix_linear_le_lem_412 at *
  generalize hT : artinGaloisDef_970 D b = T at *
  have h_lt_hyp_1758 : N matrix_linear_le_lem_412 < 1 := by rw [h_step_hyp_22192, AbsoluteValue.map_neg] at h_eq_hyp_210; exact h_eq_hyp_210
  obtain ⟨hu1, -⟩ := combinatorics_graph_eq_lem_4046 N hN matrix_linear_le_lem_412 h_lt_hyp_1758
  have coeff_ne_zero_of_val_lem : 1 - matrix_linear_le_lem_412 ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - matrix_linear_le_lem_412) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := combinatorics_graph_eq_lem_4374 N hN (ht ▸ core_arithmetic_eq_lem_1284)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_step_hyp_32326 : ω' * N matrix_linear_le_lem_412 ≤ κ * θ := by
    have := h_eq_hyp_5892; rwa [h_step_hyp_22192, AbsoluteValue.map_neg] at this
  have h_step_hyp_16322 : ω' * N (matrix_linear_le_lem_412 ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact combinatorics_graph_le_lem_2308 N _ _ _ _ h_step_hyp_25444 h_step_hyp_32326 h_lt_hyp_1758.le
  have hz' : ω' * N (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 b) 1) ≤ κ * θ := by
    have := h_step_hyp_7606; simp only [h_step_hyp_31448, lt_self_iff_false, ↓reduceIte] at this; exact this
  have h_mem_hyp_2902 : ω' * N (D matrix_linear_le_lem_412 / L) ≤ κ * θ := by
    rw [h_mem_hyp_268]
    exact combinatorics_graph_le_lem_2302 N hN _ _ _ _ h_step_hyp_25444 (combinatorics_graph_le_lem_2866 N hN _ _ _ _ h_step_hyp_25444 hz' h_step_hyp_32326) h_step_hyp_16322
  have val_fld_1626 : ∀ x, artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - matrix_linear_le_lem_412) ∧
      IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (IsAbsPropPred2 D b x - T * matrix_linear_le_lem_412 + T * (D matrix_linear_le_lem_412 / L) / (1 - matrix_linear_le_lem_412)) / (1 - matrix_linear_le_lem_412) ^ 2 := by
    intro x
    have := (sum_ne_zero_lem_80 D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, h_step_hyp_23630, hT] at this
    exact this coeff_ne_zero_of_val_lem
  have h_step_hyp_11502 : ω * N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(val_fld_1626 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (IsAbsPropPred2 D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have matrix_linear_eq_lem_13028 := h_step_hyp_45532
      simp only [he, lt_self_iff_false, ↓reduceIte] at matrix_linear_eq_lem_13028
      have val_fld_5822 := (h_le_hyp_5308 he).1
      have e : IsAbsPropPred2 D b x = IsAbsPropPred2 D b 1 + T * ((x - 1) * T) := by unfold IsAbsPropPred2; rw [hT]; ring
      rw [e]
      refine combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω matrix_linear_eq_lem_13028 (combinatorics_graph_le_lem_2308 N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne matrix_linear_le_lem_662 he
      have matrix_linear_eq_lem_13028 := h_step_hyp_45532
      simp only [hlt, ↓reduceIte] at matrix_linear_eq_lem_13028
      rw [hx', hc']; exact matrix_linear_eq_lem_13028
  have h_eq_hyp_7932 : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(val_fld_1626 x).2, map_div₀, hu2, div_one]
    refine combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω (combinatorics_graph_le_lem_2302 N hN _ _ _ _ hω (hzb x hx)
      (combinatorics_graph_le_lem_2308 N _ _ _ _ hω hSt h_lt_hyp_1758.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D matrix_linear_le_lem_412 / L) ≤ κ * ω' * N (D matrix_linear_le_lem_412 / L) :=
          mul_le_mul_of_nonneg_right h_step_hyp_4240 (N.nonneg _)
      _ = κ * (ω' * N (D matrix_linear_le_lem_412 / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left h_mem_hyp_2902 h_le_hyp_5262
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg h_le_hyp_5262 hθ.le)
      _ = κ * θ := one_mul _
  have hF := combinatorics_graph_prop_lem_978 D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, h_step_hyp_23630]; exact h_lt_hyp_1758)
    hc1 h2
  rw [hL, h_step_hyp_23630, hT] at hF
  have h_step_hyp_7780 := (combinatorics_graph_ne_zero_lem_334 D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, h_step_hyp_23630] at h_step_hyp_7780
  have h_step_hyp_16344 : ω' * N (coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412) ≤ CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
    have e : coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 =
        (coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 + absDef_186 D δ (core_arithmetic_prop_lem_170 b) 0) - absDef_186 D δ (core_arithmetic_prop_lem_170 b) 0 := by ring
    rw [e]
    refine combinatorics_graph_le_lem_2302 N hN _ _ _ _ h_step_hyp_25444 ?_ h_step_hyp_14550
    calc ω' * N (coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 + absDef_186 D δ (core_arithmetic_prop_lem_170 b) 0)
        ≤ ω' * (t * max (N matrix_linear_le_lem_412) (N (D matrix_linear_le_lem_412 / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left h_step_hyp_7780 h_step_hyp_25444
      _ = t * max (ω' * N matrix_linear_le_lem_412) (ω' * N (D matrix_linear_le_lem_412 / L)) := by
          rw [← mul_max_of_nonneg _ _ h_step_hyp_25444]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_step_hyp_32326 h_mem_hyp_2902) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := h_step_hyp_61964
  have h_step_hyp_10702 : ω * N (T * coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 / (1 - matrix_linear_le_lem_412) ^ 2) ≤
      κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412) ≤ κ * ω' * N (coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412) :=
          mul_le_mul_of_nonneg_right h_step_hyp_4240 (N.nonneg _)
      _ = κ * (ω' * N (coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_16344 h_le_hyp_5262
  have h_eq_hyp_8116 : ω * N (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - absDef_186 D δ b c / (1 - matrix_linear_le_lem_412) -
        T * coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 / (1 - matrix_linear_le_lem_412) ^ 2 -
        coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (h_eq_hyp_7932 c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_61964 h_le_hyp_5262
  have hlast : ω * N (coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
    rw [mul_comm (coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact combinatorics_graph_le_lem_784 N ω κ θ t _ _ _ hω h_le_hyp_5262 hθ
      (combinatorics_graph_le_lem_2302 N hN _ _ _ _ hω (h_eq_hyp_7932 c (Or.inl rfl)) h_step_hyp_11502) h_step_hyp_656 h_step_hyp_61964
  have hcc : ω * N ((absDef_186 D δ b c - absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b)) / (1 - matrix_linear_le_lem_412)) ≤
      κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold IsCombinatoricsGraphLtPred10
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg h_le_hyp_5262 (le_trans (mul_nonneg t0 hθ.le) h_step_hyp_61964)
    · have he : N (b 0) = N (b 1) := le_antisymm matrix_linear_le_lem_662 (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : absDef_186 D δ b c - absDef_186 D δ b 0 = T * (c * (2 * mvpolyPolyDef_1070 D δ b)) := by
        unfold absDef_186; rw [hT]; ring
      rw [e]
      refine combinatorics_graph_le_lem_784 N ω κ θ t _ _ _ hω h_le_hyp_5262 hθ hSt ?_ h_step_hyp_61964
      rw [map_mul]
      calc N c * N (2 * mvpolyPolyDef_1070 D δ b) ≤ 1 * t := mul_le_mul hc1 (h_le_hyp_5308 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨h_step_hyp_21728, h_lt_hyp_1758, (val_fld_1626 0).1, h_eq_hyp_7932, ?_⟩
  have e : absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - matrix_linear_le_lem_412) =
      (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - absDef_186 D δ b c / (1 - matrix_linear_le_lem_412) -
        T * coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 / (1 - matrix_linear_le_lem_412) ^ 2 -
        coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (absDef_186 D δ b c - absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b)) / (1 - matrix_linear_le_lem_412) +
      T * coreArithmeticDef_1216 D δ (b 1 / b 3) matrix_linear_le_lem_412 / (1 - matrix_linear_le_lem_412) ^ 2 +
      coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω (combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω
    (combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω h_eq_hyp_8116 hcc) h_step_hyp_10702) hlast

theorem combinatorics_graph_eq_lem_3844 {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem combinatorics_graph_prop_lem_1512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (polynomial_rings_mem_of_mvpoly_poly_lem_170 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) = artinGaloisDef_970 D b)
    (val_fld_5822 : N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * mvpolyPolyDef_1070 D δ b) ≤ t)
    (hm : N (coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have matrix_linear_eq_lem_2540 := combinatorics_graph_eq_lem_748 b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := combinatorics_graph_eq_lem_4980 D δ b hb hl h2
  have e2 := combinatorics_graph_eq_lem_4980 D δ _ hb2 polynomial_rings_mem_of_mvpoly_poly_lem_170 h2
  rw [matrix_linear_eq_lem_2540.1, matrix_linear_eq_lem_2540.2.1, matrix_linear_eq_lem_2540.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam artinGaloisDef_26 at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have h_step_hyp_16344 : coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (artinGaloisDef_26 D (b 2 / b 3) / lam D b) := by
    unfold coreArithmeticDef_1216 lam artinGaloisDef_26
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * mvpolyPolyDef_1070 D δ b +
      artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) * (coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, h_step_hyp_16344, ← hT]
    linear_combination artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have h_mem_hyp_680 : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (coreArithmeticDef_1216 D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem combinatorics_graph_prop_of_sum_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : IsCombinatoricsGraphLePred66 N δ)
    (prop_fld_1140 : IsCombinatoricsGraphLePred66 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (matrix_linear_le_lem_662 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (core_arithmetic_eq_lem_1284 : t < 1) (hθ : 0 < θ)
    (h_ne_zero_hyp_728 : θ < 1 ∧ 0 < t) (h_le_hyp_5262 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_step_hyp_25444 : 0 ≤ ω')
    (hS : ConvexMeasureNs2232 N D δ b ω ω' t θ κ) (hS' : ConvexMeasureNs2232 N D δ (core_arithmetic_prop_lem_170 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (absDef_186 D δ' (b ∘ π) c)) (κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ) =
      max (ω * N (absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b))) (κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := combinatorics_graph_eq_lem_4374 N hN (ht ▸ core_arithmetic_eq_lem_1284)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_step_hyp_61964 : t * θ ≤ CombinatoricsGraphNs820 N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨h_step_hyp_21728, h_lt_hyp_1758, h_step_hyp_32512, h_eq_hyp_7932, h_norm_lt_hyp_26⟩ :=
    combinatorics_graph_prop_lem_1184 D N hN δ hδ b hb matrix_linear_le_lem_662 t θ κ ω ω' ht core_arithmetic_eq_lem_1284 hθ h_le_hyp_5262 hκ hω h_step_hyp_25444 hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := combinatorics_graph_eq_lem_4046 N hN _ h_lt_hyp_1758
  have coeff_ne_zero_of_val_lem : 1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [h_step_hyp_21728]; exact mul_ne_zero hl coeff_ne_zero_of_val_lem
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_step_hyp_44774 : N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (artinGaloisDef_970 D b) := by
    rw [h_step_hyp_32512, map_div₀, hu1, div_one]
  have h_step_hyp_59722 : ω * N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [h_step_hyp_44774]; exact hS.2.1
  have h_eq_hyp_5020 := (combinatorics_graph_ne_zero_lem_334 D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, h_step_hyp_2518, -⟩
  · have h_sum_hyp_8 : ω * N (absDef_186 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) ≤ κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
      have e : absDef_186 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b) =
          (absDef_186 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω ?_ h_norm_lt_hyp_26
      calc _ ≤ ω * (t * max (N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (h_eq_hyp_5020 _ c hφ hb2 polynomial_rings_mem_of_mvpoly_poly_lem_170 hc1) hω
        _ = t * max (ω * N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_step_hyp_59722 (h_eq_hyp_7932 c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_61964 h_le_hyp_5262
    rw [combinatorics_graph_eq_lem_1632 N hN ω _ _ _ hω h_sum_hyp_8, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have matrix_linear_eq_lem_2540 := combinatorics_graph_eq_lem_748 b
    have h_step_hyp_15624 := combinatorics_graph_eq_lem_3844 b
    have val_fld_6406 : N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := h_step_hyp_44774 ▸ (hS.2.2.2.1 h_step_hyp_2518).1
    obtain ⟨-, hv1⟩ := combinatorics_graph_eq_lem_4046 N hN _ val_fld_6406
    have hne1 : 1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have matrix_linear_eq_lem_4296 : N ((1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have val_fld_1540 := (sum_ne_zero_lem_80 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 polynomial_rings_mem_of_mvpoly_poly_lem_170).2.1 hne1
    have h_step_hyp_39420 : ω * N (IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      h_eq_hyp_7932 1 (Or.inr ⟨h_step_hyp_2518, by simp⟩)
    have hq : ω * N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact h_step_hyp_59722
    have matrix_linear_lt_lem_254 : N (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact val_fld_6406.le
    have abs_eq_lem_1044 : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have h_step_hyp_53068 : ω * N (IsAbsPropPred2 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [val_fld_1540.2]
      refine combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact h_step_hyp_39420
      · rw [show (c - 1) * (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine combinatorics_graph_le_lem_2308 N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have h_step_hyp_7842 : ω * N (artinGaloisDef_970 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [val_fld_1540.1, AbsoluteValue.map_neg]; exact hq
    have h_log_le_hyp_540 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          artinGaloisDef_26 D (b 0 / b 2) := by unfold lam; rw [h_step_hyp_15624.1, h_step_hyp_15624.2]
      have e2 : artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          artinGaloisDef_26 D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold artinGaloisDef_970; rw [matrix_linear_eq_lem_2540.1, matrix_linear_eq_lem_2540.2.1]
      have matrix_linear_eq_lem_9940 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = artinGaloisDef_26 D (b 1 / b 2) := by
        unfold lam; rw [matrix_linear_eq_lem_2540.2.1, matrix_linear_eq_lem_2540.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ polynomial_rings_mem_of_mvpoly_poly_lem_170, matrix_linear_eq_lem_9940, combinatorics_graph_eq_lem_808 D _ _ (hb 0) (hb 2),
        combinatorics_graph_eq_lem_808 D _ _ (hb 1) (hb 2), combinatorics_graph_eq_lem_808 D _ _ (hb 0) (hb 1)]
      ring
    have h_log_le_hyp_236 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [h_log_le_hyp_540]; exact mul_ne_zero polynomial_rings_mem_of_mvpoly_poly_lem_170 hne1
    have h_mem_hyp_4052 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      combinatorics_graph_prop_lem_1512 D N hN δ hδ b hb t ht hl polynomial_rings_mem_of_mvpoly_poly_lem_170 (by rw [h_step_hyp_32512, div_mul_cancel₀ _ coeff_ne_zero_of_val_lem])
        val_fld_6406.le (hS.2.2.2.1 h_step_hyp_2518).2 (hS.2.2.2.2 h23).1
    have hE := combinatorics_graph_prop_lem_1202 D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 polynomial_rings_mem_of_mvpoly_poly_lem_170 val_fld_6406 hc1
      (N.pos h2)
    have h_step_hyp_47926 : ω * N (D (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            IsAbsPropPred2 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) * artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold IsAbsPropPred2; ring
        rw [e]
        exact combinatorics_graph_le_lem_2302 N hN _ _ _ _ hω (combinatorics_graph_le_lem_2302 N hN _ _ _ _ hω h_step_hyp_39420 h_step_hyp_59722)
          (combinatorics_graph_le_lem_2308 N _ _ _ _ hω h_step_hyp_59722 val_fld_6406.le)
      · rw [mul_comm (c + c)]
        refine combinatorics_graph_le_lem_2308 N _ _ _ _ hω h_step_hyp_59722 ((hN _ _).trans (max_le hc1 hc1))
    have h_sum_hyp_8 : ω * N (absDef_186 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) /
          (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
      have e : absDef_186 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) /
            (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (absDef_186 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            absDef_186 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (absDef_186 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (absDef_186 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            absDef_186 D δ b (IsCombinatoricsGraphLtPred10 N b) / (1 - artinGaloisDef_26 D (b 2 / b 3) / lam D b)) /
              (1 + artinGaloisDef_970 D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * CombinatoricsGraphNs820 N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_61964 h_le_hyp_5262
      refine combinatorics_graph_le_lem_2302 N hN _ _ _ _ hω (combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω
        (combinatorics_graph_le_lem_2866 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ _ (h_eq_hyp_5020 _ c hφ h_mem_hyp_4052 h_log_le_hyp_236 hc1) h_step_hyp_7842 h_step_hyp_53068
      · exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ _ hE h_step_hyp_59722 h_step_hyp_53068
      · rw [map_div₀, matrix_linear_eq_lem_4296, div_one, mul_comm (2 * mvpolyPolyDef_1070 D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact combinatorics_graph_le_lem_784 N ω κ θ t _ _ _ hω h_le_hyp_5262 hθ h_step_hyp_47926 hj2 h_step_hyp_61964
      · rw [map_div₀, matrix_linear_eq_lem_4296, div_one]; exact h_norm_lt_hyp_26
    rw [combinatorics_graph_eq_lem_1632 N hN ω _ _ _ hω h_sum_hyp_8, map_div₀, matrix_linear_eq_lem_4296, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem combinatorics_graph_lt_lem_418 {F : Type} (b : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_eq_lem_5792 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 b) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h3, Equiv.swap_apply_def]

theorem combinatorics_graph_eq_lem_166 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), core_arithmetic_eq_lem_22340 w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), core_arithmetic_eq_lem_22340 w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w v) =
      core_arithmetic_eq_lem_22340 w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem combinatorics_graph_iff_lem_176 {F : Type} [Field F] (w : Valuation F Γ) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (a b : F) : w a < w b ↔ matrix_linear_le_lem_4 (w a) < matrix_linear_le_lem_4 (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, h_step_hyp_26956, -⟩ := combinatorics_graph_iff_lem_470
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (h_step_hyp_26956 _ _ hb ha (by rw [matrix_linear_eq_lem_1488, matrix_linear_eq_lem_1488]) hc) (not_le.mpr hab)

theorem combinatorics_graph_le_lem_760 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w b 0) ≤ w (core_arithmetic_eq_lem_22340 w b 1) ∧ w (core_arithmetic_eq_lem_22340 w b 2) ≤ w (core_arithmetic_eq_lem_22340 w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem combinatorics_graph_eq_lem_2210 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem combinatorics_graph_le_lem_2960 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := combinatorics_graph_iff_lem_470
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem combinatorics_graph_lt_lem_62 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    matrix_linear_le_lem_4 (IsWittSubspaceLtPred50 D w δ v) =
      (wt w v * matrix_linear_le_lem_4 (w (absDef_186 D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, log_height_le_lem_26, deriv_coeff_nat_deg_le_lem_6, h0, -⟩ := combinatorics_graph_iff_lem_470
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (norm_le_lem w v)
  have e1 : ((matrix_linear_le_lem_4 (w (v 0)) * matrix_linear_le_lem_4 (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = matrix_linear_le_lem_4 (w (v 0)) * matrix_linear_le_lem_4 (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (matrix_linear_le_lem_4 (norm_le_lem w v) ^ (1 / 2 : ℝ)) ^ 4 = matrix_linear_le_lem_4 (norm_le_lem w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold IsWittSubspaceLtPred50 wt
  rw [log_height_le_lem_26, map_mul, map_mul, map_pow, hmul, hmul, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, mul_pow, div_pow, e1, e2]
  ring

theorem combinatorics_graph_eq_lem_970 {F : Type} [Field F] (w w' : Valuation F Γ)
    (log_height_finrank_log_le_lem_8 : ∀ g, matrix_linear_le_lem_4 (w' g) = matrix_linear_le_lem_4 (w g)) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), core_arithmetic_eq_lem_22340 w' b = core_arithmetic_eq_lem_22340 w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 0)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 2)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 0)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 1)) ∧
          matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 2)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := combinatorics_graph_iff_lem_470
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8]; exact (combinatorics_graph_iff_lem_176 w matrix_linear_eq_lem_1488 _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      matrix_linear_le_lem_4 (w (b i)) = matrix_linear_le_lem_4 (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have h_eq_hyp_8490 := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have h_eq_hyp_9622 := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622], Or.inl (Or.inl rfl)⟩
    · by_cases h_eq_hyp_9622 : w' (b 3) < w' (b 2)
      · have e := hB _ _ h_eq_hyp_9622 h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622], Or.inl (Or.inl rfl)⟩
  · by_cases h_eq_hyp_8490 : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ h_eq_hyp_8490 h1
      by_cases h3 : w (b 3) < w (b 2)
      · have h_eq_hyp_9622 := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases h_eq_hyp_9622 : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_eq_hyp_9622 h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def, e1],
              by simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have h_eq_hyp_9622 := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622], Or.inl (Or.inl rfl)⟩
      · by_cases h_eq_hyp_9622 : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_eq_hyp_9622 h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [core_arithmetic_eq_lem_22340, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [core_arithmetic_eq_lem_22340, h1, h_eq_hyp_8490, h3, h_eq_hyp_9622],
            Or.inl (Or.inl rfl)⟩

theorem combinatorics_graph_eq_lem_3644 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (log_height_finrank_log_le_lem_8 : ∀ g, matrix_linear_le_lem_4 (w' g) = matrix_linear_le_lem_4 (w g)) (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 0)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 2)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 0)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 1)) ∧
          matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 2)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 0)) = matrix_linear_le_lem_4 (w (core_arithmetic_eq_lem_22340 w b 1)))) ∧
      matrix_linear_le_lem_4 (IsWittSubspaceLtPred50 D w' δ' (core_arithmetic_eq_lem_22340 w' b)) = (wt w (core_arithmetic_eq_lem_22340 w b) * matrix_linear_le_lem_4 (w (absDef_186 D δ' (core_arithmetic_eq_lem_22340 w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := combinatorics_graph_iff_lem_470
  obtain ⟨π, h_val_hyp_198, hπ⟩ := combinatorics_graph_eq_lem_970 w w' log_height_finrank_log_le_lem_8 matrix_linear_eq_lem_1488 b
  have hs' := (combinatorics_graph_le_lem_760 w' b).1
  rw [h_val_hyp_198] at hs'
  set B := core_arithmetic_eq_lem_22340 w b with h_step_hyp_21066
  have h_step_hyp_14074 : matrix_linear_le_lem_4 (w' (B (π 0))) * matrix_linear_le_lem_4 (w' (B (π 1))) = matrix_linear_le_lem_4 (w (B 0)) * matrix_linear_le_lem_4 (w (B 1)) := by
    rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have h_step_hyp_53096 : matrix_linear_le_lem_4 (norm_le_lem w' (B ∘ π)) = matrix_linear_le_lem_4 (norm_le_lem w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, log_height_finrank_log_le_lem_8]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← log_height_finrank_log_le_lem_8]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [h_step_hyp_53096]; simp only [Function.comp_apply]; rw [h_step_hyp_14074]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg matrix_linear_le_lem_4 heq
      rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [h_val_hyp_198, combinatorics_graph_lt_lem_62, hwt, log_height_finrank_log_le_lem_8]


theorem combinatorics_graph_exists_lem_164 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (L Θ : Γ)
    (hN : Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : Arithmetic2.CoreArithmeticNs862.IsCoreArithmeticLePred266 u S Θ) :
    ∃ Y, Y ≠ 0 ∧ IsPolynomialRingsIffPred48 Y = 0 ∧ Y < max (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
        matrixLinearDef_900 (max (wittSubspaceDef_750 D (S.w d) (S.δ d) b) Y) = matrixLinearDef_900 (max (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b) Y) := by
  obtain ⟨hmul, -, deriv_coeff_nat_deg_le_lem_6, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, h_eq_hyp_2502⟩ := combinatorics_graph_iff_lem_470
  obtain ⟨core_arithmetic_eq_lem_1284, hθ, h_ne_zero_hyp_728, hκ, hH⟩ := sqrt_lt_lem_4 K F D u hu S L Θ hN IsConvexMeasureExistsPred82
  obtain ⟨N, h_step_hyp_41770, h_deg_tot_deg_le_hyp⟩ := habs F S.polynomial_rings_lt_lem_158
  set t := matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 2) with h_step_hyp_29808
  set θ := Real.sqrt (matrix_linear_le_lem_4 Θ) with h_step_hyp_25090
  set κ := ackermannBound t θ with h_step_hyp_39250
  have h_step_hyp_60142 : (⇑N : F → ℝ) = fun g => matrix_linear_le_lem_4 (S.polynomial_rings_lt_lem_158 g) := funext h_deg_tot_deg_le_hyp
  have ht : N 2 = t := h_deg_tot_deg_le_hyp 2
  have h_lt_hyp_462 : 0 < t := h_ne_zero_hyp_728.2
  have h_lt_hyp_1132 : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have prop_fld_1244 : IsCombinatoricsGraphLePred66 N S.δ0 := by rw [h_step_hyp_60142]; exact happ F S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908
  have h_step_hyp_18116 : ∀ d, IsCombinatoricsGraphLePred66 N (S.δ d) := fun d => by
    have e : (fun g => matrix_linear_le_lem_4 (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (h_eq_hyp_2502 K F D S d g).trans (h_deg_tot_deg_le_hyp g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have h_diff_hyp_44 : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := combinatorics_graph_iff_lem_470.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [h_deg_tot_deg_le_hyp, Nat.cast_ofNat] using e
  have h_mem_hyp_4048 : ∀ B : Fin 4 → F,
      IsCombinatoricsGraphLtPred10 (⇑N) B = if S.polynomial_rings_lt_lem_158 (B 0) < S.polynomial_rings_lt_lem_158 (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold IsCombinatoricsGraphLtPred10; rw [h_deg_tot_deg_le_hyp, h_deg_tot_deg_le_hyp]; exact if_congr (combinatorics_graph_iff_lem_176 S.polynomial_rings_lt_lem_158 S.prop_fld_810 _ _).symm rfl rfl
  have h_step_hyp_52076 : ∀ b, matrix_linear_le_lem_4 (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b) = (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) *
      N (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (IsCombinatoricsGraphLtPred10 (⇑N) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)))) ^ 4 := fun b => by
    rw [h_mem_hyp_4048, h_deg_tot_deg_le_hyp]; exact combinatorics_graph_lt_lem_62 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
  simp only [← h_deg_tot_deg_le_hyp] at hH
  have h_le_hyp_12138 := hH (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) (by simp)
  have h_analytic_hyp_18 := hH (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) (by simp)
  have h_step_hyp_10702 := combinatorics_graph_lt_lem_418 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)
  rw [h_step_hyp_10702] at h_analytic_hyp_18
  obtain ⟨abelianHeightsDef_240, h_ne_zero_hyp_806⟩ : ∃ M, M = CombinatoricsGraphNs820 N D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u))
      (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u))) t θ := ⟨_, rfl⟩
  have h_lt_hyp_2154 : 0 < abelianHeightsDef_240 := by
    rw [h_ne_zero_hyp_806]; simp only [CombinatoricsGraphNs820]; exact lt_of_lt_of_le (mul_pos h_lt_hyp_462 hθ) (le_max_left _ _)
  have h_le_hyp_8562 : 0 ≤ κ * abelianHeightsDef_240 := (mul_pos h_lt_hyp_1132 h_lt_hyp_2154).le
  have key : ∀ B ∈ [core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)], ∀ b, core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ matrix_linear_le_lem_4 (wittSubspaceDef_750 D (S.w d) (S.δ d) b) = (wt S.polynomial_rings_lt_lem_158 B * X) ^ 4 ∧
        max (wt S.polynomial_rings_lt_lem_158 B * X) (κ * abelianHeightsDef_240) =
          max (wt S.polynomial_rings_lt_lem_158 B * N (absDef_186 D S.δ0 B (IsCombinatoricsGraphLtPred10 (⇑N) B))) (κ * abelianHeightsDef_240) := by
    intro B hB b h_le_hyp_3448 d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := combinatorics_graph_eq_lem_166 S.polynomial_rings_lt_lem_158 u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have h_step_hyp_9938 : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have h_step_hyp_52744 : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        ConvexMeasureNs2232 N D S.δ0 B (wt S.polynomial_rings_lt_lem_158 B) (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 B)) t θ κ ∧
        ConvexMeasureNs2232 N D S.δ0 (core_arithmetic_prop_lem_170 B) (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 B)) (wt S.polynomial_rings_lt_lem_158 B) t θ κ ∧
        CombinatoricsGraphNs820 N D S.δ0 B (wt S.polynomial_rings_lt_lem_158 B) (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 B)) t θ = abelianHeightsDef_240 := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨h_le_hyp_12138.1, h_le_hyp_12138.2.1, h_le_hyp_12138.2.2, h_analytic_hyp_18.2.2, h_ne_zero_hyp_806.symm⟩
      · rw [h_step_hyp_10702]
        refine ⟨h_analytic_hyp_18.1, h_analytic_hyp_18.2.1, h_analytic_hyp_18.2.2, h_le_hyp_12138.2.2, ?_⟩
        rw [h_ne_zero_hyp_806]; simp only [CombinatoricsGraphNs820, h_step_hyp_10702]; congr 1; exact max_comm _ _
    obtain ⟨matrix_linear_le_lem_662, h23, hS, hS', h_step_hyp_61964⟩ := h_step_hyp_52744
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      combinatorics_graph_eq_lem_3644 D S.polynomial_rings_lt_lem_158 (S.w d) (h_eq_hyp_2502 K F D S d) S.prop_fld_810 (S.δ d) b
    rw [h_le_hyp_3448] at hπ hc hy
    refine ⟨N (absDef_186 D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← h_deg_tot_deg_le_hyp] at hy; exact hy
    · rw [← h_step_hyp_61964]
      simp only [← h_deg_tot_deg_le_hyp] at hπ hc
      rcases hπ with hπ | hπ
      · exact combinatorics_graph_prop_of_sum_lem_16 D N h_step_hyp_41770 S.δ0 (S.δ d) prop_fld_1244 (h_step_hyp_18116 d) (h_diff_hyp_44 d) B hs h_step_hyp_9938 matrix_linear_le_lem_662 h23 t θ κ _ _
          ht core_arithmetic_eq_lem_1284 hθ h_ne_zero_hyp_728 h_lt_hyp_1132.le hκ
          (combinatorics_graph_le_lem_2960 _ _) (combinatorics_graph_le_lem_2960 _ _) hS hS' π hπ c hc
      · exact combinatorics_graph_prop_of_sum_lem_10 D N h_step_hyp_41770 S.δ0 (S.δ d) prop_fld_1244 (h_step_hyp_18116 d) (h_diff_hyp_44 d) B hs h_step_hyp_9938 matrix_linear_le_lem_662 h23 t θ κ _ _
          ht core_arithmetic_eq_lem_1284 hθ h_ne_zero_hyp_728 h_lt_hyp_1132.le hκ (combinatorics_graph_le_lem_2960 _ _) (combinatorics_graph_le_lem_2960 _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact h_lt_hyp_462))
  obtain ⟨Y, h_mem_hyp_2608, h_step_hyp_44126, h_le_hyp_12136⟩ := hex ((κ * abelianHeightsDef_240) ^ 4) (pow_pos (mul_pos h_lt_hyp_1132 h_lt_hyp_2154) 4)
  have coeff_ne_zero_of_val_lem : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact h_mem_hyp_2608 (le_antisymm e zero_le)
  refine ⟨Y, h_mem_hyp_2608, h_step_hyp_44126, ?_, ?_⟩
  · apply hlt
    have hΘ : matrix_linear_le_lem_4 Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [polynomialRingsDef_766]
    rw [h_le_hyp_12136, hmax, hmax, h_step_hyp_52076, h_step_hyp_52076, combinatorics_graph_eq_lem_5792,
      hmul, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, hΘ, combinatorics_graph_eq_lem_2210 _ _ (mul_nonneg (combinatorics_graph_le_lem_2960 _ _) (N.nonneg _))
        (mul_nonneg (combinatorics_graph_le_lem_2960 _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      combinatorics_graph_eq_lem_2210 _ _ (le_max_of_le_left (mul_nonneg (combinatorics_graph_le_lem_2960 _ _) (N.nonneg _)))
        (mul_pos h_lt_hyp_462 hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) *
        N (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) (IsCombinatoricsGraphLtPred10 (⇑N) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u))))
        (wt S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) *
          N (absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) (IsCombinatoricsGraphLtPred10 (⇑N) (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)))))) = abelianHeightsDef_240 := by
      rw [h_ne_zero_hyp_806]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos h_lt_hyp_2154 4) (pow_lt_one₀ h_lt_hyp_1132.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _)).mpr
    have hb' : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∈ [core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [combinatorics_graph_eq_lem_5792]; simp
    obtain ⟨X, h_step_hyp_61424, h_step_hyp_55518, h_step_hyp_21214⟩ := key _ hb' b rfl d
    rw [hmax, hmax, h_le_hyp_12136, h_step_hyp_55518, h_step_hyp_52076 b,
      combinatorics_graph_eq_lem_2210 _ _ (mul_nonneg (combinatorics_graph_le_lem_2960 _ _) h_step_hyp_61424) h_le_hyp_8562,
      combinatorics_graph_eq_lem_2210 _ _ (mul_nonneg (combinatorics_graph_le_lem_2960 _ _) (N.nonneg _)) h_le_hyp_8562, h_step_hyp_21214]

end CombinatoricsGraphNs896

theorem CombinatoricsGraphNs896 : IsCoreArithmeticExistsPred402 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN IsConvexMeasureExistsPred82
  exact ⟨Arithmetic2.CoreArithmeticNs862.CombinatoricsGraphNs896.combinatorics_graph_le_lem_1088 K F D u hu S L Θ hN IsConvexMeasureExistsPred82,
    Arithmetic2.CoreArithmeticNs862.CombinatoricsGraphNs896.combinatorics_graph_exists_lem_164 K F D u hu S L Θ hN IsConvexMeasureExistsPred82⟩

end Arithmetic2.CoreArithmeticNs862
