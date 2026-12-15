import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphExists

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : PolynomialRingsStruct384 n → k} {a a' b b' : PolynomialRingsStruct384 n}
open PolynomialRingsNs410.PolynomialRingsNs458

theorem core_arithmetic_exists_lem_724 {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem core_arithmetic_lt_lem_872 (x y : (n → ℤ) × (n → ℤ)) : IsPolynomialRingsIffPred36 (x + y) = IsPolynomialRingsIffPred36 x + IsPolynomialRingsIffPred36 y := by ext i <;> simp [IsPolynomialRingsIffPred36]

theorem core_arithmetic_mem_lem_1146 (x : (n → ℤ) × (n → ℤ)) : IsPolynomialRingsIffPred36 x ∈ MatrixLinearNs2444 n := polynomial_rings_iff_lem_140.2 ⟨x, rfl⟩

theorem core_arithmetic_eq_lem_9988 (l : (n → ℤ) × (n → ℤ)) (i : n) : IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 (Pi.single i 1, 0)) (IsPolynomialRingsIffPred36 l) = l.2 i ∧
    IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 (0, Pi.single i 1)) (IsPolynomialRingsIffPred36 l) = (-l.1 i : ℤ) := by
  simp [IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct, Pi.single_apply]

theorem core_arithmetic_exists_lem_898 (h : PolynomialRingsNs1700 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 (x + y)) (IsPolynomialRingsIffPred36 l)) = E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l)) * E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 y) (IsPolynomialRingsIffPred36 l)) :=
    fun x y => by rw [← h.add, core_arithmetic_lt_lem_872, polynomial_rings_eq_lem_4414, polynomial_rings_eq_lem_4414, polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply]
  have z : E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 0) (IsPolynomialRingsIffPred36 l)) = 1 := by simp [IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct, supp_coeff_eq_zero_of_mvpoly_poly_lem h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (convex_measure_ne_zero_lem_100 h (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, supp_coeff_eq_zero_of_mvpoly_poly_lem h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(core_arithmetic_eq_lem_9988 l i).1]
    simp [l]
  · rw [(core_arithmetic_eq_lem_9988 l i).2]
    split_ifs with c <;> simp [l, c]

theorem core_arithmetic_eq_lem_18864 (h : PolynomialRingsNs1700 2 E θ) (A β : PolynomialRingsStruct384 n) {l} (hl : l ∈ MatrixLinearNs2444 n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 A l) * E (2 * IsMatrixSumEqPred2 β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.convex_measure_exists_lem_240 _ l hl]
  simp only [← mul_assoc, ← h.add, polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply, polynomial_rings_eq_lem_3086 l A]
  constructor <;> congr 2 <;> ring

theorem core_arithmetic_iff_lem_834 (h : CombinatoricsGraphNs470 E θ) (h' : CombinatoricsGraphNs470 E θ') : CoreArithmeticInjNs2 E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ MatrixLinearNs2444 n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (polynomial_rings_ne_zero_lem_242 four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := polynomial_rings_iff_lem_140.1 m
  obtain ⟨b, l, -⟩ := polynomial_rings_mem_lem_600 four_ne_zero hz
  rw [← add_sub_cancel (polynomialRingsDef_1072 b) β, (core_arithmetic_eq_lem_18864 h.matrixDef_210 _ _ l).1, (core_arithmetic_eq_lem_18864 h'.matrixDef_210 _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem CoreArithmeticInjNs2.core_arithmetic_eq_lem_114 : CoreArithmeticInjNs2 E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem CoreArithmeticInjNs2.symm (p : CoreArithmeticInjNs2 E θ θ' a a') : CoreArithmeticInjNs2 E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem CoreArithmeticInjNs2.trans {h_step_hyp_31820} (p : CoreArithmeticInjNs2 E θ θ' a a') (q : CoreArithmeticInjNs2 E θ' h_step_hyp_31820 a' b) : CoreArithmeticInjNs2 E θ h_step_hyp_31820 a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem core_arithmetic_mem_lem_1230 {i j : ℕ} (h : 2 ^ i • a ∈ MatrixLinearNs2444 n) (l : i ≤ j) : 2 ^ j • a ∈ MatrixLinearNs2444 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem CoreArithmeticNs834.add (h : CoreArithmeticNs834 a) (h' : CoreArithmeticNs834 b) : CoreArithmeticNs834 (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (core_arithmetic_mem_lem_1230 u le_self_add) (core_arithmetic_mem_lem_1230 v le_add_self)⟩

theorem CoreArithmeticNs834.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs834 a) : CoreArithmeticNs834 (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem CoreArithmeticNs834.smul (h : CoreArithmeticNs834 a) (m : ℕ) : CoreArithmeticNs834 (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem core_arithmetic_exists_lem_1288 (h : CombinatoricsGraphNs470 E θ) (s : IsMultiplicativeSpectrumPoint θ) (d : CoreArithmeticNs834 a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x) (d.add ⟨2, by
    convert core_arithmetic_mem_lem_1146 x using 1
    module⟩)
  obtain ⟨y, hy⟩ := polynomial_rings_iff_lem_140.1 u
  refine ⟨y, mul_ne_zero (convex_measure_ne_zero_lem_100 h.matrixDef_210 _) ?_⟩
  convert v using 2
  rw [two_smul, core_arithmetic_lt_lem_872, core_arithmetic_lt_lem_872, ← hy]
  module

theorem core_arithmetic_exists_lem_42 (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x ∈ MatrixLinearNs2444 n := by
  convert core_arithmetic_mem_lem_1146 x using 1
  module

theorem core_arithmetic_exists_lem_486 (h : PolynomialRingsNs1700 2 E θ) (A : PolynomialRingsStruct384 n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • IsPolynomialRingsIffPred36 l) ((4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x) = c * E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l)) * T E θ A ((4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x) := by
  refine ⟨_, convex_measure_ne_zero_lem_100 h ((2 • IsPolynomialRingsIffPred36 l).1 ⬝ᵥ (2 • IsPolynomialRingsIffPred36 l).2 + IsMatrixSumEqPred2 A (2 • IsPolynomialRingsIffPred36 l)), fun x => (core_arithmetic_eq_lem_18864 h _ _ (nsmul_mem (core_arithmetic_mem_lem_1146 l) 2)).2.trans ?_⟩
  congr 3
  simp only [polynomial_rings_eq_lem_4414, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem core_arithmetic_prop_lem_1964 (h : CombinatoricsGraphNs470 E θ) (h' : CombinatoricsGraphNs470 E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : PolynomialRingsStruct384 n}
    (p : ∀ b : MatrixLinearNs1568 n 4, T E θ (4 • (-(2 • a : PolynomialRingsStruct384 n))) (polynomialRingsDef_1072 b) = c * T E θ' (4 • (-(2 • a' : PolynomialRingsStruct384 n))) (polynomialRingsDef_1072 b))
    (o : ∀ b : MatrixLinearNs1568 n 4, T E θ 0 (polynomialRingsDef_1072 b) = c₀ * T E θ' 0 (polynomialRingsDef_1072 b)) (hx : 4 • x ∈ MatrixLinearNs2444 n) (hy : 4 • y ∈ MatrixLinearNs2444 n)
    (hz : 4 • z ∈ MatrixLinearNs2444 n) (hw : 4 • w ∈ MatrixLinearNs2444 n) (q : 2 • (x + y + z + -w) ∈ MatrixLinearNs2444 n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := core_arithmetic_prop_of_sum_lem_62 E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : PolynomialRingsStruct384 n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : PolynomialRingsStruct384 n, 4 • (-(2 • A : PolynomialRingsStruct384 n)) = -(4 • A : PolynomialRingsStruct384 n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, polynomial_rings_eq_lem_4930 h.matrixDef_210, polynomial_rings_eq_lem_4930 h'.matrixDef_210, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : CombinatoricsGraphNs470 E θ) (h' : CombinatoricsGraphNs470 E θ') (t : (2 : k) ≠ 0) (s : IsMultiplicativeSpectrumPoint θ) (s' : IsMultiplicativeSpectrumPoint θ') (o : CoreArithmeticInjNs2 E θ θ' 0 0)
include h t s

theorem CoreArithmeticInjNs2.inj (d : CoreArithmeticNs834 a) (p : CoreArithmeticInjNs2 E θ θ a 0) : a ∈ MatrixLinearNs2444 n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := polynomial_rings_iff_lem_140.1 (ih (a := a + a) (by
    simpa using CoreArithmeticInjNs2.add h h t s s .core_arithmetic_eq_lem_114 ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (core_arithmetic_iff_lem_834 h h).1 p
  obtain ⟨d, d₀, q⟩ := core_arithmetic_exists_lem_486 h.matrixDef_210 0 l
  rw [show 4 • a = 0 + 2 • IsPolynomialRingsIffPred36 l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l)) = c := fun x => by
    obtain ⟨y, u⟩ := core_arithmetic_exists_lem_1288 h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (core_arithmetic_exists_lem_42 _))), show IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 (x + 2 • y)) (IsPolynomialRingsIffPred36 l) =
      IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.matrixDef_210.add, polynomial_rings_eq_lem_2226 h.matrixDef_210, mul_one]
  have one : ∀ x (z : ℤ), IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 x) (IsPolynomialRingsIffPred36 l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show IsMatrixSumEqPred2 (IsPolynomialRingsIffPred36 0) (IsPolynomialRingsIffPred36 l) = 0 by simp [IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct], supp_coeff_eq_zero_of_mvpoly_poly_lem h.matrixDef_210] at this
    push_cast at this
    rw [h.matrixDef_210.add, polynomial_rings_eq_lem_2226 h.matrixDef_210, h.matrixDef_210.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct, Pi.single_apply])
  choose v core_arithmetic_eq_lem_15176 using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct, Pi.single_apply])
  refine polynomial_rings_iff_lem_140.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [IsPolynomialRingsIffPred36, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [IsPolynomialRingsIffPred36, core_arithmetic_eq_lem_15176] at this ⊢
    linarith

include h' s' o

theorem CoreArithmeticInjNs2.det_eq_lem_278 (d : CoreArithmeticNs834 a) (p : CoreArithmeticInjNs2 E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ MatrixLinearNs2444 n ∧ CoreArithmeticInjNs2 E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.mvpoly_poly_eq_lem_14 h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := core_arithmetic_exists_lem_724 (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x))
    (fun x y z w γ q => core_arithmetic_prop_lem_1964 h h' t (congrFun p) (fun b => by
      simpa only [polynomialRingsDef_1212, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (core_arithmetic_exists_lem_42 x) (core_arithmetic_exists_lem_42 y) (core_arithmetic_exists_lem_42 z) (core_arithmetic_exists_lem_42 w) (by
      have := congrArg IsPolynomialRingsIffPred36 q
      rw [two_smul] at this
      simp only [core_arithmetic_lt_lem_872] at this
      convert sub_mem (core_arithmetic_mem_lem_1146 γ) (core_arithmetic_mem_lem_1146 w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (core_arithmetic_exists_lem_1288 h s (d.smul 4))
  obtain ⟨l, hl⟩ := core_arithmetic_exists_lem_898 h.matrixDef_210 χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := core_arithmetic_exists_lem_486 h'.matrixDef_210 (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 l, by
    rw [show 2 • (2 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 l = IsPolynomialRingsIffPred36 l by module]; exact core_arithmetic_mem_lem_1146 l, (core_arithmetic_iff_lem_834 h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := polynomial_rings_iff_lem_140.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • IsPolynomialRingsIffPred36 l) = 4 • a' + 2 • IsPolynomialRingsIffPred36 l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem abs_exists_lem_188 (j : ℕ) : ∀ a : PolynomialRingsStruct384 n, 2 ^ j • a ∈ MatrixLinearNs2444 n → ∃ a', 2 ^ j • a' ∈ MatrixLinearNs2444 n ∧ CoreArithmeticInjNs2 E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.convex_measure_exists_lem_240 h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := CoreArithmeticInjNs2.det_eq_lem_278 h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem core_arithmetic_mem_lem_156 (d : CoreArithmeticNs834 a) (d' : CoreArithmeticNs834 a') (d'' : CoreArithmeticNs834 b') (p : CoreArithmeticInjNs2 E θ θ' a a') (q : CoreArithmeticInjNs2 E θ θ' a b') :
    a' - b' ∈ MatrixLinearNs2444 n := by
  have := CoreArithmeticInjNs2.add h h' t s s' o d d.mvpoly_poly_eq_lem_14 p (q.mvpoly_poly_eq_lem_14 h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.mvpoly_poly_eq_lem_14)

theorem core_arithmetic_mem_of_matrix_lem_12 (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : PolynomialRingsStruct384 n, 2 ^ j • a ∈ MatrixLinearNs2444 n →
    2 ^ j • mvpolyPolyMvpolyDef_106 A a ∈ MatrixLinearNs2444 n ∧ CoreArithmeticInjNs2 E θ θ' a (mvpolyPolyMvpolyDef_106 A a) := by
  let Γ : AddSubgroup (PolynomialRingsStruct384 n × PolynomialRingsStruct384 n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ MatrixLinearNs2444 n ∧ 2 ^ j • x.2 ∈ MatrixLinearNs2444 n ∧ CoreArithmeticInjNs2 E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        CoreArithmeticInjNs2.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.mvpoly_poly_eq_lem_14 h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have val_iff_lem_160 : ∀ {a : PolynomialRingsStruct384 n}, 2 ^ j • a ∈ MatrixLinearNs2444 n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • IsPolynomialRingsIffPred36 x := fun {a} =>
    polynomial_rings_iff_lem_140.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => abs_exists_lem_188 h h' t s s' o j _ (val_iff_lem_160.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => val_iff_lem_160.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := val_iff_lem_160.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • IsPolynomialRingsIffPred36 (ε i), b i)) ⟨val_iff_lem_160.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, IsPolynomialRingsIffPred36, ε, mvpolyPolyMvpolyDef_106, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem core_arithmetic_eq_lem_5498 (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : PolynomialRingsStruct384 n, 2 ^ j • a ∈ MatrixLinearNs2444 n →
    mvpolyPolyMvpolyDef_106 B (mvpolyPolyMvpolyDef_106 A a) - a ∈ MatrixLinearNs2444 n ∧ ∀ a', CoreArithmeticNs834 a' → (CoreArithmeticInjNs2 E θ θ' a a' ↔ a' - mvpolyPolyMvpolyDef_106 A a ∈ MatrixLinearNs2444 n) := by
  obtain ⟨A, hA⟩ := core_arithmetic_mem_of_matrix_lem_12 h h' t s s' o j
  obtain ⟨B, hB⟩ := core_arithmetic_mem_of_matrix_lem_12 h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨core_arithmetic_mem_lem_156 h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => core_arithmetic_mem_lem_156 h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.convex_measure_exists_lem_240 h h' (by simp) l⟩⟩

end CoreArithmeticNs1650.K

end
