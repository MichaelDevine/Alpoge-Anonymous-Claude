module
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticIff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3406.CoreArithmeticNs908

theorem convex_measure_eq_zero_lem_788 (γ e : ℝ) : card_exists_lem_2 γ e 0 = 0 := rfl

theorem convex_measure_eq_zero_lem_38 (γ e : ℝ) (N : ℕ) : card_exists_lem_2 γ e (N + 1) = matrixLinearDef_20 γ e (card_exists_lem_2 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem convex_measure_eq_lem_1720 (γ : ℝ) (om : ℕ → ℝ) : IsCoreArithmeticIffPred82 γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem convex_measure_le_lem_1264 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : IsCoreArithmeticIffPred82 γ om (i + 1) = om i := by
  simp [IsCoreArithmeticIffPred82]

theorem convex_measure_le_lem_2654 {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem core_arithmetic_le_lem_5396 {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem convex_measure_le_lem_62 {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem polynomial_rings_le_lem_10 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ matrixLinearDef_20 γ e om i := by
  have h1 := le_max_right ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  linarith

theorem convex_measure_le_lem_3604 {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (matrixLinearDef_20 γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : IsCoreArithmeticIffPred82 γ om (i + 1) ≤ IsCoreArithmeticIffPred82 γ om i := by
    rw [convex_measure_le_lem_1264]
    cases i with
    | zero => rw [convex_measure_eq_lem_1720]; linarith [le_max_right γ 0]
    | succ k => rw [convex_measure_le_lem_1264]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((IsCoreArithmeticIffPred82 γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  linarith

theorem abs_le_lem_1620 {γ : ℝ} {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (h : ∀ i, om i ≤ matrix_linear_mem_lem_1432 i) (i : ℕ) : IsCoreArithmeticIffPred82 γ om i ≤ IsCoreArithmeticIffPred82 γ matrix_linear_mem_lem_1432 i := by
  cases i with
  | zero => rw [convex_measure_eq_lem_1720, convex_measure_eq_lem_1720]; linarith [h 0]
  | succ k => rw [convex_measure_le_lem_1264, convex_measure_le_lem_1264]; exact h k

theorem core_arithmetic_le_lem_100 {γ e : ℝ} {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (h : ∀ i, om i ≤ matrix_linear_mem_lem_1432 i) (i : ℕ) :
    matrixLinearDef_20 γ e om i ≤ matrixLinearDef_20 γ e matrix_linear_mem_lem_1432 i := by
  have hp := abs_le_lem_1620 (γ := γ) h i
  have a1 : max ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) 0 ≤ max ((IsCoreArithmeticIffPred82 γ matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  linarith

theorem convex_measure_le_lem_3346 {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : matrixLinearDef_20 γ e' om i ≤ matrixLinearDef_20 γ e om i := by
  have a1 : max ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e') 0 ≤ max ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  linarith

theorem convex_measure_le_lem_1658 {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : matrixLinearDef_20 γ 0 om i - e ≤ matrixLinearDef_20 γ e om i := by
  have a1 := core_arithmetic_le_lem_5396 (x := (IsCoreArithmeticIffPred82 γ om i + om i) / 2) he
  have a2 := core_arithmetic_le_lem_5396 (x := (om i + om (i + 1)) / 2) he
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146, sub_zero]
  linarith

theorem convex_measure_le_lem_3452 {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    matrixLinearDef_20 γ 0 om i - c ≤ matrixLinearDef_20 γ 0 (fun k => om k - c) i := by
  have hp : IsCoreArithmeticIffPred82 γ (fun k => om k - c) i = IsCoreArithmeticIffPred82 γ om i - c := by
    cases i with
    | zero => rw [convex_measure_eq_lem_1720, convex_measure_eq_lem_1720]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [convex_measure_le_lem_1264, convex_measure_le_lem_1264]
  have a1 := core_arithmetic_le_lem_5396 (x := (IsCoreArithmeticIffPred82 γ om i + om i) / 2) hc
  have a2 := core_arithmetic_le_lem_5396 (x := (om i + om (i + 1)) / 2) hc
  rw [show (IsCoreArithmeticIffPred82 γ om i + om i) / 2 - c = (IsCoreArithmeticIffPred82 γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146, sub_zero, hp]
  linarith

theorem core_arithmetic_eq_lem_10344 {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    matrixLinearDef_20 γ 0 (fun k => γ * om k) i = γ * matrixLinearDef_20 1 0 om i := by
  have hp : IsCoreArithmeticIffPred82 γ (fun k => γ * om k) i = γ * IsCoreArithmeticIffPred82 1 om i := by
    cases i with
    | zero =>
      rw [convex_measure_eq_lem_1720, convex_measure_eq_lem_1720, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [convex_measure_le_lem_1264, convex_measure_le_lem_1264]
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146, sub_zero, hp]
  rw [show (γ * IsCoreArithmeticIffPred82 1 om i + γ * om i) / 2 = γ * ((IsCoreArithmeticIffPred82 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    convex_measure_le_lem_62 hγ, convex_measure_le_lem_62 hγ]
  ring

theorem convex_measure_le_lem_2340 (γ e : ℝ) (N i : ℕ) : 0 ≤ card_exists_lem_2 γ e N i := by
  cases N with
  | zero => simp [convex_measure_eq_zero_lem_788]
  | succ N => rw [convex_measure_eq_zero_lem_38]; exact polynomial_rings_le_lem_10 _ _ _ _

theorem convex_measure_le_lem_1464 {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (card_exists_lem_2 γ e N) := by
  induction N with
  | zero => intro a b _; simp [convex_measure_eq_zero_lem_788]
  | succ N ih => rw [convex_measure_eq_zero_lem_38]; exact convex_measure_le_lem_3604 ih

theorem convex_measure_le_lem_3744 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : card_exists_lem_2 γ e N i ≤ card_exists_lem_2 γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [convex_measure_eq_zero_lem_788, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : IsCoreArithmeticIffPred82 γ (card_exists_lem_2 γ e N) i ≤ IsCoreArithmeticIffPred82 γ (card_exists_lem_2 γ e N) (i + 1) + max γ 0 := by
      rw [convex_measure_le_lem_1264]
      cases i with
      | zero => rw [convex_measure_eq_lem_1720]
      | succ k => rw [convex_measure_le_lem_1264]; exact ih k
    have a1 := convex_measure_le_lem_2654 hg (show (IsCoreArithmeticIffPred82 γ (card_exists_lem_2 γ e N) i + card_exists_lem_2 γ e N i) / 2 - e ≤
      (IsCoreArithmeticIffPred82 γ (card_exists_lem_2 γ e N) (i + 1) + card_exists_lem_2 γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := convex_measure_le_lem_2654 hg (show (card_exists_lem_2 γ e N i + card_exists_lem_2 γ e N (i + 1)) / 2 - e ≤
      (card_exists_lem_2 γ e N (i + 1) + card_exists_lem_2 γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [convex_measure_eq_zero_lem_38]
    simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
    linarith

theorem convex_measure_le_lem_4164 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : card_exists_lem_2 γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, card_exists_lem_2 γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [convex_measure_eq_zero_lem_788]
    | succ N ih =>
      have n0 := convex_measure_le_lem_2340 γ e N 0
      have n1 := convex_measure_le_lem_2340 γ e N 1
      have a1 : card_exists_lem_2 γ e N 1 ≤ card_exists_lem_2 γ e N 0 := convex_measure_le_lem_1464 he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have mvpoly_poly_eq_lem_1986 : convexMeasureDef_308 γ e (card_exists_lem_2 γ e N) 0 ≤ (card_exists_lem_2 γ e N 0 + max γ 0 + card_exists_lem_2 γ e N 0) / 2 := by
        unfold convexMeasureDef_308; rw [convex_measure_eq_lem_1720]; exact max_le (by linarith) (by linarith)
      have polynomial_rings_eq_lem_4406 : convexMeasureDef_146 e (card_exists_lem_2 γ e N) 0 ≤ (card_exists_lem_2 γ e N 0 + card_exists_lem_2 γ e N 1) / 2 := by
        show max ((card_exists_lem_2 γ e N 0 + card_exists_lem_2 γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : card_exists_lem_2 γ e (N + 1) 0 = (convexMeasureDef_308 γ e (card_exists_lem_2 γ e N) 0 + convexMeasureDef_146 e (card_exists_lem_2 γ e N) 0) / 2 := by
        rw [convex_measure_eq_zero_lem_38]; rfl
      rw [ht]
      push_cast
      linarith
  exact (convex_measure_le_lem_1464 he N (Nat.zero_le i)).trans (h0 N)

theorem measurable_eq_zero_lem_4 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : card_exists_lem_2 γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [convex_measure_eq_zero_lem_38, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : IsCoreArithmeticIffPred82 γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [convex_measure_eq_lem_1720, hg]; simp
      | succ k => rw [convex_measure_le_lem_1264]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((IsCoreArithmeticIffPred82 γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurable_eq_lem_224 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => card_exists_lem_2 (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [convex_measure_eq_zero_lem_788, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => IsCoreArithmeticIffPred82 (γ μ) (card_exists_lem_2 (γ μ) e N) i := by
      cases i with
      | zero => simp only [convex_measure_eq_lem_1720]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [convex_measure_le_lem_1264]; exact ih k
    have hx : Measurable fun μ => max ((IsCoreArithmeticIffPred82 (γ μ) (card_exists_lem_2 (γ μ) e N) i + card_exists_lem_2 (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((card_exists_lem_2 (γ μ) e N i + card_exists_lem_2 (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [convex_measure_eq_zero_lem_38, matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
    exact (hx.add hy).div_const 2

theorem abs_le_lem_1796 {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : card_exists_lem_2 γ 0 N = fun i => γ * card_exists_lem_2 1 0 N i := by
  induction N with
  | zero => funext i; simp [convex_measure_eq_zero_lem_788]
  | succ N ih => rw [convex_measure_eq_zero_lem_38, convex_measure_eq_zero_lem_38, ih]; funext i; exact core_arithmetic_eq_lem_10344 hγ _ i

theorem abs_le_lem_534 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : card_exists_lem_2 γ e N i ≤ card_exists_lem_2 γ 0 N i := by
  induction N generalizing i with
  | zero => simp [convex_measure_eq_zero_lem_788]
  | succ N ih =>
    rw [convex_measure_eq_zero_lem_38, convex_measure_eq_zero_lem_38]
    exact (convex_measure_le_lem_3346 he _ i).trans (core_arithmetic_le_lem_100 ih i)

theorem abs_le_lem_2138 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : card_exists_lem_2 γ 0 N i - e * N ≤ card_exists_lem_2 γ e N i := by
  induction N generalizing i with
  | zero => simp [convex_measure_eq_zero_lem_788]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := convex_measure_le_lem_3452 (γ := γ) hc (card_exists_lem_2 γ 0 N) i
    have h2 := core_arithmetic_le_lem_100 (γ := γ) (e := 0) (om := fun k => card_exists_lem_2 γ 0 N k - e * N) (matrix_linear_mem_lem_1432 := card_exists_lem_2 γ e N)
      (fun k => by show card_exists_lem_2 γ 0 N k - e * N ≤ card_exists_lem_2 γ e N k; linarith [ih k]) i
    have h3 := convex_measure_le_lem_1658 (γ := γ) he (card_exists_lem_2 γ e N) i
    rw [convex_measure_eq_zero_lem_38, convex_measure_eq_zero_lem_38]
    push_cast
    linarith

theorem convex_measure_le_lem_1630 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * card_exists_lem_2 1 0 N i - e * N ≤ card_exists_lem_2 γ e N i ∧ card_exists_lem_2 γ e N i ≤ γ * card_exists_lem_2 1 0 N i := by
  have hs : card_exists_lem_2 γ 0 N i = γ * card_exists_lem_2 1 0 N i := by rw [abs_le_lem_1796 hγ N]
  exact ⟨hs ▸ abs_le_lem_2138 he N i, hs ▸ abs_le_lem_534 he N i⟩

theorem abs_le_lem_1942 {γ γ' D : ℝ} {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (h : ∀ i, |om i - matrix_linear_mem_lem_1432 i| ≤ D) (i : ℕ) :
    |IsCoreArithmeticIffPred82 γ om i - IsCoreArithmeticIffPred82 γ' matrix_linear_mem_lem_1432 i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [convex_measure_eq_lem_1720, convex_measure_eq_lem_1720, show om 0 + max γ 0 - (matrix_linear_mem_lem_1432 0 + max γ' 0) = (om 0 - matrix_linear_mem_lem_1432 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [convex_measure_le_lem_1264, convex_measure_le_lem_1264]; linarith [h k]

theorem abs_le_lem_1562 {γ γ' e D : ℝ} {om matrix_linear_mem_lem_1432 : ℕ → ℝ} (h : ∀ i, |om i - matrix_linear_mem_lem_1432 i| ≤ D) (i : ℕ) :
    |matrixLinearDef_20 γ e om i - matrixLinearDef_20 γ' e matrix_linear_mem_lem_1432 i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (abs_le_lem_1942 (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e) ((IsCoreArithmeticIffPred82 γ' matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(IsCoreArithmeticIffPred82 γ om i + om i) / 2 - e - ((IsCoreArithmeticIffPred82 γ' matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have log_sum_prod_exists_lem := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((matrix_linear_mem_lem_1432 i + matrix_linear_mem_lem_1432 (i + 1)) / 2 - e)| ≤ D)
  have h_step_hyp_12540 := abs_le.1 m1
  have h_step_hyp_59498 := abs_le.1 log_sum_prod_exists_lem
  simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_le_lem_402 {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |card_exists_lem_2 γ e N i - card_exists_lem_2 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [convex_measure_eq_zero_lem_788]
  | succ N ih =>
    rw [convex_measure_eq_zero_lem_38, convex_measure_eq_zero_lem_38]
    refine (abs_le_lem_1562 ih i).trans (le_of_eq ?_)
    push_cast
    ring

end AnalyticZeroFree.CoreArithmeticNs3406.CoreArithmeticNs908
