module

public import Proofs.CoreArithmetic.PairAbsZmodZmod
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodLeAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Pair

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem sum_exists_lem_184 {ι : Type} (s : Finset ι) (B : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, card_abs_prod_le_lem (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem prime_zmod_eventually_lem {m : ℕ} [NeZero m] (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α))
    (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) (E : towerBound → Φ × Fin (r + 1) → ZMod m) (hE : MatrixLinearNs1134 E) {t : ℝ}
    (h_step_hyp_42726 : ∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : towerBound → Φ × Fin (r + 1) → ZMod m, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ A) ∧
      (∀ α, card_abs_prod_le_lem (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E₁ o α ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, h_step_hyp_21142⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31534
  set V : towerBound → Φ × Fin (r + 1) → ZMod m := fun o α => matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => X o' α) o with h_step_hyp_56340
  have hV : IsConvexMeasureEqPred184 V X := fun ω ω' h => by
    funext α
    simp only [h_step_hyp_56340, matrixLinearDef_666, core_arithmetic_iff_lem_206, h]
  obtain ⟨E₁, h_step_hyp_23638, hind, hpr⟩ := ConvexMeasureNs506.convex_measure_ne_lem_66 h_step_hyp_21142 hV hE
  have h_step_hyp_36020 : Indep E₁ A := ConvexMeasureNs72.convex_measure_eq_lem_6492 hind (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E₁ X)
  have hunion : card_abs_prod_le_lem (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc card_abs_prod_le_lem (fun o => E o ≠ V o) ≤ card_abs_prod_le_lem (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), card_abs_prod_le_lem (fun o => E o α ≠ V o α) := sum_exists_lem_184 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => h_step_hyp_42726 α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : card_abs_prod_le_lem (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, convex_measure_iff_lem_102.2 ⟨h_step_hyp_23638, hA, h_step_hyp_36020⟩, fun α => ?_, fun α => ?_⟩
  · refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem poly_matrix_det_eq_lem {R : Type*} [CommRing R] (r : ℕ) (s : R) : (matrixDef_820 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_820]
  · intro i j hij
    simp [matrixDef_820, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem inj_prop_lem_156 {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (sumDef_528 (r := r) s) := by
  intro x y h
  have hu : IsUnit (matrixDef_820 r s).det := by rw [poly_matrix_det_eq_lem]; exact isUnit_one
  have h' := congrArg (fun z => ((matrixDef_820 r s)⁻¹).mulVec z) h
  simp only [sumDef_528, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem inj_prop_lem_208 {m : ℕ} (v : Node2) :
    Function.Injective (absZmodZmodDef_2 (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [absZmodZmodDef_2] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply inj_prop_lem_156 (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def artinGaloisDef_1556 (m : ℕ) [NeZero m] (v : Node2) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj_prop_lem_208 v))

theorem matrix_linear_eq_of_zmod_lem_106 {m : ℕ} [NeZero m] (v : Node2) {Γ : Type} [Fintype Γ]
    {E₁ : towerBound → Φ × Fin (r + 1) → ZMod m} {Z : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ Z)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => absZmodZmodDef_2 v (E₁ o)) Z) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h ((artinGaloisDef_1556 (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def matrixLinearDef_990 (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem combinatorics_graph_eq_of_zmod_lem_84 {m : ℕ} [NeZero m] {F : towerBound → Φ × Fin (r + 1) → ZMod m} {A : towerBound → ∀ α, ZMod (Q α)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F A)) :
    CombinatoricsGraphNs454 (fun α => mvpoly_poly_eq_lem_28 (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => F o α) (fun o => A o α)) := by
  have hu := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (matrixLinearDef_990 (Q := Q) m)
  have h2 := (convex_measure_iff_lem_316 (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem combinatorics_graph_eq_of_zmod_lem_112 {m : ℕ} (v : Node2) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : absZmodZmodDef_2 v e α = absZmodZmodDef_2 v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show sumDef_528 (u : ZMod m) (fun l => e (α.1, l)) α.2 = sumDef_528 (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem zmod_eq_lem_1118 {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((sumDef_528 u x i : ℤ) : ZMod m) = sumDef_528 (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem zmod_eq_lem_554 {m : ℕ} (v : Node2) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    absZmodZmodDef_2 v (fun β => (x β : ZMod m)) α = ((polynomial_rings_eq_lem_6924 v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (zmod_eq_lem_1118 u (fun l => x (α.1, l)) α.2).symm

private theorem abs_le_lem_102 (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem abs_le_lem_1244 (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(polynomial_rings_eq_lem_6924 v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := core_arithmetic_eq_lem_15176 u rfl
    show |((sumDef_528 u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_abs_hyp_36 : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast abs_le_lem_102 _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => h_abs_hyp_36 l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem combinatorics_graph_ne_of_abs_zmod_lem {m : ℕ} [NeZero m] (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A))
    (E₁ : towerBound → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, card_abs_prod_le_lem (fun o => E₁ o β ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    card_abs_prod_le_lem (fun o => absZmodZmodDef_2 v (E₁ o) α + matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => A o' α) o ≠
             matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => IsZmodZmodEqPred2 (A o') (polynomial_rings_eq_lem_6924 v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, h_step_hyp_21142⟩ := convex_measure_iff_lem_102.1 h_step_hyp_31534
  have h_step_hyp_15150 : MatrixLinearNs1134 fun o => A o α := ((convex_measure_iff_lem_316 (E := fun β o => A o β)).1 hA).1 α
  set d : towerBound → ℤ := fun o => polynomial_rings_eq_lem_6924 v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono h_step_hyp_21142.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    abs_le_lem_1244 v core_arithmetic_eq_lem_15176 (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_ne_lem_50 h_step_hyp_15150 hI hb
  have hrows : card_abs_prod_le_lem (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (sum_exists_lem_184 _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o' => X o' (α.1, l)) o)
    (C := fun o => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => A o α) d) o ≠ core_arithmetic_iff_lem_206 (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC coeff_ne_zero_of_val_lem
    apply coeff_ne_zero_of_val_lem
    push Not at hB hC
    have e1 : absZmodZmodDef_2 v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [combinatorics_graph_eq_of_zmod_lem_112 v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact zmod_eq_lem_554 v _ α
    rw [e1]
    change (d o : ZMod m) + ((core_arithmetic_iff_lem_206 (fun o => A o α) o : ℤ) : ZMod m) = ((core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end ArtinDedekindLSeries.Pair
