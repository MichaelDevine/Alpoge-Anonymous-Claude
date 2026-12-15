module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {Φ : Type} {r : ℕ}

theorem abs_le_lem_248 {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |matrixDef_820 r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases artin_galois_eq_lem_4524 : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm artin_galois_eq_lem_4524] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp artin_galois_eq_lem_4524)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [matrixDef_820]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem abs_sum_le_lem_30 {r : ℕ} (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(IsAbsLePred v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [IsAbsLePred, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [IsAbsLePred, sumDef_528, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((matrixDef_820 r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((matrixDef_820 r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((matrixDef_820 r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast abs_le_lem_248 (core_arithmetic_eq_lem_15176 u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem convex_measure_eq_lem_6210 (v : Node2) (x y : Φ × Fin (r + 1) → ℤ) :
    polynomial_rings_eq_lem_6924 v (x + y) = polynomial_rings_eq_lem_6924 v x + polynomial_rings_eq_lem_6924 v y := by
  funext p
  cases v <;> simp [polynomial_rings_eq_lem_6924, IsAbsLePred, sumDef_528, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem sum_exists_lem_140 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem sum_exists_lem_80 {ι : Type} [Fintype ι] (E : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i, E i ω) ≤ ∑ i, card_abs_prod_le_lem (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold card_abs_prod_le_lem
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem abs_zmod_ne_lem_4 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem zmod_ne_of_abs_lem_2 {N : ℕ} [NeZero N] {X : towerBound → ZMod N} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    card_abs_prod_le_lem (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_ne_lem_50 hX hi hb

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952
