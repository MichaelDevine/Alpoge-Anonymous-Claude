module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1216CoreArithmetic804Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem matrix_sum_le_lem {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (arithmeticAction M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_eq_zero_lem_80]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem padic_val_le_of_matrix_lem {ℓ : ℕ} (hT : T.MatrixLinearNs ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.tensorPower (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.matrix_mem_fld_2 _ _ convex_measure_le_lem_3976
  rw [ht]
  refine (matrix_sum_le_lem _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [matrix_eq_lem_46]; exact matrix_le_lem_6 _ hY
    _ = T.tensorPower (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.tensorPower (padicValInt ℓ c) (T.o.pow κ) := (submodule_abs_le_lem_32 _ hO convex_measure_le_lem_3976).2 (sum_le_of_matrix_lem_28 _ T.o)

theorem witt_subspace_eq_lem_1408 (hI : T.ConvexMeasureNs26 I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.tensorPower q I) + T.rel Y (T.tensorPower q (T.o.pow ι)) = ENNReal.ofReal (q * T.artinGaloisDef_56 I) := by
  have h_le_hyp_860 : T.rel Y (T.tensorPower q (T.o.pow ι)) = T.rel (Y ⊔ T.tensorPower q I) (T.tensorPower q I) := by
    rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718]
    refine CoreArithmeticNs3730.matrix_linear_le_lem_34 _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [h_le_hyp_860, ← T.rel_add le_sup_right (sup_le hY (T.polynomial_rings_le_lem_388 q hq I hI.1)), CoreArithmeticNs1216.convex_measure_eq_lem_3168 hI hq]

theorem witt_subspace_eq_lem_3118 (hI : T.ConvexMeasureNs26 I) (hI' : T.ConvexMeasureNs26 I') (hr : T.artinGaloisDef_56 I = T.artinGaloisDef_56 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.tensorPower q (T.o.pow ι) = Y' ⊔ T.tensorPower q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.tensorPower q I) = T.rel I' (Y' ⊔ T.tensorPower q I') := by
  have e := witt_subspace_eq_lem_1408 hI hY hq
  have e' := witt_subspace_eq_lem_1408 hI' hY' hq
  rw [← CoreArithmeticNs3730.matrix_linear_eq_lem_12718 _ Y, h, CoreArithmeticNs3730.matrix_linear_eq_lem_12718, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem witt_subspace_le_lem_8 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.tensorPower (n * q) I) ≤ n * T.rel I (Y ⊔ T.tensorPower q I) := by
  induction n with
  | zero => simp [convex_measure_mem_lem_46 hI, T.convex_measure_eq_zero_lem_766 le_sup_right]
  | succ n ih =>
    have h_step_hyp_45530 : T.tensorPower q I ∈ T.C ι := T.submodule_lt_lem_10 q I hI
    have h_eq_hyp_4430 : T.rel (Y ⊔ T.tensorPower (n * q) I) (Y ⊔ T.tensorPower ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.tensorPower q I) := by
      rw [CoreArithmeticNs3730.core_arithmetic_le_lem_3660 _ le_sup_left,
        ← convex_measure_eq_lem_4098 ((n : ℝ) * q) hI ((T.C ι).supClosed hY h_step_hyp_45530),
        convex_measure_eq_lem_2176 _ hY h_step_hyp_45530, show T.tensorPower ((n + 1 : ℕ) * q) I = T.tensorPower (n * q) (T.tensorPower q I) by
          rw [← core_arithmetic_eq_lem_15122 _ _ hI]; push_cast; ring_nf]
      exact CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ (sup_le_sup_right (T.polynomial_rings_le_lem_388 _ (by positivity) Y hY) _)
    refine (CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _).trans ((add_le_add ih h_eq_hyp_4430).trans_eq ?_)
    push_cast; ring

theorem witt_subspace_le_lem_840 {H : ℕ → T.Sub ι} (pure : ∀ i, T.ConvexMeasureNs26 (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.tensorPower q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.artinGaloisDef_56 (H 0)) ≤ ENNReal.ofReal (q * T.artinGaloisDef_56 (H n)) := by
  induction n with
  | zero => rw [T.convex_measure_eq_zero_lem_766 h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.tensorPower q (T.o.pow ι)) = ENNReal.ofReal (q * T.artinGaloisDef_56 (H n)) := by
      rw [← T.prop_fld_2318, (pure n).2.2 q hq, CoreArithmeticNs1216.convex_measure_eq_lem_3168 (pure n) hq]
    have e := witt_subspace_eq_lem_1408 (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718, add_assoc]
    exact add_le_add (CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ (sup_le le_sup_left (step n))) ih

end PlacedTensorLiouville.WittSubspaceNs806
