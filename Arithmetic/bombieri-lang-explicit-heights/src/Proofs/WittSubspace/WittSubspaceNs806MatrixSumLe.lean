module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562
public import Proofs.CoreArithmetic.CoreArithmeticNs1216CoreArithmetic804
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem matrix_sum_le_lem {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact submodule_matrix_iff_lem.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (matrix_eq_zero_lem_80 t t' x).symm⟩

theorem padic_val_le_of_matrix_lem {ℓ : ℕ} (hT : T.MatrixLinearNs ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.tensorPower (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ convex_measure_le_lem_3976 c hc, e]
  refine (matrix_sum_le_lem _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← matrix_eq_lem_46]
  exact matrix_le_lem_6 _ ((matrix_le_lem_6 _ hY).trans (sum_le_of_matrix_lem_28 _ _))

theorem witt_subspace_eq_lem_1408 (hI : T.ConvexMeasureNs26 I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.tensorPower q I) + T.rel Y (T.tensorPower q (T.o.pow ι)) = ENNReal.ofReal (q * T.artinGaloisDef_56 I) := by
  have e : T.rel Y (T.tensorPower q (T.o.pow ι)) = T.rel Y (T.tensorPower q I) :=
    T.matrix_linear_le_lem_34 (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.matrix_linear_eq_lem_12718 Y, ← T.rel_add le_sup_right (sup_le hY (CoreArithmeticNs1216.core_arithmetic_le_lem_2362 hI hq)),
    CoreArithmeticNs1216.convex_measure_eq_lem_3168 hI hq]

theorem witt_subspace_eq_lem_3118 (hI : T.ConvexMeasureNs26 I) (hI' : T.ConvexMeasureNs26 I') (hr : T.artinGaloisDef_56 I = T.artinGaloisDef_56 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.tensorPower q (T.o.pow ι) = Y' ⊔ T.tensorPower q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.tensorPower q I) = T.rel I' (Y' ⊔ T.tensorPower q I') := by
  have e := witt_subspace_eq_lem_1408 hI hY hq
  have e' := witt_subspace_eq_lem_1408 hI' hY' hq
  have fin : T.rel Y' (T.tensorPower q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.matrix_linear_eq_lem_12718 Y (T.tensorPower q (T.o.pow ι)), h, T.matrix_linear_eq_lem_12718, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem witt_subspace_le_lem_8 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.tensorPower (n * q) I) ≤ n * T.rel I (Y ⊔ T.tensorPower q I) := by
  induction n with
  | zero => simp [T.convex_measure_eq_zero_lem_766, convex_measure_mem_lem_46 hI]
  | succ n ih =>
    have card_le_lem_910 : T.rel (Y ⊔ T.tensorPower (n * q) I) (Y ⊔ T.tensorPower ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.tensorPower q I) := by
      have hC : Y ⊔ T.tensorPower q I ∈ T.C ι := (T.C ι).sup_mem hY (T.submodule_lt_lem_10 _ _ hI)
      rw [T.core_arithmetic_le_lem_3660 le_sup_left, ← convex_measure_eq_lem_4098 (n * q) hI hC, convex_measure_eq_lem_2176 _ hY (T.submodule_lt_lem_10 _ _ hI), ← core_arithmetic_eq_lem_15122 _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.convex_measure_le_lem_3936 _ (sup_le_sup_right (T.polynomial_rings_le_lem_388 _ (by positivity) Y hY) _)
    refine (T.convex_measure_le_lem_2974 _ (Y ⊔ T.tensorPower (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih card_le_lem_910

theorem witt_subspace_le_lem_840 {H : ℕ → T.Sub ι} (pure : ∀ i, T.ConvexMeasureNs26 (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.tensorPower q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.artinGaloisDef_56 (H 0)) ≤ ENNReal.ofReal (q * T.artinGaloisDef_56 (H n)) := by
  induction n with
  | zero => rw [T.convex_measure_eq_zero_lem_766 h₀, zero_add]
  | succ n ih =>
    have card_le_lem_910 := witt_subspace_eq_lem_1408 (pure (n + 1)) (mono n) hq
    rw [CoreArithmeticNs1216.core_arithmetic_eq_lem_17154 (pure n) hq] at card_le_lem_910
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.tensorPower q (H (n + 1))) :=
      T.convex_measure_le_lem_3936 _ (sup_le le_sup_left (step n))
    have h₂ := T.convex_measure_le_lem_2974 (H (n + 1)) (H n ⊔ Z) Z
    rw [T.matrix_linear_eq_lem_12718] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans card_le_lem_910.le

end PlacedTensorLiouville.WittSubspaceNs806
