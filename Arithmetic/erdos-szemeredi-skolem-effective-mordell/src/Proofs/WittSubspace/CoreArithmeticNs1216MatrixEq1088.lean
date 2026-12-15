module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
public import Proofs.CoreArithmetic.CoreArithmeticNs1216CoreArithmetic804
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixExistsInj

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs1216
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable (A : MatrixLinearNs110) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem matrix_eq_lem_1088 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ tensorLiouvilleDef_10 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.convex_measure_prop_of_matrix_lem_4 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((core_arithmetic_iff_lem_578 (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.coeffAbsSumDef ℓ _ hK q hq, convex_measure_mem_lem_446]
  exact submodule_matrix_iff_lem_4.2 inf_le_right
theorem witt_subspace_eq_of_matrix_inj_lem_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ tensorLiouvilleDef_10 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := matrix_exists_of_inj_lem ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (matrix_eq_lem_1088 A ℓ hq hX).le)
  rw [← e, ← submodule_matrix_abs_lt_lem]
  exact matrix_le_lem_8 t bot_le
theorem witt_subspace_eq_of_matrix_inj_lem_8 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.core_arithmetic_eq_of_matrix_lem_630 t (witt_subspace_eq_of_matrix_inj_lem_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem matrix_det_inj_ne_zero_lem_2 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem witt_subspace_eq_of_matrix_det_lem {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (matrix_le_lem_6 p h) (sum_le_of_matrix_lem_28 p _),
    witt_subspace_eq_of_matrix_inj_lem_8 A ℓ (matrix_det_inj_ne_zero_lem_2 hp) (convex_measure_le_lem_3976 _) hY]
theorem padic_val_matrix_eq_lem {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.coeffAbsSumDef ℓ _ (convex_measure_le_lem_3976 _) q hq, card_eq_lem_430 _ (Nat.cast_nonneg _)]
  simp
theorem matrix_eq_lem_1322 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).tensorLiouvilleDef_10 (matrixDef_76 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arithmeticAction M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [matrix_sum_iff_lem_12, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (sum_le_of_matrix_lem_28 _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, submodule_iff_lem_6.2 fun _ => submodule_iff_lem_6.1 hx i, ?_⟩
    funext u
    simp [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, core_arithmetic_iff_lem_188, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), submodule_iff_lem_6.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using submodule_iff_lem_6.1 hz ()
      · simpa [hk] using submodule_iff_lem_6.1 hy k
    · have := congrFun e ()
      simp only [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, core_arithmetic_iff_lem_188, Pi.smul_apply] at this
      simp [hact, this]
theorem padic_val_det_eq_of_matrix_lem_2 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← matrix_eq_lem_46, witt_subspace_eq_of_matrix_det_lem A ℓ ha ((A.pl ℓ).T.matrix_mem_fld_2 b _ (convex_measure_le_lem_3976 _)) (sum_le_of_matrix_lem_28 b _)]
  refine core_arithmetic_prop_of_matrix_det_lem_6 (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matrix_eq_lem, CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078]
  · have hsplit : matrixDef_76 ℤ (fun _ : Unit => i) * (matrixDef_76 ℤ fun _ : Unit => i).transpose = 1 :=
      core_arithmetic_eq_of_inj_lem_82 (Function.injective_of_subsingleton _)
    rw [matrix_eq_lem_1322, CoreArithmeticNs3730.prop_fld_2318, ← CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10, core_arithmetic_eq_of_matrix_lem_14 hsplit, padic_val_matrix_eq_lem A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [core_arithmetic_eq_of_matrix_lem_14 hinv, CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end PlacedTensorLiouville.CoreArithmeticNs1216
