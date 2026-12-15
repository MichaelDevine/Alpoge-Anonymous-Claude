module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
public import Proofs.CoreArithmetic.CoreArithmeticNs1216CoreArithmetic804Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixExistsInjPart2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs1216
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable (A : MatrixLinearNs110) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem matrix_eq_lem_1088 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ tensorLiouvilleDef_10 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.convex_measure_prop_of_matrix_lem_4 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((core_arithmetic_iff_lem_578 (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.coeffAbsSumDef ℓ _ hK q hq, convex_measure_mem_lem_446]
  exact (matrix_le_lem_6 _ inf_le_right).trans (matrix_le_lem_4 _ _)

theorem witt_subspace_eq_of_matrix_inj_lem_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ tensorLiouvilleDef_10 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := matrix_exists_of_inj_lem ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (matrix_eq_lem_1088 A ℓ hq hX).le)
  rw [← hst, ← submodule_matrix_abs_lt_lem]
  exact matrix_le_lem_8 t bot_le

theorem witt_subspace_eq_of_matrix_inj_lem_8 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.core_arithmetic_eq_of_matrix_lem_630 t (witt_subspace_eq_of_matrix_inj_lem_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem matrix_det_inj_ne_zero_lem_2 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem witt_subspace_eq_of_matrix_det_lem {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toCoreArithmeticNs170.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (matrix_le_lem_6 p h) (sum_le_of_matrix_lem_28 p _),
    witt_subspace_eq_of_matrix_inj_lem_8 A ℓ (matrix_det_inj_ne_zero_lem_2 hp) (convex_measure_le_lem_3976 _) hY]

theorem padic_val_matrix_eq_lem {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.coeffAbsSumDef ℓ _ (convex_measure_le_lem_3976 _) q hq, card_eq_lem_430 _ (Nat.cast_nonneg _)]
  simp

theorem matrix_eq_lem_1322 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).tensorLiouvilleDef_10 (matrixDef_76 R fun _ => i) := by
  have hd : ∀ x : ι → M.W, arithmeticAction M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [matrix_sum_iff_lem_12, Matrix.diagonal_apply, ite_smul]
  refine submodule_iff_lem_212 fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨sum_le_of_matrix_lem_28 _ U ⟨x, hx, rfl⟩, fun _ => x i, submodule_iff_lem_6.2 fun _ => submodule_iff_lem_6.1 hx i, ?_⟩
    funext; simp [convex_measure_eq_lem_5700, core_arithmetic_iff_lem_188, hd]
  · refine ⟨Function.update y i (u ()), submodule_iff_lem_6.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using submodule_iff_lem_6.1 hu ()
      · simpa [hk] using submodule_iff_lem_6.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, convex_measure_eq_lem_5700, core_arithmetic_iff_lem_188] using congrFun e ()
      · simp [hd, hk]

theorem padic_val_det_eq_of_matrix_lem_2 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← matrix_eq_lem_46, (A.pl ℓ).T.rel_add (matrix_le_lem_6 a (sum_le_of_matrix_lem_28 b _)) (sum_le_of_matrix_lem_28 a _),
      witt_subspace_eq_of_matrix_inj_lem_8 A ℓ (matrix_det_inj_ne_zero_lem_2 ha) (convex_measure_le_lem_3976 _)
        ((A.pl ℓ).T.matrix_mem_fld_2 b _ (convex_measure_le_lem_3976 _))]
  refine core_arithmetic_prop_of_matrix_det_lem_6 (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb matrix_linear_eq_lem_13958 artin_galois_le_lem_2990 => ?_) (fun c a hc ha mvpoly_poly_eq_lem_1066 h_step_hyp_58318 => ?_) hp
  · simp [f, (A.pl ℓ).T.convex_measure_eq_zero_lem_766]
  · simp only [f]
    rw [matrix_eq_lem_1322, (A.pl ℓ).T.prop_fld_2318, ← (A.pl ℓ).T.matrix_linear_eq_of_matrix_lem_10,
      Sub.core_arithmetic_eq_of_matrix_lem_14 (core_arithmetic_eq_of_inj_lem_82 fun _ _ _ => Subsingleton.elim _ _), padic_val_matrix_eq_lem A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.core_arithmetic_eq_of_matrix_lem_14 e, (A.pl ℓ).T.convex_measure_eq_zero_lem_766, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, mvpoly_poly_eq_lem_1066, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at h_step_hyp_58318
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h_step_hyp_58318

end PlacedTensorLiouville.CoreArithmeticNs1216
