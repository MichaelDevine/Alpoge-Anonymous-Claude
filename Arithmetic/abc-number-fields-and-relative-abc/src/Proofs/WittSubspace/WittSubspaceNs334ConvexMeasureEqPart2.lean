import Proofs.WittSubspace.WittSubspaceNs334SumPrime2
import Proofs.WittSubspace.WittSubspaceNs334Matrix622Part2

section

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs1064
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2 ConvexMeasureNs2026 WittSubspaceNs806

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_of_matrix_lem_88 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) := by
  have h := A.B.matrix_fld_12 ℓ (matrixMatrixDef_262 (𝓞 A.F) t) S
  rwa [A.B.matrix_eq_fld_2, show matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 A.F) t) =
      matrixMatrixDef_262 A.F t by ext k i; simp [matrixLinearDef_18, matrixMatrixDef_262]] at h

theorem core_arithmetic_eq_lem_14748 : A.B.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub ι) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow ι :=
  CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 (A.B.prop_fld_224 ℓ ⊤).1 CoreArithmeticNs1216.card_eq_zero_lem_52 (A.B.prop_fld_224 ℓ ⊤).1.2.1 (by
    rw [(A.B.prop_fld_224 ℓ ⊤).2, CoreArithmeticNs1216.matrix_card_le_lem_34, ConvexMeasureNs826.card_eq_lem_38, A.mass_2, mul_one])

theorem witt_subspace_eq_of_matrix_lem_118 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (s.inf fun j => (S j).tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (t j))) =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.IsPolynomialRingsExistsPred102 ℓ (S j)).tensorLiouvilleDef_10 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using core_arithmetic_eq_lem_14748 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.core_arithmetic_eq_of_matrix_prime_lem_12, ih, inf_assoc,
        inf_comm (s.inf _)]

open Classical in
theorem witt_subspace_eq_lem_3514 (U : ι → A.M.Sub Unit) : A.B.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) =
    Finset.univ.inf fun j => (A.B.IsPolynomialRingsExistsPred102 ℓ (U j)).tensorLiouvilleDef_10 fun (_ : Unit) i => if i =
        j then 1 else 0 := by
  have h := witt_subspace_eq_of_matrix_lem_118 A ℓ Finset.univ (fun j : ι => matrixDef_76 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, matrixMatrixDef_262 A.F (matrixDef_76 ℤ fun _ : Unit => j) = matrixDef_76 A.F fun _ : Unit => j from
    fun j => core_arithmetic_eq_lem_510 (Int.castRingHom A.F) _] at h
  rw [show ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = Finset.univ.inf fun j => (U j).tensorLiouvilleDef_10 (matrixDef_76 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => submodule_iff_lem_6.2 fun j => ?_
  have := (A.B.prop_fld_224 ℓ (U j)).1.2.1 (core_arithmetic_iff_lem_32.1
      (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j)))
  rwa [matrix_mem_lem_262] at this

theorem log_ne_zero_of_matrix_lem {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.logPrimeSumDef_10 t S ≠ ∞) :
    A.B.matrixMatrixPrimeDef ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem witt_subspace_eq_lem_1486 (u : ℤ) (e : ℕ) : matrixMatrixDef_262 A.F (ev u e) = matrixDef_770 ((u : A.F), 1) e := by
  ext k i
  simp [matrixDef_770]

theorem witt_subspace_eq_lem_1184 (n : ℕ) : matrixMatrixDef_262 A.F (shift n) = matrixCoeffDef_6 X n n := by
  ext r i
  simp [witt_subspace_eq_lem_1288]

theorem padic_val_ne_zero_lem_8 (n e : ℕ) : matrixMatrixDef_262 A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem padic_val_le_lem_10 (Γ : A.M.Sub (Fin e))
    (hlg : ConvexMeasureNs826.matrixLinearDef_900 (Γ.map (matrixMatrixDef_262 A.F (ev u e))) = ConvexMeasureNs826.matrixLinearDef_900 (Γ.map (matrixMatrixDef_262 A.F (ev 0 e)))) (n : ℕ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (Γ.map (matrixMatrixDef_262 A.F (ev u e)))) ((A.B.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ⊔
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (n * padicValInt ℓ u) (A.B.IsPolynomialRingsExistsPred102 ℓ (Γ.map (matrixMatrixDef_262 A.F (ev u e))))) ≤
      n * A.B.matrixMatrixPrimeDef ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.prop_fld_224 ℓ Γ).1
  refine (witt_subspace_le_lem_8 (A.B.prop_fld_224 ℓ _).1.1 ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_mem_fld_2 _ _ hΓ.1)
      (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [witt_subspace_eq_lem_3118 (A.B.prop_fld_224 ℓ _).1 (A.B.prop_fld_224 ℓ (Γ.map (matrixMatrixDef_262 A.F (ev 0 e)))).1
    (by rw [(A.B.prop_fld_224 ℓ _).2, (A.B.prop_fld_224 ℓ _).2, hlg]) (convex_measure_eq_of_matrix_lem_88 A ℓ _ Γ) (convex_measure_eq_of_matrix_lem_88 A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padic_val_le_of_matrix_lem (A.B.coeffAbsSumDef ℓ) hu (sum_dvd_lem_24 u) hΓ.2.1) le_sup_right)
      (sup_le (padic_val_le_of_matrix_lem (A.B.coeffAbsSumDef ℓ) hu
          (fun k i => dvd_sub_comm.1 (sum_dvd_lem_24 u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_3936 _ le_sup_left

theorem padic_val_le_lem_6 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)}
    (matrix_eq_zero_lem_168 : Γ.map (matrixMatrixDef_262 A.F (trunc ℤ n e)) ≤ H) :
    (A.B.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ≤ (A.B.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n) ⊔
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow Unit) := by
  rw [← padic_val_eq_lem_28]
  refine (padic_val_le_of_matrix_lem (A.B.coeffAbsSumDef ℓ) (pow_ne_zero n hu) (witt_subspace_dvd_lem_26 u n)
    (A.B.prop_fld_224 ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.matrix_eq_lem_46]
  exact matrix_le_lem_6 _ ((convex_measure_eq_of_matrix_lem_88 A ℓ _ Γ).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono matrix_eq_zero_lem_168))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.Sub Unit}
  (h_step_hyp_36930 : ∀ i : ℕ, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (i * padicValInt ℓ u) (A.B.IsPolynomialRingsExistsPred102 ℓ (U i)) ≤ 𝔫)
include mono top h_step_hyp_36930

theorem padic_val_prop_lem {H : A.M.Sub (Fin n)} (hN : H.map (matrixMatrixDef_262 A.F (shift n)) ≤ H) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, convex_measure_eq_lem_6178, inf_top_eq]
  have low : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (padicValInt ℓ (u ^ n)) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_eq_lem_28, ← core_arithmetic_eq_lem_14748 A ℓ, ← top]
    exact h_step_hyp_36930 n
  have h := witt_subspace_le_lem_840 (H := fun i => A.B.IsPolynomialRingsExistsPred102 ℓ (F i)) (Z := 𝔫.tensorLiouvilleDef_10 (ev u n))
      (q := padicValInt ℓ u)
    (fun i => (A.B.prop_fld_224 ℓ _).1)
    (fun i => (A.B.IsPolynomialRingsExistsPred102 ℓ).mono (inf_le_inf_left H (convex_measure_le_lem_480 fun j => mono (by omega)))) ?_
        (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.prop_fld_224 ℓ _).2, (A.B.prop_fld_224 ℓ _).2, last, ← CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10] at h
  · refine ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_right).trans (matrix_iff_lem_18.1 ?_)
    rw [witt_subspace_eq_lem_3514]
    refine witt_subspace_le_of_matrix_lem_16 _ _ fun j => ?_
    rw [witt_subspace_eq_lem_2214, A.B.coeffAbsSumDef ℓ _ (A.B.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_eq_lem_28]
    exact h_step_hyp_36930 j
  · have pure := (A.B.prop_fld_224 ℓ (F (i + 1))).1
    rw [← A.B.coeffAbsSumDef ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (matrix_sum_le_lem _ _ _).trans (sup_le_sup ((convex_measure_eq_of_matrix_lem_88 A ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ?_))
        (matrix_iff_lem_18.1 ?_))
    · refine (matrix_le_lem _ _ _).trans (inf_le_inf hN ?_)
      rw [witt_subspace_eq_lem_1184]
      exact witt_subspace_eq_lem_62 U n i
    · rw [Sub.matrix_eq_lem_46]
      refine (padic_val_le_of_matrix_lem (A.B.coeffAbsSumDef ℓ) (pow_ne_zero n hu) (matrix_dvd_lem_6 u) pure.2.1).trans ?_
      rwa [matrix_abs_lt_lem_54, bot_sup_eq]

theorem padic_val_prop_lem_2 {Γ : A.M.Sub (Fin e)}
    (hlg : ConvexMeasureNs826.matrixLinearDef_900 (Γ.map (matrixMatrixDef_262 A.F (ev u e))) = ConvexMeasureNs826.matrixLinearDef_900 (Γ.map (matrixMatrixDef_262 A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (matrix_eq_zero_lem_168 : Γ.map (matrixMatrixDef_262 A.F (trunc ℤ n e)) ≤ H)
    (hN : H.map (matrixMatrixDef_262 A.F (shift n)) ≤ H) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (Γ.map (matrixMatrixDef_262 A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      n * A.B.matrixMatrixPrimeDef ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  have low : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← core_arithmetic_eq_lem_14748 A ℓ, ← top]
    exact h_step_hyp_36930 n
  have pure := (A.B.prop_fld_224 ℓ (Γ.map (matrixMatrixDef_262 A.F (ev u e)))).1
  have mid : (A.B.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ⊔
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (n * padicValInt ℓ u) (A.B.IsPolynomialRingsExistsPred102 ℓ (Γ.map (matrixMatrixDef_262 A.F (ev u e)))) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow Unit) ⊔ (A.B.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n) :=
    sup_le ((padic_val_le_lem_6 hu matrix_eq_zero_lem_168).trans_eq (sup_comm _ _))
      (((submodule_abs_le_lem_32 _ pure.1 convex_measure_le_lem_3976).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_2076 mid 𝔫
  rw [CoreArithmeticNs3730.core_arithmetic_le_lem_3660 _ low] at h₂
  refine (add_le_add (((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_2974 _ _ 𝔫).trans
    (add_le_add (padic_val_le_lem_10 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (padic_val_prop_lem hu mono top h_step_hyp_36930 hN)

omit hu mono top h_step_hyp_36930

variable {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem witt_subspace_le_lem_1076 (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem witt_subspace_le_lem_320 (e n : ℕ) : (E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (trunc ℤ n e)) ≤ (E.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 1 n := by
  refine le_iSup_of_le e ?_
  rw [matrix_det_coeff_ne_zero_lem, matrix_eq_lem_2506, padic_val_ne_zero_lem_8]
  exact matrix_le_lem_6 _ (E.matrix_linear_ne_zero_lem_210 le_rfl)

theorem witt_subspace_eq_lem_1346 {u : ℤ} (h : E.MatrixLinearNs2764 ((u : A.F), 1)) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (ev u e))) = E.rho e := by
  rw [witt_subspace_eq_lem_1486]
  exact E.witt_subspace_eq_lem_1346 h e

end WittSubspaceNs1064

open WittSubspaceNs1064 WittSubspaceNs806 ConvexMeasureNs2026 in
theorem matrix_det_ne_zero_lem_72 : WittSubspaceNs1064 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := WittSubspaceNs1064.padic_val_prop_lem_2 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (R * (padicValInt ℓ u : ℝ≥0))
        ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.prop_fld_2220]; exact witt_subspace_le_lem_42 (A.mvpoly_poly_coeff_ne_zero_lem ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.polynomialRingsDef_1168 e) (by rw [WittSubspaceNs1064.witt_subspace_eq_lem_1346 E hoff,
                                             WittSubspaceNs1064.witt_subspace_eq_lem_1346 E (by exact_mod_cast h₀)])
    (WittSubspaceNs1064.witt_subspace_le_lem_320 E e _)
    (by rw [WittSubspaceNs1064.witt_subspace_eq_lem_1184]; exact (E.matrixLinearDef_1052 e).matrix_le_lem_232 det _ _)
  have h_eq_hyp_9448 := WittSubspaceNs1064.log_ne_zero_of_matrix_lem A ℓ (A.dg.summable (ev 0 e) _ (WittSubspaceNs1064.witt_subspace_le_lem_1076 E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 S)
  have val_fld_140 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_eq_hyp_9448,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 1 (2 * R)))⟩
  have artin_galois_eq_lem_4406 := ENNReal.toReal_mono val_fld_140 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top val_fld_140 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 val_fld_140).1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, MatrixLinearNs1896.convex_measure_eq_lem_3672 _ det,
    E.matrix_linear_eq_lem_7864] at artin_galois_eq_lem_4406
  have low := witt_subspace_le_lem_68 (A.mvpoly_poly_coeff_ne_zero_lem ℓ) (A.B.prop_fld_224 ℓ ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (ev u e)))).1 z
      (padicValInt ℓ u) R
  rw [(A.B.prop_fld_224 ℓ _).2, WittSubspaceNs1064.witt_subspace_eq_lem_1346 E hoff] at low
  rw [MatrixLinearNs1896.matrixDef_630, matrixDef_52, E.matrix_linear_eq_lem_7864, CoreArithmeticNs2482.primePrimeDef_26]
  push_cast at artin_galois_eq_lem_4406 low
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace WittSubspaceNs1104

theorem witt_subspace_eq_lem_1248 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem witt_subspace_eq_lem_2924 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matrixMatrixDef_262 F (matrixDef_770 p e) = matrixDef_770 ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [matrixDef_770, matrixMatrixDef_262]

theorem witt_subspace_eq_lem_3336 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matrixMatrixDef_262 F (matrixDef_328 α β e) = matrixDef_328 (α : F) (β : F) e := by
  ext i j
  simp [matrixDef_328, matrixMatrixDef_262]

theorem witt_subspace_eq_lem_1382 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ}
    (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.polynomialRingsDef_1168 (j + 1) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_770 p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.polynomialRingsDef_1168 j).map (matrixMatrixDef_262 A.F (matrixDef_328 p.2 (-p.1) j)) := by
  have off : E.MatrixLinearNs2764 (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have core_arithmetic_eq_lem_15176 := hp.2 v
      simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h core_arithmetic_eq_lem_15176
      exact core_arithmetic_eq_lem_15176 (by linear_combination -h)
  rw [witt_subspace_eq_lem_2924, matrix_linear_prop_lem_1500 hp.1, witt_subspace_eq_lem_3336, Int.cast_neg, ← E.det_eq_lem_368 off j,
    CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]

theorem witt_subspace_eq_lem_2818 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ}
    (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 A.F (matrixDef_770 p (j + 1))) =
      (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    show ((E.PolynomialRingsNs1248 : ℤ) - ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
      rw [show (E.PolynomialRingsNs1248 : ℝ) - j = (((E.PolynomialRingsNs1248 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 hp, hidx, witt_subspace_eq_lem_2924]

theorem log_sum_le_of_matrix_prime_lem_2 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {S : A.M.Sub ι}
    (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ t S).toReal ≤ A.B.tau_2 t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end WittSubspaceNs1104

open WittSubspaceNs1104 in
theorem witt_subspace_eq_lem_1364 : ∀ (_ : IsCoprimeLePred) (_ : WittSubspaceNs240), WittSubspaceNs1104 := by
  intro hDiv h_step_hyp_61142 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.polynomialRingsDef_1168 j) hc (witt_subspace_eq_lem_1248 A E j)
  have tau := log_sum_le_of_matrix_prime_lem_2 A (matrixDef_770 p (j + 1)) (witt_subspace_eq_lem_1248 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_step_hyp_61142 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [witt_subspace_eq_lem_2818 A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v,
      padicValInt ℓ (matrixDef_622 E v p) * Real.log ℓ) *
      ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValInt ℓ (matrixDef_622 E v p) *
        ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold combinatorics_graph_le_lem_16 ConvexMeasureReductionNs.deg_ne_lem
  rw [witt_subspace_eq_lem_1382 A E hp, witt_subspace_eq_lem_2818 A E hp]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end
