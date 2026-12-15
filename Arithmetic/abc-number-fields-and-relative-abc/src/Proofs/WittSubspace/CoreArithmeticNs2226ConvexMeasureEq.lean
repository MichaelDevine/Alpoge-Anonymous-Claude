import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs2960Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs170.Sub

namespace ConvexMeasureNs132
variable (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_lem_3680 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arithmeticAction A.M.W (matrixDef_274 A.F e) x = fun k => x (e.symm k) :=
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) fun k i hi => by
      simp only [matrixDef_274, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (submodule_iff_lem_212 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem convex_measure_eq_zero_lem_890 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => submodule_iff_lem_212 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S := eq S ▸ CoreArithmeticNs170.ConvexMeasureNs104.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hS hS)
  rw [eq (CoreArithmeticNs170.Sub.map _ _), ← eq S, A.dg.convex_measure_eq_lem_4092 S S hS hS] at h
  linarith

theorem sum_eq_lem_538 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S j)) →
    A.dg.deg (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S j)) → A.dg.deg (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine convex_measure_eq_lem_3680 A ((Equiv.refl ι).prodCongr e) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 fun j => hS (e j)) fun x => ?_
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_6]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (convex_measure_eq_zero_lem_890 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.convex_measure_eq_lem_4092 _ _ (hS none) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine convex_measure_eq_lem_3680 A e (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (hS none) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 hS')) fun x => ?_
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_678, matrix_linear_iff_lem_6, Option.forall]
    rfl

theorem sum_eq_lem_778 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (U j)) :
    A.dg.deg (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, A.dg.deg (U j) := by
  rw [← sum_eq_lem_538 A ι U h]
  refine convex_measure_eq_lem_3680 A (Equiv.uniqueProd ι Unit) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 h) fun x => ?_
  rw [matrix_linear_iff_lem_6, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  rfl

theorem sum_mem_lem_338 (y : A.M.F) {R : ℕ} (hy : ConvexMeasureNs836 y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.deg_ne_lem (y.step ((R : ℝ) - j)) := by
  rw [ConvexMeasureReductionNs.D, hy.sum_integral_mem_lem_10 A.deg_ne_lem A.matrix_linear_eq_zero_lem_1686 A.matrix_log_prime_eq_zero_lem,
    CoreArithmeticFieldNs48.sum_mem_lem_2178 R fun a => A.deg_ne_lem (y.step a)]

end ConvexMeasureNs132

open ConvexMeasureNs132 in
theorem convex_measure_eq_lem_3050 : ConvexMeasureNs132 := by
  intro A k E
  rw [CoreArithmeticFieldNs48.lam, sum_eq_lem_778 A (U :=
      fun i : CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_mem_lem_338 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace MatrixLinearNs1704

theorem matrix_linear_eq_zero_of_matrix_det_lem_24 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ matrixMatrixDef_2 t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold matrixMatrixDef_2 at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem IsTensorLiouvilleLtPred {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z)
    {s : A.CoreArithmeticNs16}
    (hs : ∀ v, s ≠ N v) : C.E.MatrixLinearNs2764 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.matrix_linear_prop_of_mvpoly_poly_lem_16 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, C.E.cast v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem log_sum_le_lem_160 (step : CoreArithmeticNs2226.CoreArithmeticNs2224) (zero : CoreArithmeticNs2226.IsCoreArithmeticEqZeroPred8) {A : ConvexMeasureReductionNs} {k : ℕ}
    (E : A.B.WittSubspaceNs624 k)
    (s : A.CoreArithmeticNs16) (hp : E.MatrixLinearNs2764 ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.deg_ne_lem ((E.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (CoreArithmeticNs2226.coreArithmeticDef_2670 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_le_lem_1452 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end MatrixLinearNs1704

open MatrixLinearNs1704 in
theorem matrix_linear_prop_lem_192 : CoreArithmeticNs2226.CoreArithmeticNs606 → CoreArithmeticNs2226.ConvexMeasureNs1180 → CoreArithmeticNs2226.IsCoreArithmeticEqZeroPred8 →
    CoreArithmeticNs2226.CoreArithmeticNs2224 →
    CoreArithmeticNs2226.CombinatoricsGraphNs706 → CoreArithmeticNs2226.IsLogPrimeSumLePred6 → MatrixLinearNs1704 := by
  intro fiber sum zero step taylor artinGaloisDef_1432 A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := IsTensorLiouvilleLtPred C hs
  have hR : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  have hx : (C.E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast hR
  rw [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.convex_measure_eq_zero_lem_348 (C.convexMeasureDef_462 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.PolynomialRingsNs1248 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logDef_84, hk]
    simpa using hD
  · have matrix_linear_exists_of_deriv_nat_deg_lem := log_sum_le_lem_160 step zero C.E s hp (2 * C.E.PolynomialRingsNs1248)
    have hw : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (C.E.polynomialRingsDef_1168 (2 * C.E.PolynomialRingsNs1248)) :=
      (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) (2 * C.E.PolynomialRingsNs1248) (2 * C.E.PolynomialRingsNs1248)).2
    have sumDef_528 := taylor A s (2 * C.E.PolynomialRingsNs1248) (C.E.polynomialRingsDef_1168 (2 * C.E.PolynomialRingsNs1248)) hw
    have artinGaloisDef_1108 := artinGaloisDef_1432 A C.E (2 * C.E.PolynomialRingsNs1248) ∅ h1 (by omega)
    simp only [C.convexMeasureDef_462, C.convex_measure_eq_lem_4866, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at artinGaloisDef_1108
    unfold CoreArithmeticNs2226.coreArithmeticDef_2670 at matrix_linear_exists_of_deriv_nat_deg_lem
    push_cast at matrix_linear_exists_of_deriv_nat_deg_lem sumDef_528 artinGaloisDef_1108
    rw [hx] at matrix_linear_exists_of_deriv_nat_deg_lem sumDef_528 artinGaloisDef_1108
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra coeff_ne_zero_of_val_lem
      rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
      simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (matrix_linear_eq_zero_of_matrix_det_lem_24 (C.E.one v)).trans (C.convex_measure_eq_lem_4866 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
    have diff_on_diff_exists_lem_8 := log_le_lem_1452 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logDef_84
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2960

theorem core_arithmetic_dvd_of_abs_lem {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem inj_zmod_eq_of_abs_lem_2 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine core_arithmetic_dvd_of_abs_lem (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end CoreArithmeticNs2960

open CoreArithmeticNs2960 in
theorem core_arithmetic_dvd_lem_170 : CoreArithmeticNs2960 := by
  intro A k R H N z C π hP
  have coeff_ne_zero_of_val_lem : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    core_arithmetic_dvd_of_abs_lem (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matrixMatrixDef_262 _ (C.E.submoduleZmodDef_2 v), fun v => ?_, fun v w hvw e => coeff_ne_zero_of_val_lem hvw ?_,
    fun v => A.primeDef_126 π (C.E.z v), C.E.R, fun v => A.convex_measure_eq_lem_2164 π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    inj_zmod_eq_of_abs_lem_2 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct π.1) (π.1 : ℕ)]
    simp only [matrixMatrixDef_262, Matrix.map_apply, C.submoduleZmodDef_2, CoreArithmeticNs1622.coreArithmeticDef_22] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace ConvexMeasureNs710
variable {A : ConvexMeasureReductionNs}

theorem witt_subspace_le_of_matrix_lem_26 (π : A.CoreArithmeticInjNs2) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16)
    (S : A.M.Sub κ) :
    A.B.red π (S.tensorLiouvilleDef_10 (matrixLinearDef_18 t)) ≤ (A.B.red π S).tensorLiouvilleDef_10 (t.map π.tensor_liouville_le_lem_2) := by
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4]
  exact (A.B.matrix_fld_2 π t _).trans ((A.B.red π).monotone (CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _))

theorem convex_measure_le_lem_2174 (π : A.CoreArithmeticInjNs2) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (CoreArithmeticFieldNs48.lam z R) ≤ CoreArithmeticFieldNs48.lam (fun v => A.primeDef_126 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := witt_subspace_le_of_matrix_lem_26 π (fun (_ : Unit) i => if i = j then (1 : A.CoreArithmeticNs16) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : matrixLinearDef_18 (fun (_ : Unit) i => if i = j then (1 : A.CoreArithmeticNs16) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [matrixLinearDef_18, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.CoreArithmeticNs16) else 0) π.tensor_liouville_le_lem_2 =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem core_arithmetic_le_of_prime_lem_86 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k}
    (h : E.ArtinGaloisNs1788 π E') (e : ℕ) :
    A.B.red π (E.polynomialRingsDef_1168 e) ≤ E'.polynomialRingsDef_1168 e := by
  rw [CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one, CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := witt_subspace_le_of_matrix_lem_26 π (matrixMatrixDef_262 A.CoreArithmeticNs16 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) (CoreArithmeticFieldNs48.lam E.z E.R)
  have e₁ : matrixLinearDef_18 (matrixMatrixDef_262 A.CoreArithmeticNs16 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) =
      matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e) := by
    ext i j
    simp [matrixLinearDef_18, matrixMatrixDef_262]
  have e₂ : (matrixMatrixDef_262 A.CoreArithmeticNs16 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)).map π.tensor_liouville_le_lem_2 =
      matrixMatrixDef_262 _ (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e) := by
    ext i j
    simp [matrixMatrixDef_262]
  rw [e₁, e₂] at h₁
  exact h₁.trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (convex_measure_le_lem_2174 π E.z E.R))

theorem padic_val_le_lem_10 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k}
    (h : E.ArtinGaloisNs1788 π E') (s : A.CoreArithmeticNs16)
    (e : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 e).map (matrixDef_770 (π.tensor_liouville_le_lem_2 s, 1) e) : (A.tensor_liouville_le_lem_2 π).M.Sub Unit)
      (A.zmodZmodDef π ((E.polynomialRingsDef_1168 e).map (matrixDef_770 ((s : A.F), 1) e))) ≤
          ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
  have low := A.B.matrix_fld_2 π (matrixDef_770 (s, 1) e) (E.polynomialRingsDef_1168 e)
  rw [ConvexMeasureNs2026.matrix_linear_eq_lem_11462, matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_11462, map_one, map_one] at low
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ low).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← A.B.convex_measure_eq_lem_6836 π (E.polynomialRingsDef_1168 e), ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (core_arithmetic_le_of_prime_lem_86 E h e)]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _)

theorem IsTensorLiouvilleLtPred {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k} (h : E.ArtinGaloisNs1788 π E')
    {s : A.CoreArithmeticNs16}
    (hs : E'.MatrixLinearNs2764 (π.tensor_liouville_le_lem_2 s, 1)) : E.MatrixLinearNs2764 ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.submoduleZmodDef_2 v 0 0 : A.CoreArithmeticNs16) * s + (E.submoduleZmodDef_2 v 0 1 : A.CoreArithmeticNs16) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, matrixMatrixDef_262] using h₀
  simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h.1 v, matrixMatrixDef_262] using congrArg π.tensor_liouville_le_lem_2 int

end ConvexMeasureNs710

open ConvexMeasureNs710 in
theorem sum_le_lem_498 : ConvexMeasureNs710 := by
  intro A k E π E' s h hs'
  have hp := IsTensorLiouvilleLtPred E h hs'
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.2.2, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have hx : ConvexMeasureNs1194 (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (h_eq_hyp_1778 ▸ E'.convex_measure_ne_zero_lem_170 hs' ▸ E'.convex_measure_eq_lem_882 hs'.1)
  have hy : ConvexMeasureNs1194 (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (ConvexMeasureReductionNs.convex_measure_eq_lem_2164 π (E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1))
  have mean : (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)).integrable_integral_eq_of_tendsto_lem = (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))).integrable_integral_eq_of_tendsto_lem := by
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← E.convex_measure_ne_zero_lem_170 hp, ← E'.convex_measure_ne_zero_lem_170 hs', E.sum_eq_lem_2154 hp.1, E'.sum_eq_lem_2154 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact ConvexMeasureReductionNs.convex_measure_eq_lem_1674 π (E.z v)
  have l1 : ∫ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)).step a)
      ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
    rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hy.computable_exists_lem_38.low a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact
                                                                             le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hx.2.2 a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [CoreArithmeticFieldNs48.sum_mem_lem_2178 _
      fun a => ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)).step a) ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 hp, ← h_eq_hyp_1778,
        CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E' hs']
    exact padic_val_le_lem_10 E h s _
  have law := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.PolynomialRingsNs1248.cast_nonneg (α := ℝ))]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace WittSubspaceNs812

theorem witt_eq_lem_132 {A : ConvexMeasureReductionNs} (π : A.CoreArithmeticInjNs2) (s : A.CoreArithmeticNs16) : IsConvexMeasureExistsPred2 (coeffDef_52 (π.2 s)) =
    (Pair.tensor_liouville_le_lem_2 π s, 1) := by
  simp [coeffDef_52, IsConvexMeasureExistsPred2, Pair.tensor_liouville_le_lem_2, WittVector.constantCoeff_apply]

end WittSubspaceNs812

open WittSubspaceNs812 in
theorem inj_zmod_eq_lem_8 : WittSubspaceNs812 := by
  intro A k R H N z C π E' s h_step_hyp_26672 hinj hoff
  have inj : Function.Injective (fun v => zmodZmodDef_250 (N v : ZMod π.1)) :=
    Heights.CoreArithmeticNs1622.inj_zmod_eq_lem.comp hinj
  unfold primeDef_4
  rw [MatrixLinearNs370.convex_measure_eq_lem_7620 π.1 _ _ _ E' (fun v => zmodZmodDef_250 (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), witt_eq_lem_132, E'.convex_measure_ne_zero_lem_170 hoff]
  · simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_step_hyp_26672.1 v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, zmodZmodDef_250, IsConvexMeasureExistsPred2]
  · rw [inj.extend_apply, h_step_hyp_26672.2.1 v, C.convexMeasureDef_462 v]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end
