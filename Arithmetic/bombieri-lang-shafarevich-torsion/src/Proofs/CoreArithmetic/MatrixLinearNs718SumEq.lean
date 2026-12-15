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
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.CoreArithmetic.KConvexMeasureNs1594
import Proofs.ComplexAnalytic.KAbsNeZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

def IsHasSumEqPred {n : Type} (k : ℤ) : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem has_sum_prod_eq_lem_10 {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem has_sum_prod_eq_lem {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine has_sum_prod_eq_lem_10 this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem has_sum_sum_eq_of_matrix_lem_4 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (k : ℤ) (b : MatrixLinearNs1568 (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b)))) := by
  obtain ⟨c, c₀, hc⟩ := abs_sum_le_of_matrix_lem h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (exp_abs_sum_eq_lem_2.mul_left _) fun l => exp_norm_le_of_matrix_lem_34 (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine has_sum_prod_eq_lem_10 (s.hasSum.mul_left (ex (artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))).1 ⬝ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958]
  congr 1
  have e₁ : artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [artinGaloisDef_132, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsHasSumEqPred, div_eq_inv_mul, mul_assoc]
  have e₂ : artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [artinGaloisDef_132, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsHasSumEqPred, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [convex_measure_exists_lem_240, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    matrix_linear_eq_lem_12170 h.1 u w, two_smul]
  field_simp
  ring

theorem has_sum_sum_eq_of_matrix_lem {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (k : ℤ) (m : Fin l → MatrixLinearNs1568 (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 (m j))))) := by
  refine has_sum_prod_eq_lem_10 ((has_sum_prod_eq_lem fun j => has_sum_sum_eq_of_matrix_lem_4 z h k (m j)).tsum_fiberwise (matrixMatrixDef_4 m)) fun M => ?_
  have e : matrixMatrixDef_4 m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | matrixMatrixDef_4 m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, matrixMatrixDef_4 m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => matrixMatrixDef_4 m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← sum_prod_mem_lem_24, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (matrix_linear_ne_zero_lem_362 _), ih]
  · congr 2
    simp only [matrixMatrixDef_4, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem core_arithmetic_eq_of_matrix_lem_508 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    ComplexAnalyticNs60 (ex (k / r ^ 2)) D ⊤ fun b : MatrixLinearNs1568 (Fin g) r => CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (has_sum_sum_eq_of_matrix_lem z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem core_arithmetic_mem_lem_696 (z : r ≠ 0) {a : PolynomialRingsStruct384 (Fin g)} (h : r • a ∈ MatrixLinearNs2444 _) :
    ∃ b : MatrixLinearNs1568 (Fin g) r, a - polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := CoreArithmeticNs2794.polynomial_rings_iff_lem_140.1 h
  obtain ⟨b, hb⟩ := PolynomialRingsNs1402.zmodZmodDef (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show PolynomialRingsNs1402.up (0 : MatrixLinearNs1568 (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, CoreArithmeticNs2794.polynomial_rings_iff_lem_140.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', PolynomialRingsNs1402.up] at this
    simp only [polynomialRingsDef_1072, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', PolynomialRingsNs1402.up] at this
    simp only [polynomialRingsDef_1072, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem core_arithmetic_ne_zero_lem_546 (z : r ≠ 0) (b : MatrixLinearNs1568 (Fin g) r) : r • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 _ := by
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine CoreArithmeticNs2794.polynomial_rings_iff_lem_140.2 ⟨PolynomialRingsNs1402.up b, ?_⟩
  ext i <;> simp [polynomialRingsDef_1072, PolynomialRingsNs1402.up] <;> field_simp

theorem core_arithmetic_mem_lem_392 {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : PolynomialRingsStruct384 (Fin g)} (ha : n • a ∈ MatrixLinearNs2444 _) :
    IsHasSumEqPred k a - a ∈ MatrixLinearNs2444 _ := by
  obtain ⟨l, e⟩ := CoreArithmeticNs2794.polynomial_rings_iff_lem_140.1 ha
  refine CoreArithmeticNs2794.polynomial_rings_iff_lem_140.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [IsHasSumEqPred]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [IsHasSumEqPred, h, ← this]
  ring

theorem core_arithmetic_mem_lem_1172 (k : ℤ) {a : PolynomialRingsStruct384 (Fin g)} (ha : a ∈ MatrixLinearNs2444 _) : IsHasSumEqPred k a ∈ MatrixLinearNs2444 _ := by
  have := add_mem (core_arithmetic_mem_lem_392 (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem core_arithmetic_exists_lem_130 (k : ℤ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 (IsHasSumEqPred k a) (IsHasSumEqPred k b) = k * IsMatrixSumEqPred2 a b := by
  simp [IsMatrixSumEqPred2, IsHasSumEqPred, mul_sub]

theorem core_arithmetic_eq_lem_10292 {a b : PolynomialRingsStruct384 (Fin g)} {m n : ℕ} (ha : m • a ∈ MatrixLinearNs2444 _) (hb : n • b ∈ MatrixLinearNs2444 _) :
    ∃ s : ℤ, m * n * IsMatrixSumEqPred2 a b = s := by
  obtain ⟨s, -, e, -⟩ := CoreArithmeticNs2794.core_arithmetic_eq_lem_23332 ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [IsMatrixSumEqPred2, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem core_arithmetic_exists_lem_856 (s : MatrixLinearNs1282 Ω) (a : PolynomialRingsStruct384 (Fin g)) : ∃ b, 2 • b ∈ MatrixLinearNs2444 _ ∧ CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero ((2 : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem a))
  refine ⟨polynomialRingsDef_1072 b, core_arithmetic_ne_zero_lem_546 two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem a + IsConvexMeasureExistsPred2 b = linear_recurrence_eq_of_computable_lem (a + polynomialRingsDef_1072 b) := by
    ext i <;> simp [linear_recurrence_eq_of_computable_lem, IsConvexMeasureExistsPred2, polynomialRingsDef_1072]
  simp only [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, this, e, mul_zero, Pi.zero_apply]

theorem core_arithmetic_ne_zero_lem_532 (d : 2 ∣ r) (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    CoreArithmeticNs1482 fun b : MatrixLinearNs1568 (Fin g) r => CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (IsHasSumEqPred k (polynomialRingsDef_1072 b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, tensorLiouvilleDef_56⟩ := core_arithmetic_exists_lem_856 s (IsHasSumEqPred k (polynomialRingsDef_1072 b))
  obtain ⟨b', e⟩ := core_arithmetic_mem_lem_696 z (a := polynomialRingsDef_1072 b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (core_arithmetic_ne_zero_lem_546 z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => tensorLiouvilleDef_56 ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (polynomial_rings_eq_lem_4538 s one_ne_zero).convex_measure_exists_lem_240 (IsHasSumEqPred k (polynomialRingsDef_1072 b')) _ (sub_mem (core_arithmetic_mem_lem_1172 k e) (core_arithmetic_mem_lem_392 h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
