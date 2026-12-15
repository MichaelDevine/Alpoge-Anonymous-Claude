import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic1578
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.Height

open MatrixLinearNs86
open scoped Classical NNReal

theorem MatrixLinearNs1030.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {t : Ω}
    {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {X : Frame Ω F} (cl : LinearRecurrenceNs64) (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (co : IsMatrixLinearIffPred34)
    (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (hM : IsModel X b.1 M) (x : Place Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : IsAbsExistsPred188 X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.CoreArithmeticNs16 (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.norm_le_lem_972 X n q _ * M.norm_le_lem_972 X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.suppSumProdDef (j - n * X.K x) q → x.suppSumProdDef j (q * M.gen X (M.sp x) ^ n) ∧ x.mvpoly_poly_tot_deg_exists_lem x.polynomial_rings_exists_lem_18 j (q * M.gen X (M.sp x) ^ n) =
        coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x j q * x.val (M.gen X (M.sp x) * X.D x.polynomial_rings_exists_lem_18) ^ n := by
  obtain ⟨-, f2, linear_recurrence_eq_lem_228, -⟩ := polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := linear_recurrence_eq_lem_228 (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have matrixLinearDef_936 : g ≠ 0 := fun h => by simp [h, ComplexAnalyticNs64.val_le_lem_110] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have core_arithmetic_eq_lem_15176 := (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.val_le_lem_110 X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', ComplexAnalyticNs64.val_le_lem_110] at h
  have polynomial_rings_eq_lem_2610 : ∀ i, M.val_le_lem_110 X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact core_arithmetic_eq_lem_15176 i
  have mvpolyPolySuppDef_90 : ∀ y, M.Over y (M.sp x) → y.suppSumProdDef (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 matrixLinearDef_936, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((artin_galois_iff_lem_136 cl).1 hq y) (mvpolyPolySuppDef_90 y hy), polynomial_rings_eq_lem_2610 _ v1, polynomial_rings_eq_lem_2610 _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.matrix_linear_le_lem_176 cl.val_eq_lem_308 hj (mvpolyPolySuppDef_90 x (M.core_arithmetic_iff_lem_880 x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.zmod_le_lem_74 _ _ _ (core_arithmetic_eq_lem_15176 _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.toCoreArithmeticNs1792.abs_eq_lem_188 v1]
    rfl
  · have matrix_linear_mem_lem_1776 := x.matrix_linear_exists_lem_1188 cl.val_fld_3306
    obtain ⟨d0, abelianHeightsDef_568⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 x matrix_linear_mem_lem_1776
    obtain ⟨-, -, -, -, -, -, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, -⟩ := co Ω F X x _ matrix_linear_mem_lem_1776
    have u0 := mul_ne_zero matrixLinearDef_936 d0
    have ou : x.nat_deg_exists_lem (g * X.D x.polynomial_rings_exists_lem_18) = 0 := by rw [cl.val_eq_lem_308 Ω F x _ _ matrixLinearDef_936 d0, f2 x (M.core_arithmetic_iff_lem_880 x), abelianHeightsDef_568, neg_add_cancel]
    have det_eq_lem_344 : x.suppSumProdDef 0 ((g * X.D x.polynomial_rings_exists_lem_18) ^ n) := Or.inr (by rw [x.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 u0, ou, mul_zero])
    have := core_arithmetic_le_lem_6554 j 0 _ _ ((artin_galois_le_lem_2288 n j q).1 hj) det_eq_lem_344
    rwa [add_zero, ← a7 _ det_eq_lem_344, x.val_lt_lem_6 cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem wittMvpolyDef_44 : IsMatrixLinearEqPred1334 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, -⟩ := polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM
  have matrix_linear_mem_lem_1776 := x.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have d0 := X.matrix_linear_ne_zero_lem_434 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 x matrix_linear_mem_lem_1776
  obtain ⟨-, -, -, -, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, -⟩ := co Ω F X x _ matrix_linear_mem_lem_1776
  have reg : ∀ y, M.Over y (M.sp x) → y.suppSumProdDef 0 (M.gen X (M.sp x) * X.D y.polynomial_rings_exists_lem_18) := fun y hy =>
    (core_arithmetic_iff_lem_416 co (y.matrix_linear_exists_lem_1188 cl.val_fld_3306) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.val_le_lem_110 X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.deriv_sum_eq_of_coeff_lem i (mvpoly_poly_val_exists_lem X _) (by simp) (by simpa [ComplexAnalyticNs64.val_le_lem_110] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.CoreArithmeticNs16 (M.sp x), x.suppSumProdDef j h → b.1 (x.mvpoly_poly_tot_deg_exists_lem x.polynomial_rings_exists_lem_18 j h) * diff_deriv_sum_eq_lem_2 M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact MatrixLinearExpansionNs.le ((hM.value _ h hh).2 x (M.core_arithmetic_iff_lem_880 x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.suppSumProdDef j (X.D h / X.D x.polynomial_rings_exists_lem_18) := (polynomial_rings_le_lem_1056 _ _).2 fun l hl => by
        rw [polynomial_rings_exists_lem_148, (polynomial_rings_le_lem_1056 _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.polynomial_rings_exists_lem_18 * (M.gen X (M.sp x) * X.D x.polynomial_rings_exists_lem_18) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (linear_recurrence_eq_lem_228 _).1 h).trans hh.2.1,
        (le _ (linear_recurrence_eq_lem_228 _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.matrix_linear_le_lem_176 cl.val_eq_lem_308 h1 (reg x (M.core_arithmetic_iff_lem_880 x)))
      have e2 := core_arithmetic_le_lem_6554 _ _ _ _ h1 (reg x (M.core_arithmetic_iff_lem_880 x))
      rw [add_zero, ← e, polynomial_rings_exists_lem_148, ← a7 _ (reg x (M.core_arithmetic_iff_lem_880 x))] at e2
      rw [e2, map_mul, map_mul, (core_arithmetic_le_lem_5498 (b := b) _).schemes_curves_eq_of_matrix_lem (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.suppSumProdDef (j - n * X.K x) q → IsAbsExistsPred188 X n b.1 q ≤ 1 →
      b.1 (coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x j q) * diff_deriv_sum_eq_lem_2 M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := MatrixLinearNs1030.gen cl polynomial_rings_eq_lem_4466 co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.val_le_lem_110 X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : IsAbsExistsPred188 X n b.1 q = b.1 c := by rw [linear_recurrence_eq_lem_836 n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (artin_galois_le_lem_818.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← core_arithmetic_iff_lem_474 X co matrix_linear_mem_lem_1776]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (combinatorics_graph_prop_lem_968 cl _ h0)
    ((matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [core_arithmetic_le_lem_1430 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn hq _).1 e.le i)
  rwa [← core_arithmetic_iff_lem_474 X co matrix_linear_mem_lem_1776, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end Arithmetic2.CoreArithmeticNs3662.Height
