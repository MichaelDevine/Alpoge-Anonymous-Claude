import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2322Part2
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsLePart3
import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.PolynomialRings.EConstantM
import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.WittSubspace.ConstantTuplePrimeCoeffLt
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceWittPart2
import Proofs.MatrixLinear.PolynomialRingsNs1018ArithLogEqZero
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsEqPart2
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLePart3
import Proofs.CoreArithmetic.PolynomialRingsNs1018CoreArithmeticLePart2
import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070Part2
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsNs10Part2
import Proofs.CoreArithmetic.AbcStatementTowerPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122Part2
import Proofs.CoreArithmetic.GCoreArithmeticEqPart9
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3
import Proofs.ConvexMeasure.GPrimePrimeZmodStructPart2
import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.CoreArithmetic.GWeightsAbsLt466
import Proofs.PolynomialRings.ConstantTupleMvpolyPolyNePart2
import Proofs.CoreArithmetic.ConstantTupleCoreArithmeticEqPart3
import Proofs.MatrixLinear.ConstantTupleMatrixLinearMemPart2
import Proofs.PolynomialRings.Arithmetic2MvpolyPolySupp
import Proofs.WittSubspace.Arithmetic2WittPrime26Part2
import Proofs.CoreArithmetic.Arithmetic2SchemesCurvesEq
import Proofs.PolynomialRings.Arithmetic2HouseSchemesCurvesEq
import Proofs.WittSubspace.FLogNormPart2
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPolyPart2
import Proofs.CombinatoricsGraph.FNormLe1184Part2
import Proofs.WittSubspace.FAuxFinPlaceIdealPart2
import Proofs.PolynomialRings.FPolynomialRingsNePart2
import Proofs.CoreArithmetic.FIdealNormIdeal
import Proofs.PolynomialRings.AMatrixLinear134
import Proofs.PolynomialRings.AMvpolyPoly726
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansion
import Proofs.PolynomialRings.AArtinGaloisStruct12
import Proofs.PolynomialRings.AGenSuppSumMem
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExists
import Proofs.MatrixLinear.AMatrixLinearLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart24
import Proofs.CoreArithmetic.CoreArithmeticNs2294CoreArithmeticLePart3
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphEqPart5
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart7
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticLePart8
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticEqPart4
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs232CombinatoricsGraphLePart5
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032Part2
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210Part3
import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part3
import Proofs.CoreArithmetic.ECoreArithmeticLePart4
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092Part3
import Proofs.CoreArithmetic.Sized2PowersCoreArithmeticLePart2

namespace Arithmetic2.MatrixLinearNs1664
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 ConstantTuple ConstantTuple.PolynomialRingsNs1018
open ConstantTuple.Sized2 (core_arithmetic_le_lem_2904 core_arithmetic_le_lem_4406 core_arithmetic_le_lem_2774)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem card_le_lem_608 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem card_le_lem_206 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, absDef_140 ι κ φ n s l ≤ n := fun l => by unfold absDef_140; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : ConvexMeasureNs106 (absDef_140 ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (card_le_lem_608 hι hκ hφ ha))
end

theorem core_arithmetic_le_lem_5806 {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    PolynomialRingsNs1992.abelianHeightsDef_770 d n (polynomialRingsDef_390 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * polynomialRingsDef_390 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [core_arithmetic_eq_lem_14068 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (core_arithmetic_le_lem_4406 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * polynomialRingsDef_390 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem core_arithmetic_le_lem_6252 {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    matrix_linear_eq_of_cont_lem_18 d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : matrix_linear_eq_of_cont_lem_18 d n k s ≤ absDef_420 (n * a) (polynomialRingsDef_390 k s) :=
      core_arithmetic_eq_lem_7086.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * polynomialRingsDef_390 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (core_arithmetic_le_lem_4406 (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [core_arithmetic_eq_lem_14068 k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (core_arithmetic_eq_lem_7086.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem log_le_lem_808 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((matrix_linear_eq_of_cont_lem_18 d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := core_arithmetic_le_lem_6252 (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (matrix_linear_eq_of_cont_lem_18 d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((matrix_linear_eq_of_cont_lem_18 d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem core_arithmetic_prop_of_card_lem_20 [PolynomialRingsNs10] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (core_arithmetic_le_lem_1142 : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : PolynomialRingsNs10.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (h_step_hyp_57970 : fourCycleEndpoints ι n s k ≤ PolynomialRingsNs1992.abelianHeightsDef_770 (Fintype.card ι) n (polynomialRingsDef_390 k s)) :
        ConvexMeasureConeNs24 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := core_arithmetic_le_lem_2904 k
  have hX := core_arithmetic_le_lem_4406 (s := s) hk le_rfl
  have hg := h_step_hyp_57970.trans (core_arithmetic_le_lem_5806 hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a core_arithmetic_le_lem_1142
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE h_step_hyp_57970
  generalize n + (4 * s + 15) * n = G at hg hw
  have h_le_hyp_4510 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ PolynomialRingsNs10.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : fourCycleEndpoints ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (core_arithmetic_le_lem_1522 k s hk))
  have h_eq_hyp_2772 := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, core_arithmetic_lt_lem_776 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ artinGaloisDef_1422 k s / 2 := by
      rw [core_arithmetic_eq_lem_10264 k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos h_norm_lt_hyp_42 two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast h_eq_hyp_2772
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (card_le_lem_206 (s := s) hι hκ hφ ha core_arithmetic_le_lem_1142)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_2774 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [core_arithmetic_eq_lem_10264 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_norm_lt_hyp_42]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ PolynomialRingsNs10.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (h_eq_hyp_2772.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have diff_on_diff_exists_lem_8 := log_le_lem_808           (n := n) hk hs hι
    have heq : polynomialRingsDef_244 k / k * (PolynomialRingsNs10.sz k : ℝ) = (PolynomialRingsNs10.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold polynomialRingsDef_244; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ PolynomialRingsNs10.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        PolynomialRingsNs10.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (fourCycleEndpoints ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

@[reducible] def coreArithmeticDef_1328 (a s n : ℕ) : PolynomialRingsNs10 where
  sz := coreArithmeticDef_2322 a s n
  matrix_linear_mem_of_mvpoly_poly_lem_134 k := by
    have h : (2 * k + 2) ^ 8 ≤ coreArithmeticDef_2322 a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  measurableDef_6 d n M := min (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (mvpolyPolyDef_666 d n M)
  core_arithmetic_le_lem_3716 _ _ _ := min_le_right _ _

end Arithmetic2.MatrixLinearNs1664
