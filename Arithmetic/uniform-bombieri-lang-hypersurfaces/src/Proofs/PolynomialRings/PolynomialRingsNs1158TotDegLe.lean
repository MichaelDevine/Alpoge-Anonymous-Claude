import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.PolynomialRings.GPolynomialRingsNs612
import Proofs.AbelianHeights.XMvpolyPolyStruct20

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1158

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

theorem tot_deg_le_lem_230 (f g : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (f + g) ≤ mvpolyPolySuppDef_6 f + mvpolyPolySuppDef_6 g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := tot_deg_eq_lem_16 (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem supp_coeff_tot_deg_le_lem_2 (f : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (-f) = mvpolyPolySuppDef_6 f := by
  unfold mvpolyPolySuppDef_6
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem tot_deg_le_lem_160 (f g : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (f - g) ≤ mvpolyPolySuppDef_6 f + mvpolyPolySuppDef_6 g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := tot_deg_le_lem_230 f (-g)
  rw [← sub_eq_add_neg, supp_coeff_tot_deg_le_lem_2, totalDegree_neg] at h
  exact h

theorem tot_deg_le_lem_116 (f : MvpolyPolyStruct20) (n : ℕ) : mvpolyPolySuppDef_6 (f ^ n) ≤ mvpolyPolySuppDef_6 f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold mvpolyPolySuppDef_6
    rw [show (1 : MvpolyPolyStruct20) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := tot_deg_eq_lem_26 (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem supp_coeff_eq_zero_lem (a : ℤ) : mvpolyPolySuppDef_6 (C a : MvpolyPolyStruct20) ≤ a.natAbs := by
  classical
  unfold mvpolyPolySuppDef_6
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem supp_coeff_tot_deg_le_lem_10 (i : Fin 10) : mvpolyPolySuppDef_6 (X i : MvpolyPolyStruct20) ≤ 1 := by
  classical
  unfold mvpolyPolySuppDef_6
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem tot_deg_le_lem_40 (a : ℤ) (f : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (C a * f) ≤ a.natAbs * mvpolyPolySuppDef_6 f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := tot_deg_eq_lem_26 (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (supp_coeff_eq_zero_lem a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem tot_deg_le_lem_12 : mvpolyPolySuppDef_6 abelianHeightsDef_110 ≤ 2 ∧ abelianHeightsDef_110.totalDegree ≤ 1 := by
  unfold abelianHeightsDef_110
  have h := tot_deg_le_lem_160 (mvpolyPolyDef_1216 0) (mvpolyPolyDef_290 0)
  have h1 := supp_coeff_tot_deg_le_lem_10 (Fin.natAdd 5 (0 : Fin 5))
  have h2 := supp_coeff_tot_deg_le_lem_10 (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [mvpolyPolyDef_1216, mvpolyPolyDef_290] at *; omega
  · simp [mvpolyPolyDef_1216, mvpolyPolyDef_290, totalDegree_X]

theorem tot_deg_le_lem_96 (g : Y) : mvpolyPolySuppDef_6 (bind₁ mvpolyPolyDef_290 g) ≤ mvpolyPolySuppDef_6 g ∧
    (bind₁ mvpolyPolyDef_290 g).totalDegree ≤ g.totalDegree := by
  have h := supp_coeff_sum_mem_lem_48 (Fin 5) (Fin 10) g mvpolyPolyDef_290
  refine ⟨?_, h.2 (fun i => by simp [mvpolyPolyDef_290, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => supp_coeff_tot_deg_le_lem_10 _)
  simpa using this

theorem card_tot_deg_sum_le_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvpolyPolyStruct20) (B D : ℕ)
    (hB : ∀ i ∈ s, mvpolyPolySuppDef_6 (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    mvpolyPolySuppDef_6 (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := tot_deg_eq_lem_16 (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, mvpolyPolySuppDef_6 (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def coreArithmeticDef_830 (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem tot_deg_le_lem_184 (μ : ℕ) (i : Fin 5) : mvpolyPolySuppDef_6 (mvpolyPolySumDef_6 μ i) ≤ (μ + 2) * coreArithmeticDef_830 μ ∧
    (mvpolyPolySumDef_6 μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have h_abs_hyp_36 : ∀ j ∈ Finset.range (μ + 1),
      mvpolyPolySuppDef_6 (((μ.factorial / j.factorial : ℕ) : MvpolyPolyStruct20) * bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i)) *
        (mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) ^ j) ≤ coreArithmeticDef_830 μ ∧
      (((μ.factorial / j.factorial : ℕ) : MvpolyPolyStruct20) * bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i)) *
        (mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have h_le_hyp_7486 : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := abs_eq_lem_908 j i
    have hY := tot_deg_le_lem_96 ((D ℤ)^[j] (X i))
    have ht := tot_deg_le_lem_116 (mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) j
    have matrix_linear_exists_lem_1318 := tot_deg_le_lem_12
    simp only [abelianHeightsDef_110] at matrix_linear_exists_lem_1318
    have hC := tot_deg_le_lem_40 ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i)))
    have hm := tot_deg_eq_lem_26 (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i))) ((mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : MvpolyPolyStruct20) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold coreArithmeticDef_830
      have h1 : mvpolyPolySuppDef_6 (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) h_le_hyp_7486
      have h2 : mvpolyPolySuppDef_6 ((mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left matrix_linear_exists_lem_1318.1 j).trans (Nat.pow_le_pow_right (by omega) h_le_hyp_7486))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0).totalDegree ≤ j := by
        have := matrix_linear_exists_lem_1318.2; nlinarith
      omega
  have hs := card_tot_deg_sum_le_lem_2 (Finset.range (μ + 1)) _ (coreArithmeticDef_830 μ) (3 * μ + 1) (fun j hj => (h_abs_hyp_36 j hj).1)
    (fun j hj => (h_abs_hyp_36 j hj).2)
  have hq : mvpolyPolySuppDef_6 ((μ.factorial : MvpolyPolyStruct20) * mvpolyPolyDef_1216 i) ≤ μ ^ μ ∧
      ((μ.factorial : MvpolyPolyStruct20) * mvpolyPolyDef_1216 i).totalDegree ≤ 1 := by
    have e : (μ.factorial : MvpolyPolyStruct20) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := tot_deg_le_lem_40 ((μ.factorial : ℕ) : ℤ) (mvpolyPolyDef_1216 i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [mvpolyPolyDef_1216, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := supp_coeff_tot_deg_le_lem_10 (Fin.natAdd 5 i)
    calc μ.factorial * mvpolyPolySuppDef_6 (mvpolyPolyDef_1216 i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := tot_deg_le_lem_160 ((μ.factorial : MvpolyPolyStruct20) * mvpolyPolyDef_1216 i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : MvpolyPolyStruct20) * bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i)) *
      (mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) ^ j)
  unfold mvpolyPolySumDef_6
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ coreArithmeticDef_830 μ := by
    unfold coreArithmeticDef_830
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem tot_deg_le_lem_162 (μ c : ℕ) : mvpolyPolySuppDef_6 (polySumDef_12 μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * coreArithmeticDef_830 μ)) ∧
    (polySumDef_12 μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := tot_deg_le_lem_116 abelianHeightsDef_110 (μ + 1)
  have matrix_linear_exists_lem_1318 := tot_deg_le_lem_12
  have h1 := tot_deg_le_lem_40 (μ.factorial : ℤ) (abelianHeightsDef_110 ^ (μ + 1))
  have h_eq_hyp_6100 : mvpolyPolySuppDef_6 (C (μ.factorial : ℤ) * abelianHeightsDef_110 ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * abelianHeightsDef_110 ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left matrix_linear_exists_lem_1318.1 _))
    · have := matrix_linear_exists_lem_1318.2; nlinarith
  have hs := card_tot_deg_sum_le_lem_2 (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * mvpolyPolySumDef_6 μ (AbelianHeightsNs446.M.matrixDef_650 i))
    ((c + 1) ^ 3 * ((μ + 2) * coreArithmeticDef_830 μ)) (3 * μ + 1) (fun i _ => by
      have h := tot_deg_le_lem_40 ((c : ℤ) ^ (i.val + 1)) (mvpolyPolySumDef_6 μ (AbelianHeightsNs446.M.matrixDef_650 i))
      have hg := tot_deg_le_lem_184 μ (AbelianHeightsNs446.M.matrixDef_650 i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (tot_deg_le_lem_40 _ _).2.trans (tot_deg_le_lem_184 μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := tot_deg_le_lem_230 (C (μ.factorial : ℤ) * abelianHeightsDef_110 ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * mvpolyPolySumDef_6 μ (AbelianHeightsNs446.M.matrixDef_650 i))
  unfold polySumDef_12
  exact ⟨h.1.trans (Nat.add_le_add h_eq_hyp_6100.1 hs.1), h.2.trans (max_le h_eq_hyp_6100.2 hs.2)⟩

theorem polynomial_rings_le_lem_1472 {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem polynomial_rings_le_lem_654 {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem polynomial_rings_le_lem_1392 {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem polynomial_rings_le_lem_390 (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * coreArithmeticDef_830 (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have has_deriv_eq_lem_62 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_step_hyp_35622 : d * d ^ 28 = d ^ 29 := by ring
  have h_le_hyp_7668 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_diff_on_diff_hyp_6 : 1024 * d ≤ d ^ 2 := by nlinarith
  have h_eq_hyp_7938 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := polynomial_rings_le_lem_654 has_deriv_eq_lem_62 28
  have h_le_hyp_3934 : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := polynomial_rings_le_lem_654 hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← h_step_hyp_35622]; ring
  have h_le_hyp_11280 : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le_hyp_3508 : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (polynomial_rings_le_lem_654 h_le_hyp_11280 _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← h_step_hyp_35622]; ring
  have h_step_hyp_50192 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) h_eq_hyp_7938
  have h_step_hyp_8726 : coreArithmeticDef_830 (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold coreArithmeticDef_830
    refine (polynomial_rings_le_lem_1472 (polynomial_rings_le_lem_1472 h_le_hyp_3934 h_le_hyp_3508) h_step_hyp_50192).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_le_hyp_15306 : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have h_le_hyp_12202 : d ^ 24 ≤ 2 ^ (d * 24) := polynomial_rings_le_lem_654 has_deriv_eq_lem_62 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (polynomial_rings_le_lem_654 h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := polynomial_rings_le_lem_1392 (a := 2) (by norm_num) (by nlinarith)
  have h_mem_hyp_2252 : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * coreArithmeticDef_830 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (polynomial_rings_le_lem_1472 h3 (polynomial_rings_le_lem_1472 hc1 (polynomial_rings_le_lem_1472 h_le_hyp_15306 h_step_hyp_8726))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_eq_hyp_6100 : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (polynomial_rings_le_lem_1472 h_le_hyp_3934 (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * coreArithmeticDef_830 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add h_eq_hyp_6100 h_mem_hyp_2252
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h_step_hyp_15774 : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [h_step_hyp_15774]; nlinarith

theorem tot_deg_le_lem_236 (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → MvpolyPolyStruct20)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (abelianHeightsDef_110 ^ polynomialRingsDef_702 δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mvpolyPolySuppDef_6 (bind₁ lam (abelianHeightsDef_110 ^ polynomialRingsDef_702 δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mvpolyPolySuppDef_6 (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := supp_coeff_sum_mem_lem_48 (Fin 10) (Fin 10) (abelianHeightsDef_110 ^ polynomialRingsDef_702 δ) lam
  have artin_galois_eq_lem_4258 := supp_coeff_sum_mem_lem_48 (Fin 10) (Fin 10) (polySumDef_12 (polynomialRingsDef_702 δ) c) lam
  have ht := tot_deg_le_lem_116 abelianHeightsDef_110 (polynomialRingsDef_702 δ)
  have matrix_linear_exists_lem_1318 := tot_deg_le_lem_12
  have core_arithmetic_eq_lem_15176 := tot_deg_le_lem_162 (polynomialRingsDef_702 δ) c
  have h_eq_hyp_8526 := polynomial_rings_le_lem_390 δ c hδ hc
  unfold polynomialRingsDef_702 at *
  have h_tot_deg_le_hyp_98 : (abelianHeightsDef_110 ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := matrix_linear_exists_lem_1318.2; nlinarith [ht.2]
  have h_nat_deg_hyp_56 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have h_eq_hyp_7938 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have h_step_hyp_36586 : δ ^ 31 = δ * δ ^ 30 := by ring
  have h_step_hyp_15774 : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have h_le_hyp_10858 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 h_nat_deg_hyp_56).trans (h_tot_deg_le_hyp_98.trans h_eq_hyp_7938), ?_, (artin_galois_eq_lem_4258.2 h_nat_deg_hyp_56).trans core_arithmetic_eq_lem_15176.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : mvpolyPolySuppDef_6 (abelianHeightsDef_110 ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left matrix_linear_exists_lem_1318.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (abelianHeightsDef_110 ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h_tot_deg_le_hyp_98)
    refine (polynomial_rings_le_lem_1472 h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← h_step_hyp_15774, h_step_hyp_36586]
    have h_eq_hyp_8490 : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (artin_galois_eq_lem_4258.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (polySumDef_12 (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ core_arithmetic_eq_lem_15176.2)
    refine (polynomial_rings_le_lem_1472 (core_arithmetic_eq_lem_15176.1.trans h_eq_hyp_8526) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_eq_hyp_9622 : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [h_step_hyp_15774]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [h_step_hyp_36586, h_eq_hyp_9622]; omega

end AbelianHeightsNs446.X.PolynomialRingsNs1158
