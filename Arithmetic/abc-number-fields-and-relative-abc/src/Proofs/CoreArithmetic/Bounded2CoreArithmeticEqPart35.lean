import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs36Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176 Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.CoreArithmeticNs2532
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_14332 {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n} (h : L.WittSubspaceNs36) :
    CoreArithmeticNs2532.WittSubspaceNs36 L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, wittSubspaceDef_592⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, coreArithmeticDef_2634, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, artinGaloisDef_1300, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have PolynomialRingsNs994 : (1 : ℝ) ≤ L.U := by linarith
  have tensorPower : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ PolynomialRingsNs994 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ PolynomialRingsNs994
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have val_fld_2816 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [tensorPower (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (val_fld_2816.trans (pow_le_pow_right₀ PolynomialRingsNs994 hi))
  have artin_galois_eq_lem_1644 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have sum_eq_lem_1224 : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have ConvexMeasureNs1344 : 1 ≤ L.J := (one 36).trans J
  have polynomial_rings_eq_lem_3886 : m * L.ρ ≤ L.S.CombinatoricsGraphNs470 := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_le_hyp_4760 : (m : ℝ) * L.ρ ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast polynomial_rings_eq_lem_3886
  have h_le_hyp_5524 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [tensorPower (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have ArtinGaloisNs1956 : (1 : ℝ) ≤ L.S.CombinatoricsGraphNs470 := by exact_mod_cast L.S.one_le
  have c0 := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.CombinatoricsGraphNs470 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_4760 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.CombinatoricsGraphNs470 →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have MatrixLinearNs766 : 0 ≤ L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3 := by positivity
  have matrixLinearDef_900 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have h_le_hyp_11018 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have matrix_eq_zero_lem_168 : L.J ≤ L.h := by
    rw [CoreArithmeticGeneratorsNs.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ PolynomialRingsNs994 (show 3 ≤ 30 by norm_num)])
        (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [CoreArithmeticGeneratorsNs.top, CoreArithmeticGeneratorsNs.h]; field_simp
  have core_arithmetic_ne_zero_lem_264 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_eq_hyp_9224 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, CoreArithmeticGeneratorsNs.ε]; field_simp
  have h_le_hyp_10490 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_eq_hyp_9224, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ polynomial_rings_eq_lem_3886, ?_, ?_, by exact_mod_cast h_le_hyp_5524⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, core_arithmetic_ne_zero_lem_264⟩,
      ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [tensorPower (show 6 < 7 by norm_num), tensorPower (show 7 < 8 by norm_num), tensorPower (show 8 < 9 by norm_num),
        tensorPower (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [tensorPower (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) artinGaloisDef_1300]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [tensorPower (show 1 < 4 by norm_num)]
  · rw [← hm, logDef_2]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12)
        (mul_nonneg (by linarith) (matrixLinearDef_900 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ArtinGaloisNs1956)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((matrixLinearDef_900 (by linarith)).2.trans (by linarith)) (matrixLinearDef_900 (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (matrixLinearDef_900 (by linarith)).1
        ((matrixLinearDef_900 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [tensorPower (show 0 < 12 by norm_num)]) h_le_hyp_4760 (by positivity)
          (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (tensorPower (show 18 < 60 by norm_num)) MatrixLinearNs766
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, logDef_84, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) h_le_hyp_11018
    have t := term (i := 60) (matrixLinearDef_900 one').1 ((matrixLinearDef_900 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ PolynomialRingsNs994 (show 6 ≤ 60 by norm_num)]) h_le_hyp_4760 (by positivity)
          (by positivity)))
    have hT : L.J ≤ L.top := matrix_eq_zero_lem_168.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [tensorPower (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have MatrixLinearNs2180 : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.val_fld_6058.le
    have a₁ := mul_le_mul_of_nonneg_right h_le_hyp_4760 MatrixLinearNs2180
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [tensorPower (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ PolynomialRingsNs994 (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) core_arithmetic_ne_zero_lem_264) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.val_fld_6058.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨artin_galois_eq_lem_1644.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ PolynomialRingsNs994 (show 6 ≤ 30 by norm_num)]
  · intro r e abelianHeightsDef_526 e0 he r₁ r₂
    rw [eK, CoreArithmeticGeneratorsNs.κ₁, ← hε] at *
    have h_le_hyp_3820 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) abelianHeightsDef_526 two_ne_zero).1
        (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ abelianHeightsDef_526 (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.prop_fld_2326 (by positivity)) (by positivity)
        _ = _ := by rw [h_eq_hyp_9224]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_eq_hyp_9224]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [h_eq_hyp_9224]; ring
    have h_le_hyp_2970 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le PolynomialRingsNs994
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [tensorPower (show 5 < 25 by norm_num), one 5])
          (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) artin_galois_eq_lem_1644.le).trans_eq
          (by rw [h_eq_hyp_9224]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 :=
        fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (tensorPower hij) (sq_nonneg ε))
    have h_lt_hyp_350 := w (show 6 < 9 by norm_num)
    have h_lt_hyp_298 := w (show 7 < 9 by norm_num)
    have h_lt_hyp_24 := w (show 8 < 9 by norm_num)
    have h_lt_hyp_1434 := w (show 9 < 10 by norm_num)
    have h_le_hyp_12762 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (tensorPower (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨artin_galois_eq_lem_1644, lo, by linarith, by linarith, by linarith⟩

theorem core_arithmetic_eq_lem_23950 : IsCoreArithmeticEqPred2794 := by
  intro convexMeasureDef_102 house point move core_arithmetic_prop_lem_420 val_fld_5710 det_eq_lem_278 finish A n L hN 𝒜 _ _ z z' w j u D c ok abelian_heights_eq_lem_3072 u0 hu
      lift Z val_fld_160
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.CoreArithmeticNs16) = CombinatoricsGraphNs350 w 0 := by
    funext b l
    cases b <;> cases l <;> simp [CombinatoricsGraphNs350]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, convexMeasureDef_462, hD⟩, rep⟩ := lift Z val_fld_160
  obtain ⟨K, un⟩ : ∃ K, CoreArithmeticNs2532.WittSubspaceNs36 L K := ⟨_, core_arithmetic_eq_lem_14332 hN⟩
  have M := convexMeasureDef_102 L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have h_le_hyp_6934 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.card_le_of_mvpoly_poly_lem_20
  have h_eq_hyp_8246 := hN.normDef_24.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have lin_indep_exists_lem : L.S.ConvexMeasureNs1988 Z L.π := fun P hP => ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).1 L.S ok.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normDef_24.1)⟩
  obtain ⟨N, h_step_hyp_38658⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [h_step_hyp_38658]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), h_step_hyp_38658]
    omega
  have core_arithmetic_exists_lem_1016 : ∀ v, ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h =>
        le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normDef_24.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [abelian_heights_eq_lem_3072 α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using core_arithmetic_exists_lem_1016
  have convexMeasureDef_460 : ∀ v : Fin (K + 2), ∃ y', A.ConvexMeasureNs4 L.ρ (tendstoCardNcardDef v * A.D y) y' ∧ dist y' (tendstoCardNcardDef v • y) ≤
      2 := fun v => by
    unfold tendstoCardNcardDef
    split_ifs
    · exact ⟨y, ⟨fin, convexMeasureDef_462, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, sum_ne_zero_of_abs_lem⟩ := A.convex_measure_exists_lem_386 fin convexMeasureDef_462.computable_exists_lem_38 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, sum_ne_zero_of_abs_lem⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj sum_ne_zero_of_abs_lem using convexMeasureDef_460
  obtain ⟨C⟩ := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.card_exists_fld (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [h_step_hyp_38658, h_step_hyp_38658] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.matrix_linear_eq_lem_120 _, CoreArithmeticNs1618.convex_measure_le_lem_210 (obj v).2.1 _⟩
  have h_sum_hyp_298 : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.convex_measure_eq_lem_2552 (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.CoreArithmeticNs16) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have h_step_hyp_50580 : WittSubspaceNs70.logHeightFinrankDef_2 (u : A.CoreArithmeticNs16) ≤ L.J := by
    have := (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right h_le_hyp_6934 un.height.1
  have red := val_fld_5710 L.S C u _ (2 * L.J) ne un.range.2.1
      (le_trans (add_le_add (h_sum_hyp_298.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2)
        (by linarith [un.coreArithmeticDef_1400.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁)
      (by rw [Nat.cast_succ c]; linarith [un.coreArithmeticDef_1400.1]) fun _ _ h => h
  have IsConvexMeasureExistsPred58 : ∀ P ∈ L.S.W, L.S.AbelianHeightsLogDerivNs P Z (CombinatoricsGraphNs350 w 0) (wittSubspaceDef_758 j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.primeDef_126 P (g v • y)) (L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.primeDef_126 P (g v • p v)) (tendstoCardNcardDef v • A.primeDef_126 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ val_fld_160.1 (off v)
        (core_arithmetic_eq_lem_20326 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← ConvexMeasureReductionNs.convex_measure_eq_lem_6320, show (tendstoCardNcardDef v • g v • y : A.M.F) =
          g v • tendstoCardNcardDef v • y from (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 _ _ _).symm]
      refine ((ConvexMeasureReductionNs.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact sum_ne_zero_of_abs_lem v⟩
  have frames : ∀ P ∈ L.S.W, ConvexMeasureNs2250 P (CombinatoricsGraphNs350 w 0) → ∀ t, ConvexMeasureNs2250 P (CombinatoricsGraphNs350 w t) :=
      fun P hP f t => by
    obtain ⟨E, hE⟩ := lin_indep_exists_lem P hP
    have := ((point L.S P _ E hP f hE.1).wittSubspaceDef_454 (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show coreArithmeticDef_198 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (CombinatoricsGraphNs350 w 0) = CombinatoricsGraphNs350 w t by
      funext b l; cases b <;> cases l <;> simp [CombinatoricsGraphNs350, coreArithmeticDef_198]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), tendstoCardNcardDef v := ⟨_, rfl⟩
  have mvpolyPolyDef_862 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, core_arithmetic_eq_of_sum_lem_70]
  have schemes_curves_prop_lem_482 : ∀ P ∈ L.S.W, L.S.AbelianHeightsLogDerivNs P Z (CombinatoricsGraphNs350 w 0) (wittSubspaceDef_758 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittSubspaceNs46 P.1))) ∧
          dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 u))
        (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (g v • p v))
                 (coeffDef_52 (P.2 u))) ≤ 1 → ∀ E, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) (k • L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := sum_le_lem_782 (x := A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) (s := (u : A.CoreArithmeticNs16)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (IsConvexMeasureExistsPred58 P hP h.1 E hE).1 (IsConvexMeasureExistsPred58 P hP h.1 E hE).2 h.2.2.2
      rw [mvpolyPolyDef_862, hk]
      linarith [un.schemes_curves_prop_lem_482.2.2]
  have height : A.D (C.convex_measure_eq_lem_120 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.card_exists_fld good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.coreArithmeticDef_1400.2.2.2)
          un.coreArithmeticDef_1400.2.2.1)
    obtain ⟨E, h_step_hyp_40588⟩ := lin_indep_exists_lem P hP
    have hE : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_step_hyp_40588.1, h_step_hyp_40588.2.trans (by linarith)⟩
    have hx := hx.trans un.schemes_curves_prop_lem_482.2.1
    have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.schemes_curves_prop_lem_482.1.le
    have polynomial_rings_prop_of_finrank_lem := sum_le_lem_820 j L.S
    obtain ⟨artin_galois_eq_lem_1644, lo, small, G₁, G₂⟩ := un.wittSubspaceDef_534 (tac_step_4 L.S (wittSubspaceDef_758 j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right h_le_hyp_6934 un.schemes_curves_prop_lem_482.1.le)
      polynomial_rings_prop_of_finrank_lem.1 (polynomial_rings_prop_of_finrank_lem.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.prop_fld_2326)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (wittSubspaceDef_758 j)
        (wittSubspaceDef_758 j)).2
    have IsSumEqZeroPred6 : ∀ (a : SchemesCurvesNs400) (x : A.M.F), norm_integral_eq_of_measurable_lem (a • x) = norm_integral_eq_of_measurable_lem x := fun a x =>
      (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1
          (by rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]; exact A.toConvexMeasureNs210.convex_measure_eq_lem_6266 a x x)
    have abelianHeightsDef_526 := (half_pos artin_galois_eq_lem_1644).trans_le lo
    have low := core_arithmetic_le_lem_6222 hP hE.1 h.1 inj unit (IsConvexMeasureExistsPred58 P hP h E hE).1
        (IsConvexMeasureExistsPred58 P hP h E hE).2 hx det_eq_lem_278 abelianHeightsDef_526 small
      (fun v => (ConvexMeasureReductionNs.convex_measure_eq_lem_3584 P _).trans (IsSumEqZeroPred6 _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_type_bridge : norm_integral_eq_of_measurable_lem (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254 := by
      rw [FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← ConvexMeasureReductionNs.convex_measure_eq_lem_7690, ConvexMeasureReductionNs.convex_measure_eq_lem_3584, FilteredRingGrading.matrix_linear_eq_lem_3254]
    have up : norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254 ≤ k * (tac_step_4 L.S (wittSubspaceDef_758 j) 0 + (c * L.ε + L.ε / 2)) := by
      have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) ≤ _ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
          (k • L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) P E) :=
        dist_triangle (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) (k • L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) P E) 0
      rw [ConvexMeasureReductionNs.convex_measure_eq_lem_3584, convex_measure_eq_lem_6884, (hr u).1] at det_eq_lem_342
      linarith [FilteredRingGrading.matrix_linear_le_lem_668 hm (C.convex_measure_eq_lem_120 u), schemes_curves_prop_lem_482 P hP ⟨h, inj, unit, hx⟩ E hE]
    have matrix_norm_abs_exists_lem : ∑ v, norm_integral_eq_of_measurable_lem (g v • p v).matrix_linear_eq_lem_3254 ≤ (2 + K / 2) * norm_integral_eq_of_measurable_lem y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * norm_integral_eq_of_measurable_lem y + 2) fun v _ =>
          ?_).trans_eq ?_
      · have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (p v) ≤ _ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tendstoCardNcardDef v • y) := dist_triangle (p v) (tendstoCardNcardDef v • y) 0
        rw [convex_measure_eq_lem_6884] at det_eq_lem_342
        linarith [FilteredRingGrading.matrix_linear_le_lem_668 hm (g v • p v), IsSumEqZeroPred6 (g v) (p v), sum_ne_zero_of_abs_lem v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
        simp
        ring
    rw [statement_type_bridge] at low
    have linear_recurrence_eq_lem_476 := L.S.prop_fld_2326
    have wittSubspaceDef_534 := combinatorics_graph_le_lem_3074 (S := ∑ v, norm_integral_eq_of_measurable_lem (g v • p v).matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 _) k.coe_nonneg
        (by linarith [un.schemes_curves_prop_lem_482.1]) artin_galois_eq_lem_1644 lo up
      (by linarith [mul_le_mul_of_nonneg_right matrix_norm_abs_exists_lem abelianHeightsDef_526.le]) (by positivity) G₁ G₂
    have law := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.wittSubspaceDef_534 C u u0 neg
    have := mul_le_mul_of_nonneg_left wittSubspaceDef_534 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [mvpolyPolyDef_862] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeff_deg_le_of_mvpoly_poly_lem⟩ := finish L hN Z Z id (CombinatoricsGraphNs350 w u) (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j)
      (C.convex_measure_eq_lem_120 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, mvpolyPolyDef_862]; positivity) (L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [CoreArithmeticNs106.IsConvexMeasureExistsPred2, (L.S.cont P hP).IsAbsExistsPred204.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact schemes_curves_prop_lem_482 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.schemes_curves_prop_lem_482.2.1⟩ E hE⟩) lin_indep_exists_lem val_fld_160.1
    (le_trans (show card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [MatrixLinearNs370.card_abs_prod_le_lem]) h_eq_hyp_8246.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeff_deg_le_of_mvpoly_poly_lem

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
