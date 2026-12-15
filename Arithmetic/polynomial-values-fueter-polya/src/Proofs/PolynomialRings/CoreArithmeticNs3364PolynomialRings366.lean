import Proofs.CoreArithmetic.Arithmetic2NcardEq
import Proofs.CoreArithmetic.ConstantFamilyCoreArithmeticEq
import Proofs.CoreArithmetic.WittSubspaceNs908CoreArithmeticLePart2
import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsLePart2
import Proofs.PolynomialRings.WittSubspaceNs908SumProdEq
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLog
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032
import Proofs.CoreArithmetic.GCoreArithmeticEqPart2

namespace Arithmetic2.E.CoreArithmeticNs3364
def polynomialRingsDef_366 (a k : ℕ) : ℕ := IsExpLePred30 a (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def IsMvpolyPolyCardExistsPred44 (k : ℕ) : ℕ := (polynomialRingsDef_366 (5 * k ^ 2) (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k
end Arithmetic2.E.CoreArithmeticNs3364

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

open ConstantFamily in
theorem prime_zmod_le_of_card_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (coeff_ne_zero_of_val_lem : Nonempty ι)
    (h_lin_indep_not_hyp : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : MatrixLinearNs1650.CoreArithmeticNs3364, s.A ≤ comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (σ : ℝ)
      (E : G.MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) → comparisonConstant (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant (a ^ 2) a k * G.zmodDef_352 s ζ E σ ∧ ∀ x x' : MatrixLinearNs1650.ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
        x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → absDef_456 x + absDef_456 x' ≤ k →
        |ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y x) (G.zmodDef_250 s ζ E σ y x') - G.zmodDef_352 s ζ E σ * IsConvexMeasureLePred102 p dep (s.N * σ) y x x'| ≤
          1 / k * G.zmodDef_352 s ζ E σ := by
  have h_step_hyp_26392 : ConvexMeasureStruct126 := convex_measure_prop_lem_764 abs_subset_lem_38 card_exists_lem_76 convex_measure_eq_lem_2478 convex_measure_eq_lem_5518 convex_measure_eq_lem_6050 convex_measure_le_lem_850 convex_measure_eq_lem_7256 convex_measure_eq_lem_5222 convex_measure_le_lem_1952 matrix_linear_eq_lem_13392 matrix_linear_eq_lem_4752 matrix_linear_eq_lem_3888
  have hnum : IsConvexMeasureLePred96 := core_arithmetic_le_lem_494 core_arithmetic_eq_lem_24524
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact le_trans (h_lin_indep_not_hyp l).1 (h_lin_indep_not_hyp l).2
  haveI : Nonempty (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩
  have hb1 : 1 ≤ absDef dep := Fintype.card_pos
  have h_le_hyp_774 : absDef dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc absDef dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have h_step_hyp_30152 : ∀ β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep, MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨hε0, prop_fld_734, h_step_hyp_28202, h_le_hyp_14570⟩ := core_arithmetic_eq_lem_24524.2 (absDef dep) k hk
  obtain ⟨val_fld_5594, -⟩ := core_arithmetic_eq_lem_24524.1 (absDef dep) hb1
  obtain ⟨-, hN, hAF, h_step_hyp_31844, h_le_hyp_18⟩ := hnum (absDef dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) := (hnum (absDef dep) n k hb1 hn1 hk).1
  obtain ⟨hA, core_arithmetic_eq_lem_15176, par⟩ := convex_measure_eq_lem_3410 (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) (MatrixLinearNs1650.ConvexMeasureNs1770.artinGaloisDef_1574 dep) n
    (coreArithmeticDef_2348 (absDef dep) k) hε0 h_step_hyp_28202 hn1 h_step_hyp_30152
  have core := convex_measure_eq_lem_5806 G.convex_measure_eq_lem_5864 dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hk (coreArithmeticDef_2894 (absDef dep)) (coreArithmeticDef_2348 (absDef dep) k) hε0 val_fld_5594 (h_step_hyp_26392 dep) prop_fld_734 h_step_hyp_28202 h_le_hyp_14570
    (logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) (sqrtDef_12 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k))
    (coreArithmeticDef_748 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) (coreArithmeticDef_2326 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k)) hA core_arithmetic_eq_lem_15176 par
  have hmono : (comparisonConstant (absDef dep) n k : ℝ) ≤ comparisonConstant (a ^ 2) a k := by
    exact_mod_cast core_arithmetic_eq_zero_lem_218 _ _ _ _ _ _ h_le_hyp_774 hn le_rfl
  refine ⟨⟨logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k), coreArithmeticDef_2348 (absDef dep) k, hA, hε0⟩, hAF.trans hmono, prop_fld_734, ?_, ?_, ?_⟩
  · show coreArithmeticDef_2348 (absDef dep) k / logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant (a ^ 2) a k : ℝ) * (coreArithmeticDef_2348 (absDef dep) k / logSqrtDef_6 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_le_hyp_18.trans hmono).trans hσ
    obtain ⟨hl, h_sum_hyp_72⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_sum_hyp_72⟩
    calc (1 : ℝ) ≤ comparisonConstant (absDef dep) n k * (coreArithmeticDef_748 (absDef dep) n (coreArithmeticDef_2348 (absDef dep) k) / 2) := h_step_hyp_31844
      _ ≤ comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem polynomial_rings_le_lem_564 (M : ℕ) {n n' : ℕ} (h : n ≤ n') : coreArithmeticDef_1440 M n ≤ coreArithmeticDef_1440 M n' := by
  unfold coreArithmeticDef_1440 coreArithmeticDef_1114 combinatoricsGraphDef_180 coreArithmeticDef_1054 coreArithmeticDef_1512
  gcongr <;> norm_num

open CoreArithmeticNs2322 in
theorem polynomial_rings_prop_lem_490 (st : WittSubspaceNs1034) {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m a : ℕ} {J : ℝ} (hH : MatrixLinearNs104 T s m)
    (hn : T.n ≤ a) (matrix_eq_zero_lem_168 : (IsExpLePred30 a m : ℝ) ≤ J) : IsPrimeZmodExistsPred6 T s m (IsExpLePred30 a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (core_arithmetic_le_lem_5446 hH).2.2.1
  have linear_recurrence_eq_lem_486 : 1 ≤ coreArithmeticDef_1440 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold coreArithmeticDef_1440; omega)
  have mono : IsExpLePred30 T.n m ≤ IsExpLePred30 a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (polynomial_rings_le_lem_564 2000 hn) 2))
  have hF : IsPrimeExistsPred106 T s m (IsExpLePred30 a m) J := core_arithmetic_prop_lem_1048 G.core_arithmetic_eq_lem_4178 core_arithmetic_prop_lem_3032 st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) matrix_eq_zero_lem_168)
  have h_eq_hyp_1614 := CombinatoricsGraphNs812.core_arithmetic_eq_lem_21142 CombinatoricsGraphNs812.abs_eq_lem_1156
  have h_eq_hyp_4186 := core_arithmetic_le_lem_4060 h_eq_hyp_1614 combinatorics_graph_eq_lem_4068 combinatorics_graph_le_lem_70 combinatorics_graph_le_lem_138 combinatorics_graph_eq_lem_4776 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682
  have hPl := core_arithmetic_eq_lem_10970 h_eq_hyp_1614 h_eq_hyp_4186 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_4776 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 CombinatoricsGraphNs812.core_arithmetic_eq_lem_14046
  have hR : IsCoreArithmeticLePred192 := core_arithmetic_eq_lem_8570 hPl CombinatoricsGraphNs812.abs_eq_lem_1156 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_4776 CombinatoricsGraphNs812.abs_eq_lem_506 CombinatoricsGraphNs812.core_arithmetic_mem_lem_698 combinatorics_graph_eq_lem_5312
    CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 CombinatoricsGraphNs812.core_arithmetic_eq_lem_14046
  have h_eq_hyp_1778 : IsPrimeAbsZmodEqZeroPred2 := CombinatoricsGraphNs812.core_arithmetic_eq_lem_18320 zmod_eq_zero_lem_90 core_arithmetic_prop_lem_3032.IsCombinatoricsGraphIffPred16 core_arithmetic_eq_lem_11592
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) matrix_eq_zero_lem_168
  have hT := hH.wf
  intro M hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, h_step_hyp_36240⟩ := hF M hM h_matrix_hyp_10
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_hyp_36240 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, h_step_hyp_26672⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, fun y' hy' => ?_⟩
  have h0 := core_arithmetic_eq_zero_lem_798 T _ J q y e p y' hT hV hy'
  have hrd := h_eq_hyp_1778 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_step_hyp_26672 y' hy')
  have core_arithmetic_prop_of_abs_lem_6 := core_arithmetic_eq_lem_2314 T _ J q y e hT h_lt_hyp_600 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_eq_hyp_6812 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_le_lem_480⟩ := hrd r hr
  have ht := core_arithmetic_eq_lem_23752 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 norm_le_lem_480 h_eq_hyp_6812
  have he := core_arithmetic_le_lem_5138 T.k m _ r.γ s.N hk hH.k hH.core_arithmetic_mem_lem_184 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  exact ht.trans (add_le_add le_rfl he)

open CoreArithmeticNs2322 in
theorem polynomial_rings_prop_of_card_lem_6 (st : WittSubspaceNs1034) {T : WittSubspaceNs848} {a : ℕ} (hT : T.MatrixLinearNs126) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : IsPrimeExistsPred126 T (polynomialRingsDef_366 a T.k) (polynomialRingsDef_366 a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_hyp_14932 : T.k + 1 ≤ 20 * T.k ^ 4 := (core_arithmetic_lt_lem_844 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_norm_lt_hyp_12, hsN, h_sqrt_le_hyp_74, hs⟩ := prime_zmod_le_of_card_lem_2 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, artin_galois_eq_lem_8704, h_measurable_hyp_14, hmN⟩ := core_arithmetic_lt_lem_844 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_sqrt_le_hyp_74
  intro J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  have hJ1 : ((IsExpLePred30 a (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_hyp_27176 : Arithmetic2.artinGaloisDef M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_eq_lem_8704) h_lt_hyp_1466)
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ := polynomial_rings_prop_lem_490 st ⟨hT, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩ hn hJ1 M hM h_step_hyp_27176
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, hR⟩ := hy y e hV
  obtain ⟨h_le_hyp_13218, prop_fld_854, hkp, h_diff_on_diff_hyp_34⟩ :=
    core_arithmetic_lt_lem_570 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_sqrt_le_hyp_74 hsN h_eq_hyp_9184 h_le_hyp_3124
  refine ⟨p, hp, s.N * σ, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, fun y' hy' => ?_⟩
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_43110⟩ := hs p W ζ σ E y' h_step_hyp_10822 hU h_diff_on_diff_hyp_34 h_le_hyp_3124
  have h_step_hyp_53930 := hR y' hy'
  have core_arithmetic_prop_of_abs_lem_6 := core_arithmetic_eq_lem_2314 T _ J q y e hT h_lt_hyp_600 hV
  intro r hr
  obtain ⟨hS, hK, h_step_hyp_15320, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_hyp_8 := core_arithmetic_le_lem_3812 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_ne_zero_hyp_608 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  have h_lt_hyp_936 : 0 < G.zmodDef_352 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.zmodDef_352 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_hyp_46938 : absDef_456 r.S = 1 := rfl
  have ht := CombinatoricsGraphNs812.core_arithmetic_eq_lem_19132 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodDef_352 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_hyp_936 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_hyp_43110 _ _ hS hK (by rw [h_step_hyp_46938]; omega))
    (fun f hf => ⟨h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.1 (by have := (matrix_linear_eq_lem_8968 f hf).2.2.2.1; rw [h_step_hyp_46938]; omega),
      h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.2.2 (by rw [h_step_hyp_46938]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_hyp_53930 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_hyp_8)

open ConstantTuple WittSubspaceNs908 in
theorem polynomial_rings_le_lem_64 (st : WittSubspaceNs1034) : IsCardLePred8 IsMvpolyPolyCardExistsPred44 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M matrix_eq_zero_lem_168 hτ matrix_linear_eq_lem_8968 hM h_matrix_hyp_10
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := polynomial_rings_le_lem_130 core_arithmetic_eq_lem_17624 ι κ φ n s k hι hκ hφ hn hnk hs
  have h_le_hyp_12350 : 1 ≤ constantSizeC k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350) matrix_eq_zero_lem_168
  obtain ⟨x, hA, hG, -⟩ := combinatorics_graph_le_lem_950 ι φ s k hι hφ schemes_curves_mem_lem_272 hs g τ γ (fun j f => artinGaloisDef (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((matrix_linear_eq_lem_8968 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_600.le, by
      rw [div_le_iff₀ h_lt_hyp_600]; linarith [((matrix_linear_eq_lem_8968 j hj).1 f).2.2.2]⟩, (matrix_linear_eq_lem_8968 j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2⟩)
  have hM' : artinGaloisDef M ≤ ((polynomialRingsDef_1060 ι κ φ n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  have h_lt_hyp_1466 : ((polynomialRingsDef_366 (5 * k ^ 2) (polynomialRingsDef_1060 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    exact_mod_cast (show polynomialRingsDef_366 (5 * k ^ 2) (constantSizeC k) ≤ IsMvpolyPolyCardExistsPred44 k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350))
  have card : Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := polynomial_rings_prop_of_card_lem_6 st (hwf x) (core_arithmetic_le_lem_530 ι κ φ n s k x schemes_curves_mem_lem_272) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J h_lt_hyp_1466 M hM hM'
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, ?_⟩
  intro y e ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, N, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (polynomial_rings_le_lem_1736 polynomial_rings_eq_lem_1044 core_arithmetic_eq_lem_17624 ι κ φ n s k hι hκ hφ hn hnk hs (polynomialRingsDef_366 (5 * k ^ 2) (constantSizeC k)) J pl w g τ γ M q y e ρ x matrix_eq_zero_lem_168 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1⟩) h_dvd_hyp_212 h_step_hyp_28484 (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, h_step_hyp_3920, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_le_lem_26⟩ := abs_eq_lem_656 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_hyp_18680 hz
  exact matrix_linear_eq_lem_1130 coreArithmeticDef_42 matrix_linear_mem_lem_730 polynomial_rings_eq_lem_488 IsCoreArithmeticLePred4 (matrix_linear_le_lem_2330 polynomial_rings_eq_lem_488 core_arithmetic_eq_lem_17624 matrix_linear_lt_lem_460 mvpoly_poly_supp_subset_lem_2 matrix_linear_eq_lem_7042 matrix_linear_eq_lem_11390 witt_subspace_exists_lem_120) matrix_linear_le_lem_1420 core_arithmetic_eq_lem_17624 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (artinGaloisDef_864 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => artinGaloisDef (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => artinGaloisDef (w i f) / J)
    (fun c => ⟨(hρ c).1.1, log_height_le_lem_26 c⟩) (fun j _ f => by rw [totalDegree_X]; exact schemes_curves_mem_lem_272) hkp h_le_hyp_13218 prop_fld_854
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_step_hyp_58996 _ hrep) hA

end Arithmetic2.E.CoreArithmeticNs3364
