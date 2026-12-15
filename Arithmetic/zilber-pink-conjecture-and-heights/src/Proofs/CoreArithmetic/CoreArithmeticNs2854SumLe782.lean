import Proofs.CoreArithmetic.CoreArithmeticNs2854WeightsSumLe1164
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs36
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2532
variable {A : ConvexMeasureReductionNs} {n : ℕ} {S : CoreArithmeticNs106 A n} {P : A.CoreArithmeticInjNs2} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.CoreArithmeticNs16} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.CoreArithmeticNs16} {E : ConvexMeasureNs1482 A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.tensor_liouville_le_lem_2 P).M.F} {x : (A.tensor_liouville_le_lem_2 P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => E α ω) (frame : ConvexMeasureNs2250 P (CombinatoricsGraphNs350 w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1)))
  (hd : ∀ v, dist (y v) (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) ≤ e) (hu : ∀ v, dist (u v) (tendstoCardNcardDef v • y v) ≤ 2)
  (hx : dist x (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 (P.2 s))) ≤ 1)
include hP deriv_norm_eventually_lem frame inj unit hd hu hx

theorem sum_le_lem_782 : dist x ((∑ v : Fin (K + 2), tendstoCardNcardDef v) • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N tendstoCardNcardDef (P.2 s) deriv_norm_eventually_lem frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold tendstoCardNcardDef; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrix_eq_lem_558] at exact
  have IsSumZmodLePred8 := (sum_le_of_inj_lem_14 (A.tensor_liouville_le_lem_2 P).mass P.1 (N := fun v => zmodZmodDef_250 (N v : ZMod P.1)) (CoreArithmeticNs1622.inj_zmod_eq_lem.comp inj) u
    (fun v => tendstoCardNcardDef v • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) (coeffDef_52 (P.2 s))).1
  have sum : ∑ v, dist (u v) (tendstoCardNcardDef v • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have det_eq_lem_342 := dist_triangle (u v) (tendstoCardNcardDef v • y v) (tendstoCardNcardDef v • S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at det_eq_lem_342
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (tendstoCardNcardDef v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (IsSumZmodLePred8.trans sum)) exact).trans_eq (by ring))

theorem core_arithmetic_le_lem_6222 (det_eq_lem_278 : CoreArithmeticStruct148) {r ρ : ℝ} (abelianHeightsDef_526 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, norm_integral_eq_of_measurable_lem (y v) = ρ)
    (hr : ∀ t, norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w t) (wittSubspaceDef_758 j) P E) = r ∧ (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w t) (wittSubspaceDef_758 j) P E).integrable_integral_eq_of_tendsto_lem = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * r := by
  have hm : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have polynomial_rings_mem_of_has_deriv_deriv_lem := (S.cont P hP).polynomial_rings_mem_of_has_deriv_deriv_lem E _ (wittSubspaceDef_758 j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) deriv_norm_eventually_lem frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => abs_lt_lem_508 j) inj unit
  simp only [← map_intCast P.2, ← matrix_eq_lem_558, card_lt_lem_30, Finset.univ_unique, Finset.sum_singleton] at polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_sum_hyp_306 : ∑ v, r * (r - dist (u v) (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E)) - S.κ ≤
      tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 (P.2 s))) (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E) :=
    (hr 0).1 ▸ polynomial_rings_mem_of_has_deriv_deriv_lem
  have IsConvexMeasureExistsPred58 := sum_le_lem_434 det_eq_lem_278 abelianHeightsDef_526 he (fun v => (hr (N v)).1) hy hd hu
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_66 (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E)
    (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 (P.2 s))) x
  have cs := (abs_le.1 (abs_le_lem_606 x.matrix_linear_eq_lem_3254 (S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w s) (wittSubspaceDef_758 j) P E).matrix_linear_eq_lem_3254)).2
  have c₂ := mul_le_mul_of_nonneg_left ((FilteredRingGrading.matrix_linear_le_lem_668 hm _).trans_eq (hr s).1) (convex_measure_eq_zero_lem_728 x.matrix_linear_eq_lem_3254)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, (hr s).2, mul_zero, sub_zero, convex_measure_eq_lem_500] at cs
  rw [(hr s).1, dist_comm, convex_measure_eq_lem_500] at sum_ne_zero_of_abs_lem
  linarith [mul_le_mul_of_nonneg_left hx abelianHeightsDef_526.le]
end CoreArithmeticNs2532
open CoreArithmeticNs2532

theorem core_arithmetic_eq_lem_23950 : IsCoreArithmeticEqPred2794 := by
  intro convexMeasureDef_102 house point move core_arithmetic_prop_lem_420 val_fld_5710 det_eq_lem_278 finish A n L hN 𝒜 _ _ z z' w j u D c ok abelian_heights_eq_lem_3072 u0 hu lift Z val_fld_160
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.CoreArithmeticNs16) = CombinatoricsGraphNs350 w 0 := by
    funext b l
    cases b <;> cases l <;> simp [CombinatoricsGraphNs350]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, convexMeasureDef_462, hD⟩, rep⟩ := lift Z val_fld_160
  obtain ⟨K, un⟩ : ∃ K, WittSubspaceNs36 L K := ⟨_, matrix_linear_le_lem_16 hN⟩
  have M := convexMeasureDef_102 L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have h_le_hyp_6934 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.card_le_of_mvpoly_poly_lem_20
  have h_eq_hyp_8246 := hN.normDef_24.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have lin_indep_exists_lem : L.S.ConvexMeasureNs1988 Z L.π := fun P hP => ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).1 L.S ok.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normDef_24.1)⟩
  obtain ⟨N, h_step_hyp_38658⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [h_step_hyp_38658]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), h_step_hyp_38658]
    omega
  have core_arithmetic_exists_lem_1016 : ∀ v, ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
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
  have convexMeasureDef_460 : ∀ v : Fin (K + 2), ∃ y', A.ConvexMeasureNs4 L.ρ (tendstoCardNcardDef v * A.D y) y' ∧ dist y' (tendstoCardNcardDef v • y) ≤ 2 := fun v => by
    unfold tendstoCardNcardDef
    split_ifs
    · exact ⟨y, ⟨fin, convexMeasureDef_462, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, sum_ne_zero_of_abs_lem⟩ := A.convex_measure_exists_lem_386 fin convexMeasureDef_462.computable_exists_lem_38 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, sum_ne_zero_of_abs_lem⟩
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
  have red := val_fld_5710 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (h_sum_hyp_298.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.coreArithmeticDef_1400.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.coreArithmeticDef_1400.1]) fun _ _ h => h
  have IsConvexMeasureExistsPred58 : ∀ P ∈ L.S.W, L.S.AbelianHeightsLogDerivNs P Z (CombinatoricsGraphNs350 w 0) (wittSubspaceDef_758 j) y (c * L.ε) (100 * L.π) → ∀ E,
      IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.primeDef_126 P (g v • y)) (L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w (N v)) (wittSubspaceDef_758 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.primeDef_126 P (g v • p v)) (tendstoCardNcardDef v • A.primeDef_126 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ val_fld_160.1 (off v) (core_arithmetic_eq_lem_20326 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← ConvexMeasureReductionNs.convex_measure_eq_lem_6320, show (tendstoCardNcardDef v • g v • y : A.M.F) = g v • tendstoCardNcardDef v • y from (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 _ _ _).symm]
      refine ((ConvexMeasureReductionNs.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact sum_ne_zero_of_abs_lem v⟩
  have frames : ∀ P ∈ L.S.W, ConvexMeasureNs2250 P (CombinatoricsGraphNs350 w 0) → ∀ t, ConvexMeasureNs2250 P (CombinatoricsGraphNs350 w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := lin_indep_exists_lem P hP
    have := ((point L.S P _ E hP f hE.1).wittSubspaceDef_454 (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show coreArithmeticDef_198 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (CombinatoricsGraphNs350 w 0) = CombinatoricsGraphNs350 w t by
      funext b l; cases b <;> cases l <;> simp [CombinatoricsGraphNs350, coreArithmeticDef_198]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), tendstoCardNcardDef v := ⟨_, rfl⟩
  have mvpolyPolyDef_862 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, core_arithmetic_eq_of_sum_lem_70]
  have schemes_curves_prop_lem_482 : ∀ P ∈ L.S.W, L.S.AbelianHeightsLogDerivNs P Z (CombinatoricsGraphNs350 w 0) (wittSubspaceDef_758 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittSubspaceNs46 P.1))) ∧ dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 u))
        (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (g v • p v)) (coeffDef_52 (P.2 u))) ≤ 1 → ∀ E, IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) (k • L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := sum_le_lem_782 (x := A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) (s := (u : A.CoreArithmeticNs16)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (IsConvexMeasureExistsPred58 P hP h.1 E hE).1 (IsConvexMeasureExistsPred58 P hP h.1 E hE).2 h.2.2.2
      rw [mvpolyPolyDef_862, hk]
      linarith [un.schemes_curves_prop_lem_482.2.2]
  have height : A.D (C.convex_measure_eq_lem_120 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.card_exists_fld good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.coreArithmeticDef_1400.2.2.2) un.coreArithmeticDef_1400.2.2.1)
    obtain ⟨E, h_step_hyp_40588⟩ := lin_indep_exists_lem P hP
    have hE : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_step_hyp_40588.1, h_step_hyp_40588.2.trans (by linarith)⟩
    have hx := hx.trans un.schemes_curves_prop_lem_482.2.1
    have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.schemes_curves_prop_lem_482.1.le
    have polynomial_rings_prop_of_finrank_lem := sum_le_lem_820 j L.S
    obtain ⟨artin_galois_eq_lem_1644, lo, small, G₁, G₂⟩ := un.wittSubspaceDef_534 (tac_step_4 L.S (wittSubspaceDef_758 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right h_le_hyp_6934 un.schemes_curves_prop_lem_482.1.le)
      polynomial_rings_prop_of_finrank_lem.1 (polynomial_rings_prop_of_finrank_lem.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.prop_fld_2326)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (wittSubspaceDef_758 j) (wittSubspaceDef_758 j)).2
    have IsSumEqZeroPred6 : ∀ (a : SchemesCurvesNs400) (x : A.M.F), norm_integral_eq_of_measurable_lem (a • x) = norm_integral_eq_of_measurable_lem x := fun a x =>
      (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (by rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]; exact A.toConvexMeasureNs210.convex_measure_eq_lem_6266 a x x)
    have abelianHeightsDef_526 := (half_pos artin_galois_eq_lem_1644).trans_le lo
    have low := core_arithmetic_le_lem_6222 hP hE.1 h.1 inj unit (IsConvexMeasureExistsPred58 P hP h E hE).1 (IsConvexMeasureExistsPred58 P hP h E hE).2 hx det_eq_lem_278 abelianHeightsDef_526 small
      (fun v => (ConvexMeasureReductionNs.convex_measure_eq_lem_3584 P _).trans (IsSumEqZeroPred6 _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_type_bridge : norm_integral_eq_of_measurable_lem (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254 := by
      rw [FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← ConvexMeasureReductionNs.convex_measure_eq_lem_7690, ConvexMeasureReductionNs.convex_measure_eq_lem_3584, FilteredRingGrading.matrix_linear_eq_lem_3254]
    have up : norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254 ≤ k * (tac_step_4 L.S (wittSubspaceDef_758 j) 0 + (c * L.ε + L.ε / 2)) := by
      have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) ≤ _ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (k • L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) P E) :=
        dist_triangle (A.primeDef_126 P (C.convex_measure_eq_lem_120 u)) (k • L.S.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) P E) 0
      rw [ConvexMeasureReductionNs.convex_measure_eq_lem_3584, convex_measure_eq_lem_6884, (hr u).1] at det_eq_lem_342
      linarith [FilteredRingGrading.matrix_linear_le_lem_668 hm (C.convex_measure_eq_lem_120 u), schemes_curves_prop_lem_482 P hP ⟨h, inj, unit, hx⟩ E hE]
    have matrix_norm_abs_exists_lem : ∑ v, norm_integral_eq_of_measurable_lem (g v • p v).matrix_linear_eq_lem_3254 ≤ (2 + K / 2) * norm_integral_eq_of_measurable_lem y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * norm_integral_eq_of_measurable_lem y + 2) fun v _ => ?_).trans_eq ?_
      · have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (p v) ≤ _ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tendstoCardNcardDef v • y) := dist_triangle (p v) (tendstoCardNcardDef v • y) 0
        rw [convex_measure_eq_lem_6884] at det_eq_lem_342
        linarith [FilteredRingGrading.matrix_linear_le_lem_668 hm (g v • p v), IsSumEqZeroPred6 (g v) (p v), sum_ne_zero_of_abs_lem v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
        simp
        ring
    rw [statement_type_bridge] at low
    have linear_recurrence_eq_lem_476 := L.S.prop_fld_2326
    have wittSubspaceDef_534 := combinatorics_graph_le_lem_3074 (S := ∑ v, norm_integral_eq_of_measurable_lem (g v • p v).matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 _) k.coe_nonneg (by linarith [un.schemes_curves_prop_lem_482.1]) artin_galois_eq_lem_1644 lo up
      (by linarith [mul_le_mul_of_nonneg_right matrix_norm_abs_exists_lem abelianHeightsDef_526.le]) (by positivity) G₁ G₂
    have law := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.wittSubspaceDef_534 C u u0 neg
    have := mul_le_mul_of_nonneg_left wittSubspaceDef_534 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [mvpolyPolyDef_862] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeff_deg_le_of_mvpoly_poly_lem⟩ := finish L hN Z Z id (CombinatoricsGraphNs350 w u) (CombinatoricsGraphNs350 w u) (wittSubspaceDef_758 j) (C.convex_measure_eq_lem_120 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, mvpolyPolyDef_862]; positivity) (L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [CoreArithmeticNs106.IsConvexMeasureExistsPred2, (L.S.cont P hP).IsAbsExistsPred204.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact schemes_curves_prop_lem_482 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.schemes_curves_prop_lem_482.2.1⟩ E hE⟩) lin_indep_exists_lem val_fld_160.1
    (le_trans (show card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [MatrixLinearNs370.card_abs_prod_le_lem]) h_eq_hyp_8246.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeff_deg_le_of_mvpoly_poly_lem

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
