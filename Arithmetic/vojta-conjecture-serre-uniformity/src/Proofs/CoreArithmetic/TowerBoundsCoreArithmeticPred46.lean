import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs504ProdLe92
import Proofs.CoreArithmetic.CoreArithmeticNs504FinrankLogEq
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CompleteVarietiesAbsEq1114
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves184
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmetic2066
import Proofs.ArtinGalois.TowerBoundsMvpolyPolyEq

noncomputable section
namespace Arithmetic2.TowerBounds
open NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties

def IsCoreArithmeticPropPred46 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (D : V.SchemesCurvesNs8)
    (f : Fin (q + 1) → V.K) (l : V.SchemesCurvesNs790) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.supp_eventually_lem → (∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value_2 (f i)))| ≤ Real.log (w.bound N)

def IsNormExistsPred78 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (D : V.SchemesCurvesNs8)
    (f : Fin (q + 1) → V.K) (l : V.SchemesCurvesNs790) (M : ℕ+), D.IsLogAbsExistsPred14 l → (∀ i, D.IsSchemesCurvesMemPred18 (𝒜.U i) (f i)) →
      ∃ N, ∀ N', IsCoreArithmeticPropPred46 𝒜 D f l M (N * N')

def IsCoreArithmeticLePred272 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s) (K D A : V.SchemesCurvesNs8)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.PolynomialRingsNs10 g →
    K.IsSchemesCurvesIffPred46 (φ • SchemesCurvesPointsNs.finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.MvpolyPolyStruct58 g K i (κ i)) →
    D.IsClosedExistsPred2 → (∀ i, 𝒜.MvpolyPolyStruct58 g D i (h i)) →
    A.IsCoreArithmeticNeZeroPred6 m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.MvpolyPolyStruct58 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.supp_eventually_lem → P.pt ∉ D.supp_eventually_lem → P.pt ∉ A.supp_eventually_lem →
    Exceptional (G g) (P.value_2 ∘ 𝒜.τ) ∨ Exceptional (e g j (finrank ℚ F)) (P.value_2 ∘ 𝒜.τ) ∨
    ∀ (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790) (S : Finset (Place k)) (N R : ℕ+), IsCoreArithmeticPropPred46 𝒜 K κ h_step_hyp_62784 (factorial_2 (G g)) N →
      IsCoreArithmeticPropPred46 𝒜 D h discrLogAbsDef_6 (factorial_2 (G g)) N → IsCoreArithmeticPropPred46 𝒜 A a abelianHeightsDef_64 (factorial_2 (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      h_step_hyp_62784.height_2 P + discrLogAbsDef_6.height_2 P ≤ discrLogAbsDef_6.idealDef_112 P S + 1 / (j + 1) * abelianHeightsDef_64.height_2 P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem core_arithmetic_eq_lem_12064 : IsNormExistsPred78 := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := CoreArithmeticNs504.LogAbsStruct4 core_arithmetic_eq_lem_14218 (core_arithmetic_exists_lem_432 core_arithmetic_eq_lem_14218
    (abs_eq_lem_1114 core_arithmetic_eq_lem_14218) schemes_curves_eq_lem_3838) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (core_arithmetic_eq_lem_14218 F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem core_arithmetic_prop_of_log_supp_lem {α : Type} {b n artinGaloisDef_710 mvpolyPolyDerivDef_68 coreArithmeticDef_1330 h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (sum_ne_zero_of_abs_lem : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (combinatorics_graph_le_lem_538 : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : artinGaloisDef_710.support.Finite ∧ ∀ w, |h_step_hyp_62784 w - artinGaloisDef_710 w| ≤ b w) (hD : mvpolyPolyDerivDef_68.support.Finite ∧ ∀ w, |discrLogAbsDef_6 w - mvpolyPolyDerivDef_68 w| ≤ b w)
    (hA : coreArithmeticDef_1330.support.Finite ∧ ∀ w, |abelianHeightsDef_64 w - coreArithmeticDef_1330 w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, artinGaloisDef_710 w + ∑ᶠ w, mvpolyPolyDerivDef_68 w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (mvpolyPolyDerivDef_68 w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, coreArithmeticDef_1330 w + E) :
    ∑ᶠ w, h_step_hyp_62784 w + ∑ᶠ w, discrLogAbsDef_6 w ≤ (∑ᶠ (w : α) (_ : q w), min (discrLogAbsDef_6 w) (n w)) + ε * ∑ᶠ w, abelianHeightsDef_64 w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have statement_type_bridge : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (mvpolyPolyDerivDef_68 w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (mvpolyPolyDerivDef_68 w) (n w) := finsum_congr fun w => by
    by_cases zero : mvpolyPolyDerivDef_68 w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := sum_ne_zero_of_abs_lem (fun w => ∑ᶠ _ : q w, min (discrLogAbsDef_6 w) (n w)) (fun w => ∑ᶠ _ : q w, min (mvpolyPolyDerivDef_68 w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (sum_ne_zero_of_abs_lem _ _ hK.1 hK.2)
  have D := abs_le.1 (sum_ne_zero_of_abs_lem _ _ hD.1 hD.2)
  have A := abs_le.1 (sum_ne_zero_of_abs_lem _ _ hA.1 hA.2)
  have T := combinatorics_graph_le_lem_538 (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, coreArithmeticDef_1330 w - ∑ᶠ w, abelianHeightsDef_64 w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [statement_type_bridge] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem log_supp_eq_lem_2 {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : Place F → ι) :
    (fun w : Place F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : Place F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((core_arithmetic_eq_lem_14218 F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((core_arithmetic_eq_lem_14218 F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem fin_place_abs_ne_lem_2 {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem core_arithmetic_ne_lem_42 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : Place F}
    {v : Place k} (above : w.LiesOver2 v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (core_arithmetic_eq_lem_14218 F).1 w ((R : ℕ) : F) 0
  refine fin_place_abs_ne_lem_2 (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((core_arithmetic_eq_lem_14218 k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem core_arithmetic_prop_lem_118 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (matrix_linear_mem_of_val_lem_10 : IsCoreArithmeticLePred46 G)
    (bound : IsArtinGaloisLePred102 e err) : IsCoreArithmeticLePred272 G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all h_step_hyp_29470 h_step_hyp_48422 h_step_hyp_20620
  refine (matrix_linear_mem_of_val_lem_10 g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S N R injDef_44 coreArithmeticDef_1244 polynomial_rings_le_lem_1280 unit
  choose c hc using CoreArithmeticNs504.core_arithmetic_exists_lem_534 𝒜 P ⟨0, all 0⟩
  have close {E : V.SchemesCurvesNs8} {f : Fin (q + 1) → V.K} {l : V.SchemesCurvesNs790} (hl : IsCoreArithmeticPropPred46 𝒜 E f l (factorial_2 (G g)) N)
      (off : P.pt ∉ E.supp_eventually_lem) : (fun w : Place F => -Real.log (w.norm (P.value_2 (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.value_2 (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨log_supp_eq_lem_2 (fun i => P.value_2 (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := core_arithmetic_prop_of_log_supp_lem (b := fun w : Place F => Real.log (w.bound N)) (n := fun w => w.logNorm)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.LiesOver2 v)
    (fun l f hf hl => (CoreArithmeticNs504.finrank_log_supp_le_lem core_arithmetic_eq_lem_14218 N l f hf hl).2)
    (fun w => ((core_arithmetic_eq_lem_14218 F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, core_arithmetic_eq_lem_15176, above⟩ : ∃ v ∈ S, w.LiesOver2 v :=
        by_contra fun no => hT w hw fun v core_arithmetic_eq_lem_15176 above => no ⟨v, core_arithmetic_eq_lem_15176, above⟩
      exact ((core_arithmetic_eq_lem_14218 F).2.1 w R R).2.2.2 (core_arithmetic_ne_lem_42 above (unit v core_arithmetic_eq_lem_15176))).trans
        (CoreArithmeticNs504.finrank_log_sum_le_lem_2 core_arithmetic_eq_lem_14218 R T))
    (close injDef_44 h_step_hyp_29470) (close coreArithmeticDef_1244 h_step_hyp_48422) (close polynomial_rings_le_lem_1280 h_step_hyp_20620) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have tower : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold SchemesCurvesPointsNs.SchemesCurvesNs790.height_2 SchemesCurvesPointsNs.SchemesCurvesNs790.idealDef_112
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [tower]
  field_simp
  ring

end Arithmetic2.TowerBounds
