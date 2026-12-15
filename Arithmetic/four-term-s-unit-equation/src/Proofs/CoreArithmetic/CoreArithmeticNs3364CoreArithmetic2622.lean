import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem core_arithmetic_prop_lem_2622 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → convexMeasureDef_52) (p m : ℝ) (hm : 0 ≤ m) : MatrixLinearCommNs S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.convex_measure_prop_lem_1608 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, CoreArithmeticNs3666.zero_smul'] at hζ
  have hr := MatrixLinearNs110.convex_measure_eq_lem_6320 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [CoreArithmeticNs3666.zero_smul'] at hr
  simp [hζ, hr]

theorem witt_subspace_eq_lem_324 : IsCoreArithmeticEqPred1962 := by
  intro core_arithmetic_prop_lem_3032 convex_measure_eventually_lem_14 A d n K hN σ _ _
  have hL := convex_measure_eventually_lem_14 K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, core_arithmetic_eq_lem_18688, core_arithmetic_eq_lem_20306, -, -, h_step_hyp_37368, core_arithmetic_eq_lem_24012, -, -, -, -, -, -, h_step_hyp_39032, -, -,
    h_step_hyp_55108, h_step_hyp_8470, -⟩ := core_arithmetic_prop_lem_3032.rep
  obtain ⟨-, -, -, -, -, -, -, -, h_step_hyp_59940, -⟩ := core_arithmetic_prop_lem_3032.MatrixLinearNs2798
  have hπ : 0 < K.π := hN.normDef_24.1
  have hμ : 0 ≤ K.μ := hN.core_arithmetic_le_lem_5734
  have card_eq_lem_670 : ∀ {Z : σ → convexMeasureDef_52} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      MatrixLinearCommNs K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → MatrixLinearCommNs K.S Z a y e' p' m' :=
    fun h he hp hm => core_arithmetic_eq_lem_20306 K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, card_eq_lem_318 := ?_, zero := ?_, ext := ?_, core_arithmetic_prop_lem_586 := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, card_eq_lem_670 h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      h_step_hyp_37368 K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (core_arithmetic_eq_lem_18688 K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := core_arithmetic_eq_lem_24012 K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.AbelianHeightsNs112 y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have h_step_hyp_56588 : K.S.AbelianHeightsNs112 y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact card_eq_lem_670 (h_step_hyp_55108 K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo h_step_hyp_56588) (by linarith [hN.core_arithmetic_le_lem_2354]) le_rfl
      (by push_cast; linarith [hN.coreArithmeticDef_1400.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := h_step_hyp_8470 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have val_fld_4070 : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact card_eq_lem_670 h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.card_eq_lem_318 y h.1.1 hs, ?_⟩
    have h' := h_step_hyp_8470 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, core_arithmetic_prop_lem_2622 K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, h_step_hyp_39032 K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show MatrixLinearCommNs K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := h_step_hyp_59940 K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (core_arithmetic_eq_lem_18688 K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end Arithmetic2.E.CoreArithmeticNs3364
