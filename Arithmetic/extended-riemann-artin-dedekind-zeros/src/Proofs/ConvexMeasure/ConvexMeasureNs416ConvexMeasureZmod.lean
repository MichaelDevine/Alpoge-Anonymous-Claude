module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs416

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem convex_measure_prop_of_zmod_lem_116 (S : WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (b β)) (hc : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K MatrixLinearNs1982 : 𝔅 → AbsAbsStruct r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_step_hyp_8816 : ∀ β i j μ, MatrixLinearNs1982 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b β j μ) (s : ℤ) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, IsConvexMeasureEqPred56 n ((3 * a) • MatrixLinearNs1982 β) := by
    intro β i
    have h_step_hyp_40776 : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have matrix_linear_exists_lem_1318 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have core_arithmetic_eq_lem_1284 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : rho r i ≤ (r : ℝ) / 2 := by
        unfold ArtinDedekindLSeries.ConvexMeasureNs188.rho
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have abs_eq_lem_1044 := (hc β).1 j
      have artin_galois_exists_lem_376 := (hb β).1 j
      have matrix_linear_eq_lem_10524 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • MatrixLinearNs1982 β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_8816]
      show Measurable fun μ => ((3 * a) • MatrixLinearNs1982 β) i j μ
      rw [this]
      exact measurable_const.mul (abs_eq_lem_1044.add (matrix_linear_eq_lem_10524.mul artin_galois_exists_lem_376))
    · obtain ⟨MatrixLinearNs2072, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (MatrixLinearNs2072 + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_8816]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact h_step_hyp_40776 j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_8816]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_8816, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have h_step_hyp_6848 : ∀ β, MatrixLinearNs1134 fun ω => Z ω β := fun β =>
    IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982 β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, ConvexMeasureConeNs2 (fun ω => Z ω β) (t β) := fun β => abs_eq_lem_228 S (hT β) (h_step_hyp_6848 β) (some s)
  have h_eq_hyp_2360 : ∀ β, ConvexMeasureConeNs14 (t β) := fun β => abs_eq_lem_548 S (hT β) (h_step_hyp_6848 β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      norm_integral_eq_of_measurable_lem ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => norm_integral_eq_of_measurable_lem (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → ConvexMeasureConeNs2 (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _
    | cons β l ih =>
      intro hnd
      obtain ⟨h_integrable_hyp_10, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, h_step_hyp_43324⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        MatrixLinearNs1134.convex_measure_eq_lem_4506 (E := fun β ω => Z ω β) IsConvexMeasureExistsPred82 (i := Subtype.val) fun γ => γ.2
      have hy := h_step_hyp_43324 β h_integrable_hyp_10
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (CombinatoricsGraphVarNs.convex_measure_eq_lem_2958 hind (h_eq_hyp_2360 β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have coeff_ne_zero_of_val_lem : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine ConvexMeasureNs1308.convex_measure_eq_lem_178 ((hfix β).mono fun ω ω' h => ?_) (h_step_hyp_43324 a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, coeff_ne_zero_of_val_lem⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs416
