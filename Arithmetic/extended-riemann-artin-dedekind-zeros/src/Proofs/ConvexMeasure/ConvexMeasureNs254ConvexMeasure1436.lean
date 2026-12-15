module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ConvexMeasureNs1772ConvexMeasureInj
public import Proofs.ConvexMeasure.ConvexMeasureNs278Sum32
public import Proofs.ConvexMeasure.ConvexMeasureNs2134MatrixAbsEq
public import Proofs.ConvexMeasure.ConvexMeasureDefsNsDefsConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1660LogSumLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs254

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_1436 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ h_step_hyp_54004 : ConvexMeasureNs1988 w Γ}
    {y absDef_186 : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act h_step_hyp_54004 absDef_186 δ) (h₁ : MatrixLinearExpansionNs ξ h_step_hyp_54004 0) (h₂ : MatrixLinearExpansionNs y absDef_186 0) : Le act ξ y δ := by
  have h₁' : MatrixLinearExpansionNs h_step_hyp_54004 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : MatrixLinearExpansionNs absDef_186 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := convex_measure_prop_lem_1752 (convex_measure_prop_lem_472 h h₁') h₂'
  simpa using this

theorem convex_measure_eq_lem_4920 {Δ : Type} [Fintype Δ] :
    MatrixLinearExpansionNs (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) (IsAbsIffPred10 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ).Y X = 0 := rfl
  rw [e, convex_measure_prop_lem_1630, one_smul]
  have e' : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (fun _ : Δ => ()) (X o)) = 0 := convex_measure_eq_zero_lem_312 ()
  rw [e', dist_self]

theorem convex_measure_prop_of_bij_card_lem {Γ Δ Θ witt_fld Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → witt_fld)
    (V : Γ → Δ → Ω) (c : witt_fld → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (h_step_hyp_41136 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (h_step_hyp_15398 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ h_step_hyp_41136).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (IsAbsIffPred10 (w := w) 1 φ) (IsAbsIffPred10 1 ψ) (2 * artinGaloisDef_72 τ h) := by
  refine ⟨hact, fun A X h_log_hyp_334 => ?_⟩
  simp only [convex_measure_prop_lem_1630, one_smul]
  exact ConvexMeasureNs1772.convex_measure_prop_of_inj_bij_lem_2 hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ h_step_hyp_41136 t ht h_step_hyp_15398 hτ hh A X h_log_hyp_334

theorem convex_measure_eq_of_bij_lem_14 {κ m k N CoreArithmeticNs3984 : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ))
    (γ : MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) : Function.Bijective fun x : MatrixLinearNs2330 𝓔 N => convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 x γ := by
  constructor
  · intro x y hxy
    simp only [convexMeasureDef_814, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (IsConvexMeasureLePred46 k (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ) α : ZMod N)), ?_⟩
    simp only [convexMeasureDef_814, sub_add_cancel]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs254

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs

theorem convex_measure_prop_of_log_inj_lem_20 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {κ m k N CoreArithmeticNs3984 : ℕ} [NeZero N] [NeZero CoreArithmeticNs3984]
    {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)} {B : ℝ} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (artin_galois_eq_lem_8704 : k < m)
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) (h_inj_hyp_134 : Function.Injective (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))
    (hB : ∀ x α, |(convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Node2) :
    Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) (ConvexMeasureNs1482.tendstoDef sc 7) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_step_hyp_23054 : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (h_step_hyp_48100.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with h_step_hyp_10286
  have h_le_hyp_490 : 0 ≤ B' := le_max_right _ _
  have h_le_hyp_360 : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [h_step_hyp_10286, max_eq_right hb, zero_mul]
      exact val_fld_4070.le
    · rw [h_step_hyp_10286, max_eq_left hb]
      exact hBN
  have h_le_hyp_438 : B' ≤ N := le_trans (le_mul_of_one_le_right h_le_hyp_490 val_fld_1524) h_le_hyp_360
  have h_lt_hyp_64 : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left h_step_hyp_23054 hb
        _ ≤ N := hBN
  have h_nat_deg_eq_hyp_30 : ∀ γ α, |(convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have h_step_hyp_15398 : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, ConvexMeasureNs278.sumDef_32 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 x γ ∈
      Fintype.piFinset fun _ : MatrixLinearNs1586 κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => ConvexMeasureNs278.core_arithmetic_mem_lem_842 hB h_lt_hyp_64 x γ
  have hh : Real.log (Fintype.piFinset fun _ : MatrixLinearNs1586 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := ConvexMeasureNs278.card_ne_zero_of_abs_lem (𝓔 := 𝓔) (h_step_hyp_36032 := h_step_hyp_36032) h_nat_deg_eq_hyp_30 h_le_hyp_490 h_le_hyp_438
  have hact : ∀ γ, Function.Bijective fun x => convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984 x γ := fun γ =>
    ConvexMeasureNs254.convex_measure_eq_of_bij_lem_14 𝓔 h_step_hyp_36032 γ
  have hsum := ConvexMeasureNs1660.log_sum_le_lem_64 hT val_fld_4070 h_le_hyp_490 h_le_hyp_360 hκ
  have h_abs_hyp_36 : ∀ (v : Node2) (i : ℕ) {witt_fld : Type} (ψ : MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984 → witt_fld)
      (c : witt_fld → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, IsConvexMeasureLePred98 v i (IsConvexMeasureLePred46 (m := m) k (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ)) = c (ψ γ)) →
      Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) (IsAbsIffPred10 (w := w) 1 fun a => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N a)) (IsAbsIffPred10 1 ψ)
        (2 * artinGaloisDef_72 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i witt_fld ψ c hc
    refine ConvexMeasureNs254.convex_measure_prop_of_bij_card_lem hact (fun a => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N a)) ψ (ConvexMeasureNs278.sumDef_32 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) c
      (fun u => IsConvexMeasureLePred98 v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht h_step_hyp_15398 hτ hh
    beta_reduce
    rw [ConvexMeasureNs278.convex_measure_eq_lem_5428, ConvexMeasureNs2134.convex_measure_eq_lem_3076, ConvexMeasureNs2134.convex_measure_eq_lem_478, hc]
  cases v with
  | none =>
    refine polynomial_rings_prop_lem_1776 (ConvexMeasureNs254.convex_measure_prop_lem_1436 (convex_measure_prop_of_bij_card_lem_2 hact m
      (δ := fun _ => 2 * artinGaloisDef_72 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (convex_measure_prop_lem_1174 m none _) (convex_measure_prop_lem_554 artin_galois_eq_lem_8704.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := h_abs_hyp_36 none i (fun _ => ()) (fun _ => 0)
        (fun γ => ConvexMeasureNs2134.convex_measure_prop_lem_562 hik _)
      exact ConvexMeasureNs254.convex_measure_prop_lem_1436 h0 (fun X _ => by simp) ConvexMeasureNs254.convex_measure_eq_lem_4920
    · rw [if_neg hik]
      refine h_abs_hyp_36 none i (fun γ => IsConvexMeasureLePred98 none (i + k - m) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ))
        (fun e => if hx : ∃ γ, IsConvexMeasureLePred98 none (i + k - m) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ) = e then
          IsConvexMeasureLePred98 none i (IsConvexMeasureLePred46 (m := m) k (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', IsConvexMeasureLePred98 none (i + k - m) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ') = IsConvexMeasureLePred98 none (i + k - m) (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact ConvexMeasureNs2134.convex_measure_prop_lem_1276 (by omega) artin_galois_eq_lem_8704.le hx.choose_spec.symm
  | some s =>
    refine polynomial_rings_prop_lem_1776 (ConvexMeasureNs254.convex_measure_prop_lem_1436 (convex_measure_prop_of_bij_card_lem_2 hact m
      (δ := fun _ => 2 * artinGaloisDef_72 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (convex_measure_prop_lem_1174 m (some s) _) (convex_measure_prop_lem_1038 artin_galois_eq_lem_8704.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine h_abs_hyp_36 (some s) i (fun γ => IsConvexMeasureLePred98 (some s) i (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ))
        (fun e => if hx : ∃ γ, IsConvexMeasureLePred98 (some s) i (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ) = e then
          IsConvexMeasureLePred98 (some s) i (IsConvexMeasureLePred46 (m := m) k (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', IsConvexMeasureLePred98 (some s) i (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ') = IsConvexMeasureLePred98 (some s) i (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact ConvexMeasureNs2134.convex_measure_prop_lem_1820 s hik.le artin_galois_eq_lem_8704.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact h_abs_hyp_36 (some s) i id (fun γ => IsConvexMeasureLePred98 (some s) i (IsConvexMeasureLePred46 (m := m) k (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ)))
        (fun _ => rfl)

end ArtinDedekindLSeries.MatrixLinearNs28
