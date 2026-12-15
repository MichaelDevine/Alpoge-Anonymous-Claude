module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_le_lem_3672 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P, h_step_hyp_36616⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hle := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem artin_galois_le_lem_1086 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ γ : ArtinGaloisStruct538 κ Ps sc.n, absDef_88 (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := hH.exp_eventually_lem_18.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_step_hyp_55652
  have h_le_hyp_6890 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have h_mem_hyp_3552 : 1 < g.β * sc.T := by linarith
  have hx : 1 < artinGaloisDef_1158 g sc.T := one_lt_pow₀ h_mem_hyp_3552 (by norm_num)
  have hP2 : 2 ≤ artinGaloisDef_310 p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have h_step_hyp_50318 : ((artinGaloisDef_310 p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.IsDisjointAbsPrimeEventuallyPred p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((artinGaloisDef_310 p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ artinGaloisDef_310 p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨h_mem_hyp_1066, h_step_hyp_32088, -⟩ := core_arithmetic_le_lem_6390 hP2 hx
  have h_norm_hyp_6 : (1 : ℝ) ≤ (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) : ℝ) := by linarith
  have h_le_hyp_14500 : (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ artinGaloisDef_1158 g sc.T := by linarith
    have h5 : ((artinGaloisDef_310 p : ℕ) : ℝ) * artinGaloisDef_1158 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (h_step_hyp_50318.trans h_le_hyp_6890) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold coreArithmeticDef_696; push_cast; ring
      rw [e1]
      have s1 : (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ h_norm_hyp_6 (by omega)
      have s2 : (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) h_le_hyp_14500 _
      have witt_subspace_eq_lem_2272 : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ h_mem_hyp_3552.le (by nlinarith)
      have witt_subspace_eq_lem_3180 : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (core_arithmetic_le_lem_3672 sc))
      exact s1.trans (s2.trans (witt_subspace_eq_lem_2272.trans (witt_subspace_eq_lem_3180.trans (hH.side α))))
    exact_mod_cast hR
  exact (core_arithmetic_le_lem_2094 hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem artin_galois_prop_lem_200 (w : CombinatoricsGraphNs232 L) (g : CoreArithmeticNs2422) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (CoreArithmeticNs226 L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : ArtinGaloisStruct538 κ Ps n, NeZero (absDef_88 (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α)
    (h_step_hyp_5732 : MatrixLinearNs1134 (fun o α => (X α o, V α o))) :
    ∃ (witt_fld : Type) (_ : Fintype witt_fld) (_ : DecidableEq witt_fld) (Z : towerBound → witt_fld)
      (prop_fld_274 : ∀ γ : ArtinGaloisStruct538 κ Ps n, towerBound → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q γ)),
      MatrixLinearNs1134 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, prop_fld_274 (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : witt_fld → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q (Sum.inr x)), ∀ o, prop_fld_274 (Sum.inr x) o = f (Z o)) ∧
      MatrixLinearNs1134 (fun o => ((fun γ => prop_fld_274 γ o), (fun α => V α o))) := by
  haveI coeff_ne_zero_of_val_lem : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82, hind⟩ :=
    sum_eq_zero_of_submodule_card_lem (∀ x : Ps × κ × Fin (2 * n + 1), convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q (Sum.inr x))) h_step_hyp_5732.1
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => (X α o, V α o)) Z) := convex_measure_iff_lem_102.mpr ⟨h_step_hyp_5732, IsConvexMeasureExistsPred82, hind.symm⟩
  let prop_fld_274 : ∀ γ : ArtinGaloisStruct538 κ Ps n, towerBound → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => towerBound → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, convexMeasureDef_696 w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : ArtinGaloisStruct538 κ Ps n, convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, prop_fld_274, h_step_hyp_18170, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 e
  have h_eq_hyp_9734 : (fun o => ((fun γ => prop_fld_274 γ o), (fun α => V α o))) =
      fun o => e (mvpoly_poly_eq_lem_28 (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [h_eq_hyp_9734]
  convert hu using 1

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
