module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1454ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1928ConvexMeasureInj
public import Proofs.ConvexMeasure.ConvexMeasureNs2036ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1590ConvexMeasureBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1090SqrtSumEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem ConvexMeasureBasicNs.convex_measure_eq_lem_6298 {A : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 A :=
  MatrixLinearNs1134.comp h (matrix_linear_eq_lem_9628 (Γ := Γ) (Φ := Δ))

theorem ConvexMeasureBasicNs.convex_measure_eq_lem_7358 {A : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 X :=
  MatrixLinearNs1134.comp h (matrix_linear_eq_lem_9380 (Φ := Γ) (Γ := Δ))

theorem ConvexMeasureBasicNs.convex_measure_eq_of_bij_lem_10 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : towerBound → Γ}
    {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact MatrixLinearNs1134.comp h (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg))


theorem polynomial_rings_prop_lem_1776 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X h_log_hyp_334 => (h.2 A X h_log_hyp_334).trans hδ⟩

theorem convex_measure_prop_lem_472 {act : Γ → Δ → Γ} {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : MatrixLinearExpansionNs ξ val_fld_48 e) : Le act val_fld_48 y (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have hA := ConvexMeasureBasicNs.convex_measure_eq_lem_6298 h_log_hyp_334
  have hA' := ConvexMeasureBasicNs.convex_measure_eq_lem_6298 (ConvexMeasureBasicNs.convex_measure_eq_of_bij_lem_10 h.1 h_log_hyp_334)
  have h1 := convex_measure_eq_lem_7224 (val_fld_48.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := convex_measure_eq_lem_7224 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (val_fld_48.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X h_log_hyp_334
  calc _ ≤ dist (val_fld_48.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (val_fld_48.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (val_fld_48.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (val_fld_48.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem convex_measure_prop_lem_1752 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : MatrixLinearExpansionNs y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have hX := ConvexMeasureBasicNs.convex_measure_eq_lem_7358 h_log_hyp_334
  have e1 := hn X hX
  have h1 := convex_measure_eq_lem_7224 (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := convex_measure_eq_lem_7224 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X h_log_hyp_334
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem convex_measure_eq_lem_6596 {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : CoreArithmeticNs118 f) : Le (fun a d => act a (f d)) ξ (tensorLiouvilleDef_10 f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_log_hyp_334 => ?_⟩
  obtain ⟨hA, hX, hi⟩ := convex_measure_iff_lem_102.1 h_log_hyp_334
  have hX' : MatrixLinearNs1134 fun o => f (X o) := MatrixLinearNs1134.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : MatrixLinearNs1134 fun o => (A o, f (X o)) := convex_measure_iff_lem_102.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem convex_measure_eq_lem_4032 {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (tensorLiouvilleDef_10 e (convex_measure_eq_lem_4216 e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X h_log_hyp_334 => ?_⟩
  have hU : MatrixLinearNs1134 fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact MatrixLinearNs1134.comp h_log_hyp_334 (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem core_arithmetic_le_lem_86 {act : Γ → Δ → Γ} {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act val_fld_48 y' δ') : Le act (add ξ val_fld_48) (add y y') (δ + δ') := by
  exact ConvexMeasureNs1454.core_arithmetic_le_lem_86 h h'

theorem convex_measure_prop_lem_6 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : ConvexMeasureNs1988 w Δ) : Le act ξ (add y p) δ := by
  exact ConvexMeasureNs1454.convex_measure_prop_lem_6 h p

theorem convex_measure_eq_lem_1682 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (h.2 A X h_log_hyp_334) c.2

theorem convex_measure_prop_of_inj_bij_lem {Θ witt_fld : Type} [Fintype Θ] [Fintype witt_fld] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → witt_fld)
    (b : witt_fld → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)) (convex_measure_prop_lem_130 ρ ψ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ)) 0 := by
  exact ConvexMeasureNs1928.convex_measure_prop_of_inj_bij_lem hact ρ φ ψ b hb hφ

theorem combinatorics_graph_eq_lem_1052 {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X h_log_hyp_334 => ?_⟩
  have h1 := h.2 A X h_log_hyp_334
  have h2 := h'.2 (fun o => act (A o) (X o)) X (ConvexMeasureBasicNs.convex_measure_eq_of_bij_lem_10 h.1 h_log_hyp_334)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem convex_measure_prop_lem_1534 {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X h_log_hyp_334 => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (ConvexMeasureBasicNs.convex_measure_eq_of_bij_lem_10 hb' h_log_hyp_334)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem convex_measure_prop_lem_1688 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (card_prop_lem_8 θ ξ) (card_prop_lem_8 θ y) δ := by
  exact ConvexMeasureNs2036.convex_measure_prop_lem_1688 h θ

theorem convex_measure_prop_of_bij_lem_10 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {h_step_hyp_41042 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d) (hfst : ∀ p d, (act p d).1 = h_step_hyp_41042 p.1 d)
    {ξ : ConvexMeasureNs1988 w (Γ × Φ)} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le h_step_hyp_41042 (push ξ) y δ := by
  exact ConvexMeasureNs1590.convex_measure_prop_of_bij_lem_10 h₀ hfst h

theorem convex_measure_prop_lem_1648 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {h_step_hyp_41042 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = h_step_hyp_41042 a p.1) {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le h_step_hyp_41042 ξ (push y) δ := by
  exact ConvexMeasureNs1590.convex_measure_prop_lem_1648 hsnd h

theorem convex_measure_prop_of_bij_lem_14 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {h_step_hyp_41042 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d)
    (hfst : ∀ p r, (act p r).1 = h_step_hyp_41042 p.1 r.1) {ξ : ConvexMeasureNs1988 w (Γ × Φ)} {y : ConvexMeasureNs1988 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le h_step_hyp_41042 (push ξ) (push y) δ := by
  exact ConvexMeasureNs1590.convex_measure_prop_of_bij_lem_14 h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem sqrt_sum_eq_lem {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, ConvexMeasureNs1988 w (Γ α)} {G : ∀ α, ConvexMeasureNs1988 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact ConvexMeasureNs1090.sqrt_sum_eq_lem h

end Pi

end PolynomialRingsNs52

end ArtinDedekindLSeries
