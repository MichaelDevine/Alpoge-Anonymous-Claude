module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal10
public import Proofs.Measure.MeasureNnreal9
public import Proofs.Measure.MeasureDistNnreal7
public import Proofs.Measure.MeasureDistNnreal5
public import Proofs.Measure.MeasureDistSqrt3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem MeasureDistNs9.aux_sym_9113 {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 A :=
  AuxNs2909.comp h (aux_lem_22755 (Γ := Γ) (Φ := Δ))

theorem MeasureDistNs9.aux_sym_10511 {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 X :=
  AuxNs2909.comp h (aux_lem_22134 (Φ := Γ) (Γ := Δ))

theorem MeasureDistNs9.aux_lem_23373 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : aux_sym_1797 → Γ}
    {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 fun o => (act (A o) (X o), X o) := by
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
  exact AuxNs2909.comp h (aux_lem_18682 (Equiv.ofBijective _ hg))


theorem aux_lem_29511 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X h_step_34477 => (h.2 A X h_step_34477).trans hδ⟩

theorem aux_lem_9056 {act : Γ → Δ → Γ} {ξ aux_sym_444 : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : aux_sym_7087 ξ aux_sym_444 e) : Le act aux_sym_444 y (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have hA := MeasureDistNs9.aux_sym_9113 h_step_34477
  have hA' := MeasureDistNs9.aux_sym_9113 (MeasureDistNs9.aux_lem_23373 h.1 h_step_34477)
  have h1 := dist_lem_19 (aux_sym_444.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := dist_lem_19 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (aux_sym_444.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X h_step_34477
  calc _ ≤ dist (aux_sym_444.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (aux_sym_444.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (aux_sym_444.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (aux_sym_444.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem aux_lem_32163 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : aux_sym_7087 y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have hX := MeasureDistNs9.aux_sym_10511 h_step_34477
  have e1 := hn X hX
  have h1 := dist_lem_19 (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := dist_lem_19 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X h_step_34477
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem aux_lem_28672 {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : AuxNs234 f) : Le (fun a d => act a (f d)) ξ (aux_sym_254 f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_step_34477 => ?_⟩
  obtain ⟨hA, hX, hi⟩ := aux_sym_3104.1 h_step_34477
  have hX' : AuxNs2909 fun o => f (X o) := AuxNs2909.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : AuxNs2909 fun o => (A o, f (X o)) := aux_sym_3104.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem aux_lem_17874 {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (aux_sym_254 e (aux_lem_18682 e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X h_step_34477 => ?_⟩
  have hU : AuxNs2909 fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact AuxNs2909.comp h_step_34477 (aux_lem_18682 (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem aux_lem_398 {act : Γ → Δ → Γ} {ξ aux_sym_444 : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act aux_sym_444 y' δ') : Le act (add ξ aux_sym_444) (add y y') (δ + δ') := by
  exact MeasureDistNs22.aux_lem_398 h h'

theorem aux_lem_278 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : AuxStruct302 w Δ) : Le act ξ (add y p) δ := by
  exact MeasureDistNs22.aux_lem_278 h p

theorem aux_lem_6993 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← aux_sym_7451, ← aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (h.2 A X h_step_34477) c.2

theorem of_nnreal_lem_229 {Θ aux_sym_2771 : Type} [Fintype Θ] [Fintype aux_sym_2771] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → aux_sym_2771)
    (b : aux_sym_2771 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ)) (nnreal_aux ρ ψ (aux_sym_256 : AuxStruct302 w Δ)) 0 := by
  exact MeasureNnrealNs3.of_nnreal_lem_229 hact ρ φ ψ b hb hφ

theorem aux_lem_6171 {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X h_step_34477 => ?_⟩
  have h1 := h.2 A X h_step_34477
  have h2 := h'.2 (fun o => act (A o) (X o)) X (MeasureDistNs9.aux_lem_23373 h.1 h_step_34477)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem aux_lem_28291 {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X h_step_34477 => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (MeasureDistNs9.aux_lem_23373 hb' h_step_34477)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem of_nnreal_lem_453 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (aux_sym_1960 θ ξ) (aux_sym_1960 θ y) δ := by
  exact MeasureDistNs26.of_nnreal_lem_453 h θ

theorem aux_lem_14883 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {h_step_36240 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d) (hfst : ∀ p d, (act p d).1 = h_step_36240 p.1 d)
    {ξ : AuxStruct302 w (Γ × Φ)} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le h_step_36240 (push ξ) y δ := by
  exact MeasureDistNs23.aux_lem_14883 h₀ hfst h

theorem aux_lem_29895 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {h_step_36240 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = h_step_36240 a p.1) {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le h_step_36240 ξ (push y) δ := by
  exact MeasureDistNs23.aux_lem_29895 hsnd h

theorem aux_lem_15562 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {h_step_36240 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d)
    (hfst : ∀ p r, (act p r).1 = h_step_36240 p.1 r.1) {ξ : AuxStruct302 w (Γ × Φ)} {y : AuxStruct302 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le h_step_36240 (push ξ) (push y) δ := by
  exact MeasureDistNs23.aux_lem_15562 h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem sqrt_sum_lem_2 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, AuxStruct302 w (Γ α)} {G : ∀ α, AuxStruct302 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact MeasureDistNs16.sqrt_sum_lem_2 h

end Pi

end AuxNs207

end aux_sym_10207
