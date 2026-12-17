module

public import Proofs.General.Nnreal42
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.ZMod.ZmodPrimeNnrealEq12
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem zmod_dist_le_of_nnreal_lem_13 (S : aux_sym_10109 D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ ϱ) {B : aux_sym_788} {G : aux_sym_1797 → Γ} (hG : B.Is G) {G' : aux_sym_1797 → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (aux_sym_9505 W G) (aux_sym_9505 W G') ≤ η₁) {F : aux_sym_1797 → σ → ZMod (p ^ n)} (hU : AuxNs2909 (aux_sym_352 F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, aux_sym_34 G' y₁ ∧ dist y y₁ ≤ η₃) (h_step_17361 : ∃ y₀ : W.M.F, B.aux_sym_7508 y₀ ∧ dist y y₀ ≤ η₂)
    (h_step_43326 : ∃ z₀ : W.M.F, B.aux_sym_10349 W z₀ ∧ dist (aux_sym_9833.Cone.aux_decl_413 S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (aux_sym_314 W B ϱ (y ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, h_step_26007⟩ := hy
  obtain ⟨y₀, hy₀, h_step_53926⟩ := h_step_17361
  obtain ⟨z₀, hz₀, h_step_31072⟩ := h_step_43326
  have h_step_28251 := zmod_of_nnreal_lem_18 S hA h_step_2350 hU hy₁ u φ
  generalize aux_sym_9833.Cone.aux_decl_413 S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at h_step_28251 ⊢
  generalize aux_sym_9833.Cone.aux_decl_413 S n A F = m at h_step_28251 h_step_31072 ⊢
  have ho := (aux_sym_788.aux_sym_2786 (W := W) B).smul ϱ
  have h_step_36715 : aux_sym_314 W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.aux_eq_lem_8972 (ho.aux_lem_29127 ((aux_sym_788.aux_sym_2786 B).of_nnreal_lem_149 (aux_sym_788.aux_lem_21342 hy₀) ϱ)
      ((aux_sym_788.aux_sym_2786 B).of_nnreal_lem_149 (aux_sym_788.aux_lem_1993 hz₀) ϱ))
  have h_step_13266 : ∀ a b : W.M.F, dist (aux_sym_314 W B ϱ a) (aux_sym_314 W B ϱ b) ≤ dist a b := fun a b => by
    unfold aux_sym_314
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = aux_sym_9505 W G := hG.top
  have hswap : dist (ϱ • aux_sym_9505 W G) (ϱ • aux_sym_9505 W G') ≤ ϱ * η₁ := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (aux_sym_314 W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • aux_sym_9505 W G') ⊞₂ ϱ • B.aux_sym_191 W) ≤ η₃ + ϱ * η₁ := by
    rw [← h_step_28251]
    unfold aux_sym_314
    rw [htop]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add ?_ hswap)
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_26007
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • aux_sym_9505 W G') ⊞₂ ϱ • B.aux_sym_191 W) (aux_sym_314 W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold aux_sym_314
    rw [htop]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h_step_26007
  have d3 : dist (aux_sym_314 W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (aux_sym_10020.dist_lem_19 _ _ _ _).trans (by linarith)
    calc dist (aux_sym_314 W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (aux_sym_314 W B ϱ (y ⊞₂ m)) (aux_sym_314 W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [h_step_36715]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((h_step_13266 _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (aux_sym_314 W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • aux_sym_9505 W G') ⊞₂ ϱ • B.aux_sym_191 W)
    (aux_sym_314 W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end aux_sym_10207.AuxNs214
