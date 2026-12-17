module
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Finset.FinsetEq13
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem aux_lem_26484 {Θ Λ : Type} {Y : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Λ} (h : auxDef_10189 Y Z) {u : w.A.M.F}
    (hu : aux_sym_34 Y u) : aux_sym_34 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem aux_lem_26397 (act : Γ → Δ → Γ) (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (AuxStruct302.aux_decl_151 fun _ : Fin κ => ξ)
      (AuxStruct302.aux_decl_151 fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have aux_sym_5270 : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have aux_sym_989 := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        aux_sym_989.1 (funext fun _ => hab)
      exact congrFun e aux_sym_5270
    · intro c
      obtain ⟨a, ha⟩ := aux_sym_989.2 (fun _ => c)
      exact ⟨a aux_sym_5270, congrFun ha aux_sym_5270⟩
  refine ⟨hb, fun A X h_step_34477 => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with h_step_36100
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [h_step_36100, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [h_step_36100, ha]⟩
  have h_step_43223 : AuxNs234 act' := aux_lem_18682 (Equiv.ofBijective act' hb')
  obtain ⟨h_step_41578⟩ : Nonempty aux_sym_1797 := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A h_step_41578, X h_step_41578)⟩
  obtain ⟨aux_sym_991, -, h_step_47734⟩ := aux_sym_9833.Cone.AuxNs3089.aux_eq_lem_13345 h_step_34477
  have hU : AuxNs2909 fun ω (k : Fin κ) => aux_sym_991 k ω := h_step_47734 (Fin κ) Fin.valEmbedding
  obtain ⟨h_step_22528, h_step_23585⟩ := (aux_iff_lem_1763 (E := fun k : Fin κ => aux_sym_991 k)).1 hU
  set f₁ : (aux_sym_1797 → Γ × Δ) → w.A.M.F := fun E => (AuxStruct302.box ξ y).Y E
  set f₂ : (aux_sym_1797 → Γ × Δ) → w.A.M.F := fun E => (AuxStruct302.box ξ y).Y (act' ∘ E)
  have h_step_33545 : Eqv f₁ := (AuxStruct302.box ξ y).eqv
  have h_step_26766 : Eqv f₂ := Eqv.comp (AuxStruct302.box ξ y).eqv h_step_43223
  have hconst : ∀ E : aux_sym_1797 → Γ × Δ, AuxNs2909 E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [dist_lem, dist_lem, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604, ← aux_sym_2604,
      Eqv.aux_sym_4277 h_step_33545 h_step_33545 h_step_34477 hE, Eqv.aux_sym_4277 h_step_26766 h_step_26766 h_step_34477 hE, Eqv.aux_sym_4277 h_step_33545 h_step_26766 h_step_34477 hE]
  have hfst : ∀ k : Fin κ, aux_sym_34 (aux_sym_991 k) (ξ.Y fun o => (aux_sym_991 k o).1) := fun k =>
    aux_lem_26484 (fun ω ω' e => by rw [e]) (ξ.fix _ (AuxNs2909.aux_decl_90 (h_step_22528 k)))
  have hsnd : ∀ k : Fin κ, aux_sym_34 (aux_sym_991 k) (y.Y fun o => (aux_sym_991 k o).2) := fun k =>
    aux_lem_26484 (fun ω ω' e => by rw [e]) (y.fix _ (AuxNs2909.snd (h_step_22528 k)))
  have hact : ∀ k : Fin κ, aux_sym_34 (aux_sym_991 k) (ξ.Y fun o => act (aux_sym_991 k o).1 (aux_sym_991 k o).2) := by
    intro k
    have hu : AuxNs2909 (act' ∘ aux_sym_991 k) := (h_step_22528 k).comp h_step_43223
    refine aux_lem_26484 (Y := fun o => act (aux_sym_991 k o).1 (aux_sym_991 k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (AuxNs2909.aux_decl_90 hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (aux_sym_991 k o).1) ∈ auxDef_11741 w.A (aux_sym_991 k) := fun k =>
    ⟨hfst k, ξ.mean _ (AuxNs2909.aux_decl_90 (h_step_22528 k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (aux_sym_991 k o).2) ∈ auxDef_11741 w.A (aux_sym_991 k) := fun k =>
    ⟨hsnd k, y.mean _ (AuxNs2909.snd (h_step_22528 k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (aux_sym_991 k o).1 (aux_sym_991 k o).2) ∈ auxDef_11741 w.A (aux_sym_991 k) := fun k =>
    ⟨hact k, ξ.mean _ (AuxNs2909.aux_decl_90 ((h_step_22528 k).comp h_step_43223))⟩
  have hu : ∀ k : Fin κ, f₁ (aux_sym_991 k) ∈ auxDef_11741 w.A (aux_sym_991 k) := fun k =>
    ⟨(AuxStruct302.box ξ y).fix _ (h_step_22528 k), (AuxStruct302.box ξ y).mean _ (h_step_22528 k)⟩
  have aux_sym_6589 : ∀ k : Fin κ, f₂ (aux_sym_991 k) ∈ auxDef_11741 w.A (aux_sym_991 k) := fun k =>
    ⟨aux_lem_26484 (Y := act' ∘ aux_sym_991 k) (fun ω ω' e => by simp only [Function.comp, e])
      ((AuxStruct302.box ξ y).fix _ ((h_step_22528 k).comp h_step_43223)), (AuxStruct302.box ξ y).mean _ ((h_step_22528 k).comp h_step_43223)⟩
  obtain ⟨-, hr1⟩ := aux_sym_9833.dist_finset_eq_lem_6 w.A h_step_23585 hx hx'
  obtain ⟨-, aux_sym_4352⟩ := aux_sym_9833.dist_finset_eq_lem_6 w.A h_step_23585 hx'' hx'
  obtain ⟨hd, -⟩ := aux_sym_9833.dist_finset_eq_lem_6 w.A h_step_23585 hu aux_sym_6589
  have h_step_35108 : AuxNs2909 fun o => ((fun k : Fin κ => (aux_sym_991 k o).1), (fun k : Fin κ => (aux_sym_991 k o).2)) :=
    hU.comp (aux_lem_18682 (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ h_step_35108
  have hP' : dist (aux_sym_4518 Finset.univ fun k : Fin κ => f₁ (aux_sym_991 k))
      (aux_sym_4518 Finset.univ fun k : Fin κ => f₂ (aux_sym_991 k)) ≤ δ := by
    have e1 : aux_sym_4518 Finset.univ (fun k : Fin κ => f₁ (aux_sym_991 k)) =
        aux_sym_4518 Finset.univ (fun k : Fin κ => ξ.Y fun o => (aux_sym_991 k o).1) ⊞₂
          aux_sym_4518 Finset.univ (fun k : Fin κ => y.Y fun o => (aux_sym_991 k o).2) := hr1.symm
    have e2 : aux_sym_4518 Finset.univ (fun k : Fin κ => f₂ (aux_sym_991 k)) =
        aux_sym_4518 Finset.univ (fun k : Fin κ => ξ.Y fun o => act (aux_sym_991 k o).1 (aux_sym_991 k o).2) ⊞₂
          aux_sym_4518 Finset.univ (fun k : Fin κ => y.Y fun o => (aux_sym_991 k o).2) := aux_sym_4352.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (aux_sym_4518 Finset.univ fun k : Fin κ => f₁ (aux_sym_991 k))
      (aux_sym_4518 Finset.univ fun k : Fin κ => f₂ (aux_sym_991 k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (aux_sym_991 k) (h_step_22528 k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_6035 : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have h_step_18868 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 h_step_18868
  have hD0 : 0 ≤ D := dist_nonneg
  have h_step_7688 : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) aux_sym_6035 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt h_step_18868.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact h_step_7688

end aux_sym_10207.aux_sym_142
