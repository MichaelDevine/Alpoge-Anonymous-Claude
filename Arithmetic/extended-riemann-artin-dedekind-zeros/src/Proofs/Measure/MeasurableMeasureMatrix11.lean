module
public import Proofs.Measure.MeasureZmodPrime105
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureMatrixRingHom4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5731
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}

omit [W.IsDense] in
private theorem of_nnreal_lem_431 {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p γ) := by
  have h_step_41930 : MeasurableSet (aux_decl_165 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (aux_lem_31020 (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator h_step_41930, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem aux_mem_lem_868 {𝒦 : Set W.M.F} (h : AuxNs938 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : aux_sym_4518 s u ∈ 𝒦 := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem mem_of_zmod_lem_12 {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : aux_sym_1797 → Γ}
    (hX : AuxNs2909 X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ γ α, aux_sym_5666 p γ → D.aux_sym_2265 γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, AuxNs3846 x ∧ aux_sym_34 X x := by
  have hU : AuxNs2909 fun ω => T (X ω) := aux_sym_1069.aux_lem_17925 hX T
  obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, aux_sym_10493, fun γ α hγ => h_step_44527 γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem aux_eq_lem_5656 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : aux_sym_8814 (-s) (aux_sym_8814 s y) = y := by
  unfold aux_sym_8814
  rw [Matrix.mulVec_mulVec, aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

private theorem aux_eq_lem_5719 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : aux_sym_8814 s (aux_sym_8814 (-s) y) = y := by
  simpa using aux_eq_lem_5656 (-s) y

private def auxDef_12074 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := aux_sym_8814 s y
  invFun y := aux_sym_8814 (-s) y
  left_inv y := aux_eq_lem_5656 s y
  right_inv y := aux_eq_lem_5719 s y

private def zmodDef_182 (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := aux_sym_8814 s (fun α => x (α, a.2)) a.1
  invFun x a := aux_sym_8814 (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (aux_eq_lem_5656 s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (aux_eq_lem_5719 s fun α => x (α, a.2)) a.1

theorem nnreal_lt_of_zmod_lem {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (w : AuxNs269) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (γ i)) → ∀ j < n, zmodNnrealFinsetDef_4 D γ (zmodDef_142 Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, AuxNs3846 x ∧ aux_sym_34 Z x := by
  have hG : AuxNs2909 fun ω (a : Fin (r + 1) × Fin n) => aux_sym_1611 p a.2 (Z ω a.1) :=
    aux_sym_4249.aux_sym_1256.aux_sym_8692 (E := fun α ω => Z ω α) aux_sym_5944
  have h_step_55675 : auxDef_10189 (fun ω (a : Fin (r + 1) × Fin n) => aux_sym_1611 p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show aux_sym_1611 p a.2 (Z ω a.1) = aux_sym_1611 p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix⟩ := mem_of_zmod_lem_12 (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, aux_sym_10493, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_step_55675⟩⟩
    exact aux_mem_lem_868 aux_sym_10493 _ _ fun i _ => h_step_44527 _ (i, ⟨j, hj⟩) (of_nnreal_lem_431 (hγ _))
  | some u =>
    obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix⟩ := mem_of_zmod_lem_12 (D := D) hG (zmodDef_182 r n (u : ZMod p))
    refine ⟨𝒦, aux_sym_10493, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_step_55675⟩⟩
    exact aux_mem_lem_868 aux_sym_10493 _ _ fun i _ => h_step_44527 _ (i, ⟨j, hj⟩) (of_nnreal_lem_431 (hγ _))

theorem of_zmod_nnreal_lem {e : aux_sym_1797 → Fin (r + 1) → ZMod p} (he : AuxNs2909 e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, aux_sym_5666 p (γ i)) (w : AuxNs269) : AuxNs3846 (zmodNnrealFinsetDef_4 D γ e w) ∧ aux_sym_34 e (zmodNnrealFinsetDef_4 D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix⟩ := mem_of_zmod_lem_12 (D := D) he (Equiv.refl _)
    exact hfix _ (aux_mem_lem_868 aux_sym_10493 _ _ fun i _ => h_step_44527 _ i (of_nnreal_lem_431 (hγ _)))
  | some u =>
    obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix⟩ := mem_of_zmod_lem_12 (D := D) he (auxDef_12074 r (u : ZMod p))
    exact hfix _ (aux_mem_lem_868 aux_sym_10493 _ _ fun i _ => h_step_44527 _ i (of_nnreal_lem_431 (hγ _)))

end aux_sym_10207.AuxNs829.AuxNs5731
