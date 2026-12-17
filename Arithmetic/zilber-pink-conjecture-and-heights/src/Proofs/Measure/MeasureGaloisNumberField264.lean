module
public import Proofs.Measure.MeasureGaloisNumberField342

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.AuxNs1308
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

variable {c₂ cF : ℕ} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {aux_sym_998 : ℝ}
  {aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem aux_lem_17494 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (hK : K.algHomNnrealDef_10 aux_sym_4014 a) (hX : AuxNs2909 fun o γ => X γ o)
    (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) {o : ℝ} (Λ : w.AuxStruct302 sc ν aux_sym_4014 a o) (X' : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 x)) (hX' : AuxNs2909 X') :
    w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim (w.algHomDef_175 1 X') fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ))
      (Λ.aux_sym_283 (Function.update X x X')) := by
  have hω : w.AuxStruct101 sc.ω := K.aux_sym_7415.2.2.1.aux_sym_1790
  obtain ⟨-, -, -, -, -, h_step_7080, h_step_40779, h_step_49188⟩ := h_step_49945
  have hXm : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.mp hX).1
  have hU : ∀ γ, AuxNs2909 (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_sym_89 w hω (aux_sym_6703 x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.aux_lem_22392 hU)
  simp only [Equiv.symm_symm] at h2
  have ha : aux_sym_7877.a = fun i => a (aux_sym_6703 x y hxy i.1, i.2) := funext h_step_49188
  have hV : (fun α : Option (aux_sym_1782 x y ⊕ Unit) => α.elim (w.algHomDef_175 1 X') fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) =
      fun β => w.algHomDef_175 1 (Function.update X x X' (aux_sym_6703 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [aux_sym_6703]
    · simp [aux_sym_6703, h_step_40779, Function.update_of_ne γ.2.1]
    · cases u; simp [aux_sym_6703, h_step_7080, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem of_alg_hom_nnreal_lem_26 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (hK : K.algHomNnrealDef_10 aux_sym_4014 a) (hX : AuxNs2909 fun o γ => X γ o)
    (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.AuxStruct302 sc ν aux_sym_4014 a' o') :
    w.AuxNs6522 sc (aux_sym_7877.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) aux_sym_7877.V (Λ'.aux_sym_283 X) := by
  have hω : w.AuxStruct101 sc.ω := K.aux_sym_7415.2.2.1.aux_sym_1790
  obtain ⟨-, -, h_step_38412, -, -, h_step_7080, h_step_40779, h_step_49188⟩ := h_step_49945
  have hXm : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.mp hX).1
  have hs : ∀ i, AuxNs5949 sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_sym_89 w hω (aux_sym_6703 x y hxy).symm hs (Λ'.aux_lem_22392 hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : aux_sym_7877.V = fun β => w.algHomDef_175 1 (X (aux_sym_6703 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [AuxNs4655.V, aux_sym_6703, h_step_38412]
    · simp [AuxNs4655.V, aux_sym_6703, h_step_40779]
    · cases u; simp [AuxNs4655.V, aux_sym_6703, h_step_7080]
  have hinj : Function.Injective
      (fun j : Option (aux_sym_1782 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (aux_sym_6703 x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((aux_sym_6703 x y hxy).injective h.1) h.2
  have ha : aux_sym_7877.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (aux_sym_6703 x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have h_step_12413 := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at h_step_12413
    simp only [Function.comp_apply, h_step_49188]
    rw [h_step_12413]
    rfl
  rw [ha, hV]
  exact h2

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.AuxNs1308
