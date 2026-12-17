module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

section Gen
variable {w : aux_sym_9833.AuxNs1686} {Γ Δ Θ aux_sym_2771 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype aux_sym_2771]

theorem of_nnreal_lem_107 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (nnreal_aux ρ φ y) δ := by
  have h1 := aux_lem_278 h (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Δ))
  have hn : aux_sym_7087 (add y (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Δ))) (nnreal_aux ρ φ y) 0 := by
    intro X _
    simp [add, nnreal_aux, aux_sym_256, AuxStruct302.auxDef_12680, aux_sym_3680]
  simpa using aux_lem_32163 h1 hn

theorem of_nnreal_lem_25 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → aux_sym_2771)
    (b : aux_sym_2771 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (nnreal_aux ρ φ ξ) (nnreal_aux ρ ψ y) δ := by
  have h1 := aux_lem_398 h (of_nnreal_lem_229 (w := w) hact ρ φ ψ b hb hφ)
  have hn : aux_sym_7087 (add ξ (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ))) (nnreal_aux ρ φ ξ) 0 := by
    intro X _
    simp [add, nnreal_aux, aux_sym_256, AuxStruct302.auxDef_12680, aux_sym_3680]
  have hn' : aux_sym_7087 (add y (nnreal_aux ρ ψ (aux_sym_256 : AuxStruct302 w Δ))) (nnreal_aux ρ ψ y) 0 := by
    intro X _
    simp [add, nnreal_aux, aux_sym_256, AuxStruct302.auxDef_12680, aux_sym_3680]
  simpa using aux_lem_32163 (aux_lem_9056 h1 hn) hn'

end Gen

section aux_decl_536
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)

def auxDef_2243 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def auxDef_2687 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def auxDef_8226 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end aux_decl_536

end aux_sym_10207.aux_sym_5838.AuxNs6233
