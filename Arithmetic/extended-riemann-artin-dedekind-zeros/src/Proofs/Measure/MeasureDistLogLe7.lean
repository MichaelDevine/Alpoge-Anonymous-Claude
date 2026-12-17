module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Metric.DistLogNnrealLe17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureDistNs24

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_le_of_log_finset_lem_3 {Γ Δ Θ aux_sym_2771 Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → aux_sym_2771) (V : Γ → Δ → Ω)
    (b : aux_sym_2771 → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (h_step_36316 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (h_step_13602 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ h_step_36316).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ) (h_step_34477 : AuxNs2909 fun o => (A o, X o)) :
    dist (aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (A o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => ψ (X o)))
      (aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (act (A o) (X o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => ψ (X o))) ≤
      2 * aux_sym_406 τ h := by
  classical
  have h_step_37853 : aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_sym_4249.aux_sym_1256.aux_sym_352 A X) := h_step_34477
  have hL : aux_sym_4249.aux_sym_1256.Loc fun o => (A o, X o) := h_step_34477.1
  have h_step_335 : aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => act (A o) (X o)) X) :=
    aux_sym_4249.aux_sym_1256.AuxNs2909.aux_sym_4519 h_step_37853 fun d => Equiv.ofBijective _ (hact d)
  have hI1 : aux_sym_4249.aux_sym_1256.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 h_step_37853).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : aux_sym_4249.aux_sym_1256.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 h_step_335).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (aux_sym_4249.aux_sym_1256.aux_sym_9780 (W := w.A.toAuxStruct53) hI1).1,
    ← (aux_sym_4249.aux_sym_1256.aux_sym_9780 (W := w.A.toAuxStruct53) hI2).1]
  have h_step_10613 : aux_sym_4249.aux_sym_1256.Loc (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have h_step_38632 : aux_sym_4249.aux_sym_1256.Loc
      (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : aux_sym_4249.aux_sym_1256.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (aux_sym_4249.aux_sym_1256.aux_sym_297 fun o => V (A o) (X o) ≠ h_step_36316) ≤ τ := by
    have e := aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_lem_7618 h_step_37853 (fun p : Γ × Δ => V p.1 p.2 ≠ h_step_36316)
    rw [show (aux_sym_4249.aux_sym_1256.aux_sym_297 fun o => V (A o) (X o) ≠ h_step_36316) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) h_step_13602 ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have aux_sym_5336 := aux_sym_9833.le_of_log_finset_lem hLU h_step_38632 (fun _ => h_step_36316) t (fun o => ht _ _) h_step_13602 hπ hh
  have aux_sym_5555 := aux_sym_9833.le_of_log_finset_lem hLU h_step_10613 (fun _ => h_step_36316) t (fun o => ht _ _) h_step_13602 hπ hh
  have m1 := aux_sym_4249.aux_sym_1256.aux_le_lem_9674 (aux_sym_4249.aux_sym_1256.Loc.aux_sym_352 hLU h_step_38632)
    (Z' := aux_sym_4249.aux_sym_1256.aux_sym_352 (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o)))
      (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [aux_sym_4249.aux_sym_1256.aux_sym_352, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have aux_sym_1112 := aux_sym_4249.aux_sym_1256.aux_le_lem_9674 (aux_sym_4249.aux_sym_1256.Loc.aux_sym_352 hLU h_step_10613)
    (Z' := aux_sym_4249.aux_sym_1256.aux_sym_352 (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o)))
      (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [aux_sym_4249.aux_sym_1256.aux_sym_352, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ h := Real.sqrt_nonneg _
  have e1 : √(aux_sym_4249.aux_sym_1256.H (aux_sym_4249.aux_sym_1256.aux_sym_352
        (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o)))
        (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      aux_sym_4249.aux_sym_1256.H (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      aux_sym_406 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq aux_sym_6142)
  have e2 : √(aux_sym_4249.aux_sym_1256.H (aux_sym_4249.aux_sym_1256.aux_sym_352
        (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o)))
        (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      aux_sym_4249.aux_sym_1256.H (aux_sym_4249.aux_sym_1256.aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      aux_sym_406 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq aux_sym_6142)
  have hd := aux_sym_4249.aux_sym_1256.dist_le_lem_249 (W := w.A.toAuxStruct53) h_step_10613 h_step_38632
  linarith

end aux_sym_10207.AuxNs77.MeasureDistNs24
