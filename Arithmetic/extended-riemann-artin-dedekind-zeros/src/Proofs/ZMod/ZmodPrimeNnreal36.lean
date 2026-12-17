module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.ZMod.Zmod2

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_10207.AuxNs205.ZmodPrimeNs
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_9833

def aux_sym_288 {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : aux_sym_1797 → κ × T → ZMod m) : aux_sym_1797 → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def zmodFinsetDef_6 {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : aux_sym_1797 → κ × T → ZMod m) : aux_sym_1797 → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem zmod_bijective_lem_8 {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem eq_of_zmod_nnreal_lem_73 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : aux_sym_1797 → κ × T → ZMod (p ^ n)} (hX : AuxNs2909 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, AuxNs5949 n (A α)) (hle : ∀ i τ m, ∀ μ ∈ aux_decl_165 p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    AuxNs2909 (zmodFinsetDef_6 k s X) ∧ aux_sym_9833.Cone.aux_decl_413 S n A (zmodFinsetDef_6 k s X) = aux_sym_9833.Cone.aux_decl_413 S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : zmodFinsetDef_6 k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [zmodFinsetDef_6]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s h_step_42465 ih =>
    have h_step_1779 : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have h_step_39214 : ((k, α.2) : κ × T) ≠ α := fun h => h_step_1779 (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have h_step_28212 : zmodFinsetDef_6 k (insert α s) X = fun ω => Function.update (zmodFinsetDef_6 k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * zmodFinsetDef_6 k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * zmodFinsetDef_6 k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [zmodFinsetDef_6, h_step_42465, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [zmodFinsetDef_6, Finset.mem_insert, hβ]
    have hcomp : zmodFinsetDef_6 k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ zmodFinsetDef_6 k s X := by
      rw [h_step_28212]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact aux_sym_9833.Field.AuxNs4913.aux_lem_15097 hU (zmod_bijective_lem_8 h_step_39214)
    · rw [h_step_28212, aux_sym_9833.Cone.zmod_lem_109 S hA h_step_39214.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem eq_of_zmod_nnreal_lem_87 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : aux_sym_1797 → κ × T → ZMod (p ^ n)} (hX : AuxNs2909 X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, AuxNs5949 n (A α)) (hle : ∀ i τ m, ∀ μ ∈ aux_decl_165 p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    AuxNs2909 (aux_sym_288 k X) ∧ aux_sym_9833.Cone.aux_decl_413 S n A (aux_sym_288 k X) = aux_sym_9833.Cone.aux_decl_413 S n A X := by
  have h : aux_sym_288 k X = zmodFinsetDef_6 k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [aux_sym_288, zmodFinsetDef_6, hα]
  rw [h]
  exact eq_of_zmod_nnreal_lem_73 S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end aux_sym_10207.AuxNs205.ZmodPrimeNs
