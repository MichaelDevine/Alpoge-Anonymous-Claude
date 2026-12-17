module
public import Proofs.Measure.MeasureZmodPrime193
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem aux_exists_lem_99 {Z : aux_sym_1797 → Γ} {E : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z) (hE : AuxNs2909 E) (h : auxDef_10189 E Z) :
    ∃ (m : ℕ) (Y : aux_sym_1797 → Fin m), Indep E Y ∧ auxDef_10189 (aux_sym_352 E Y) Z ∧ auxDef_10189 Z (aux_sym_352 E Y) := by
  classical
  have hs : Function.Surjective Z := AuxNs2909.surjective aux_sym_5944
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have h_step_42583 : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary aux_sym_1797)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary aux_sym_1797)⟩
  have h_step_23817 : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : aux_sym_297 (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have h_step_55675 : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [h_step_42583 ω]
    rw [h_step_55675, aux_eq_lem_2616 aux_sym_5944 (fun a => f a = d), aux_sym_10343.aux_sym_297] at h1
    rw [Fintype.card_subtype]
    have h_step_30608 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have h_step_52902 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff h_step_30608.ne' h_step_52902.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (h_step_23817 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : aux_sym_352 E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact h_step_42583 ω) rfl
    have hu : AuxNs2909 (aux_sym_352 E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact aux_sym_1069.aux_lem_17925 aux_sym_5944 Φ
    exact (aux_sym_3104.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [aux_sym_352, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [aux_sym_352, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← h_step_42583, ← h_step_42583]
    exact hω.1

end aux_sym_9833.Cone
