module
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasureZmodPrime178

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem zmod_of_nnreal_lem_23 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, AuxNs5949 n (a α)) (h1 : ∀ α, ∀ μ ∈ aux_decl_165 p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E)
    (hi : Indep E Z) :
    Cone.aux_decl_413 S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ aux_sym_9505 W Z =
      Cone.aux_decl_413 S n a E ⊞₂ aux_sym_9505 W Z := by
  classical
  obtain ⟨h_step_42058, hi'⟩ := hi.aux_sym_4519 hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := eq_of_nnreal_lem_301 (Cone.aux_lem_11819 S ha).eqv (Cone.of_nnreal_lem_357 S ha h1) h_step_42058 hi' fun d α => κ α d
  have h_step_40667 : ∀ α, AuxNs2909 fun ω => E ω α := fun α =>
    hE.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have h_step_14909 : Cone.aux_decl_413 S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.aux_decl_413 S n a E :=
    aux_eq_lem_11186 fun α _ => Cone.eq_of_zmod_lem_334 S (ha α) (u α) (h_step_40667 α)
  rw [h_step_14909, one_smul] at key
  exact key

end aux_sym_9833.Field
