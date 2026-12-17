import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal

namespace ValuationFinrankNs2

theorem of_nnreal_lem_8 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : aux_sym_10069 Ω ν e = 1 := by
  subst hr
  simp [aux_sym_10069]

theorem submodule_eq_zero_of_nnreal_lem_2 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [of_nnreal_lem_8 ν _ (finrank_bot Ω V), of_nnreal_lem_8 ν' _ (finrank_bot Ω V), sub_self]

theorem aux_sym_3899 (hN : valuationNnrealDef_6) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : AuxNs420 b ν W) (hW' : AuxNs420 b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 ν f W) (aux_sym_363 (W.map f))) + finrank Ω (W.map f) * aux_sym_6360 φ ≤
      aux_sym_6360 (aux_sym_10069 Ω ν' (aux_sym_363 (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).linear_map_nnreal_fld_2 ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ aux_decl_310 ν f W y := by
    intro y hy
    obtain ⟨v, aux_sym_6589, rfl, h_step_508⟩ := hex y hy
    rw [← h_step_508, inv_mul_le_iff₀ hφ]
    exact hle v aux_sym_6589
  have h := (hN Ω V' V' b).nnreal_fld (aux_decl_310 ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [submodule_eq_zero_of_nnreal_lem_2, finrank_bot, aux_eq_lem_503] at h
  simp only [drop] at h
  push_cast at h
  linarith

end ValuationFinrankNs2

open ValuationFinrankNs2 in
theorem aux_lem_32821 : auxDef_599 := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ h_step_22458 hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, h_step_30977⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, aux_sym_2720⟩ := submodule_lin_indep_eq_lem_5 (W.map f)
  have h_step_34433 : AuxNs1126 (fun b => aux_decl_310 (ν b) f W) (Submodule.span Ω (Set.range (aux_sym_363 (W.map f)))) := by
    rw [aux_sym_2720]; exact hμ
  have h_step_1818 : AuxNs1126 ν' (Submodule.span Ω (Set.range (aux_sym_363 (W.map f)))) := by
    rw [aux_sym_2720]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => aux_decl_310 (ν b) f W) _ _ h_step_34433 hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ h_step_1818 hi).1
  have h_step_38524 : AuxNs46 fun b : aux_sym_3292 L t => (finrank Ω (W.map f) : ℝ) * aux_sym_6360 (φ b) :=
    AuxNs46.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) h_step_22458 h_step_22458
  have hsum : AuxNs46 fun b : aux_sym_3292 L t =>
      aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 (ν b) f W) (aux_sym_363 (W.map f))) + (finrank Ω (W.map f) : ℝ) * aux_sym_6360 (φ b) :=
    AuxNs46.map₂ hML.both (fun x y => x + y) (by simp) h1 h_step_38524
  have hmono := hML.fld_1035.mono hML.both hsum h2 fun b =>
    aux_sym_3899 hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have aux_sym_1264 := hML.fld_1035.add _ _ h1 h_step_38524
  have aux_sym_4595 := hML.fld_1035.smul (finrank Ω (W.map f) : ℝ) _ h_step_22458
  rw [← h_step_30977]
  unfold aux_sym_2348
  have e1 : (aux_sym_181 fun b : aux_sym_3292 L t =>
      aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 (ν b) f W) (aux_sym_363 (W.map f))) + (finrank Ω (W.map f) : ℝ) * aux_sym_6360 (φ b)) =
      aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 (ν b) f W) (aux_sym_363 (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (φ b)) := by
    rw [← aux_sym_4595]
    exact aux_sym_1264
  linarith

end aux_sym_5167.AuxNs6291
