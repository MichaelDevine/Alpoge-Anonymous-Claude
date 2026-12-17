module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasureZmodPrime128
import Proofs.Measure.MeasurePrimeFilterLe12
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterNnreal14
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem eq_of_zmod_nnreal_lem_66 (S : aux_sym_10109 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) (ϱ : ℝ≥0) {G : aux_sym_1797 → σ → ZMod (p ^ n)}
    {T : aux_sym_1797 → Θ} (hG : AuxNs2909 G) (h_step_13020 : Indep G T) {y : W.M.F} (hy : aux_sym_34 T y) :
    (y ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n A G) ⊞₂ ϱ • aux_sym_9505 W T = y ⊞₂ (aux_sym_9833.Cone.aux_decl_413 S n A G ⊞₂ ϱ • aux_sym_9505 W T) := by
  set c : aux_sym_1797 → Unit := fun _ => () with hc
  have h_step_26200 : Loc T := h_step_13020.2.1
  have h_step_46500 : Loc (aux_sym_352 G T) := Loc.aux_sym_352 h_step_13020.1 h_step_26200
  have h_step_8194 : Indep c (aux_sym_352 G T) := (AuxNs325.aux_lem_29309 h_step_46500).symm
  have h_step_14040 : Indep c T := (AuxNs325.aux_lem_29309 h_step_26200).symm
  have h_step_54333 : Indep G (aux_sym_352 c T) := (Indep.aux_lem_58 h_step_8194 h_step_13020).2
  have hm := (aux_sym_9833.Cone.aux_lem_11819 S hA).aux_sym_3123 G hG
  have hmf : aux_sym_34 G (aux_sym_9833.Cone.aux_decl_413 S n A G) := aux_sym_9833.Cone.aux_lem_11205 S hA hG
  have h0 : AuxNs3846 (0 : W.M.F) := aux_sym_7945.aux_sym_610
  have h_step_28244 : aux_sym_34 c (0 : W.M.F) := fun g _ => aux_sym_9332 g
  have hF : aux_sym_34 T (ϱ • aux_sym_9505 W T) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 h_step_26200) ϱ
  have e1 := AuxNs4126.aux_eq_lem_4762 h_step_54333 h_step_14040 hm hmf h0 h_step_28244 hy hF
  have e2 := AuxNs4126.aux_eq_lem_4762 h_step_8194 h_step_13020 h0 h_step_28244 hm hmf hy hF
  simp only [aux_sym_4274, aux_sym_3680] at e1 e2
  rw [aux_sym_7494 y, ← e1, e2]

theorem zmod_of_nnreal_lem_18 (S : aux_sym_10109 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) {ϱ : ℝ≥0} (h_step_2350 : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ ϱ)
    {F : aux_sym_1797 → σ → ZMod (p ^ n)} {T : aux_sym_1797 → Θ} (hU : AuxNs2909 (aux_sym_352 F T)) {y : W.M.F} (hy : aux_sym_34 T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • aux_sym_9505 W T =
      (y ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n A F) ⊞₂ ϱ • aux_sym_9505 W T := by
  classical
  obtain ⟨h_step_33499, -, h_step_33908⟩ := aux_sym_3104.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨h_step_33284, h_step_43563⟩ := h_step_33908.aux_sym_4519 h_step_33499 e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at h_step_33284 h_step_43563
  have hshift : aux_sym_9833.Cone.aux_decl_413 S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • aux_sym_9505 W T =
      aux_sym_9833.Cone.aux_decl_413 S n A F ⊞₂ ϱ • aux_sym_9505 W T := by
    obtain ⟨h_step_42058, hi'⟩ := h_step_33908.aux_sym_4519 h_step_33499 fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := eq_of_nnreal_lem_301 (aux_sym_9833.Cone.aux_lem_11819 S hA).eqv (aux_sym_9833.Cone.of_nnreal_lem_357 S hA h_step_2350) h_step_42058 hi'
      fun d α => φ α d
    have h_step_40667 : ∀ α, AuxNs2909 fun ω => F ω α := fun α =>
      h_step_33499.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have h_step_14909 : aux_sym_9833.Cone.aux_decl_413 S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        aux_sym_9833.Cone.aux_decl_413 S n A F :=
      aux_eq_lem_11186 fun α _ => aux_sym_9833.Cone.eq_of_zmod_lem_334 S (hA α) (u α) (h_step_40667 α)
    rw [h_step_14909] at key
    exact key
  rw [eq_of_zmod_nnreal_lem_66 S hA ϱ h_step_33284 h_step_43563 hy, eq_of_zmod_nnreal_lem_66 S hA ϱ h_step_33499 h_step_33908 hy, hshift]

end aux_sym_10207.AuxNs214
