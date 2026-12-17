module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.LinearMap.LinearMapZmodPrimeEq3
public import Proofs.Submodule.SubmoduleLinearMapIdealEq2
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureSubmodulePrime2
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

private theorem aux_eq_lem_8734 (c s : AuxNs265 p) (v : AuxNs5926 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem aux_lem_20470 {a : ℕ} (ha : a ≠ 0) {N : aux_sym_10453 p m} (hN : N.FG) (h : N ≤ aux_sym_251 (aux_sym_253 0)) :
    (X.aux_sym_1545 a).AuxNs5301 (X.ζ N) := by
  have aux_sym_5556 := SubmoduleLinearMapNs7.finsupp_lem_19 (N := N) (N' := ⊥) (a := a)
    (h.trans (SubmoduleLinearMapNs7.aux_le_lem_1322 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at aux_sym_5556
  exact X.aux_lem_28082 (.inl hN) aux_sym_5556

private theorem aux_lem_16434 {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (aux_sym_7932 p)ˣ) {y : Ω.F} (hy : X.Over {N | AuxNs6004 1 0 N} y) :
    X.Over {N | AuxNs6004 1 0 N} (auxDef_4375 ((X.aux_sym_1545 a).tor p D r) • y) := by
  refine AuxNs2134.Over.aux_sym_303 ?_ hy
  rw [AuxNs5727.aux_eq_lem_13575]
  refine AuxNs2134.AuxNs5588.aux_sym_262 ?_ ?_ _
  · rw [X.aux_eq_lem_13061]
    exact AuxNs2134.Over.zeta (SubmoduleLinearMapNs7.aux_lem_14172 ha).1
  · rw [X.aux_eq_lem_3632]
    exact AuxNs2134.Over.zeta (SubmoduleLinearMapNs7.aux_lem_14172 ha).2

theorem aux_lem_26317 : wittPrimeDef_6 := by
  intro lim cancel h_step_6794 p _ m Ω κ X O a t v j y ha aux_sym_10642 hj ⟨hy, aux_sym_3024⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_step_51599 : ∀ D, auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j)) =
      X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j)) := fun D =>
    AuxNs2871.aux_eq_lem_352 (aux_lem_20470 ha (aux_lem_21026 _ _) (SubmoduleLinearMapNs7.aux_le_lem_8723 _ _)) D _
  have aux_sym_6963 : ∀ D, auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • X.ζ (aux_sym_251 (aux_sym_253 0)) = X.ζ (aux_sym_251 (aux_sym_253 0)) := fun D =>
    AuxNs2871.aux_eq_lem_352 (aux_lem_20470 ha (Submodule.fg_span_singleton _) le_rfl) D _
  have aux_sym_864 : ∀ D, (auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0)) =
      auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0)) := by
    intro D
    calc _ = auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) •
          ((y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))) := by
          rw [AuxNs723.aux_sym_7451, AuxNs723.aux_sym_7451, h_step_51599, aux_sym_6963]
      _ = _ := by rw [aux_sym_3024, AuxNs723.aux_sym_7451, aux_sym_6963]
  have h0 : ((p : AuxNs265 p) ^ (m + 1 - j) • v) 0 = 0 := by simp [aux_sym_10642]
  obtain ⟨c, hc⟩ := O.aux_sym_2624 a t _ ha h0
  rw [aux_eq_lem_8734] at hc
  have aux_sym_8479 : ∀ᶠ D in atTop, aux_sym_7087 ((auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂
      X.ζ (aux_sym_251 (aux_sym_253 0))) (O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a)) ⊞₂
      X.ζ (aux_sym_251 (aux_sym_253 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [aux_sym_864]
    refine (hD.box (aux_sym_7087.aux_sym_169 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_step_19176⟩ := eventually_atTop.1 aux_sym_8479
  have aux_sym_3169 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, aux_sym_7087 (auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y)
      (auxDef_4375 ((X.aux_sym_1545 a).tor p D' (auxDef_10369 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (aux_lem_16434 ha D _ hy) (aux_lem_16434 ha D' _ hy) ?_
    refine ((h_step_19176 D hD).trans (h_step_19176 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 aux_sym_3169
  refine ⟨y', ⟨h_step_6794 p m Ω κ X _ _ y' (fun D => aux_lem_16434 ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, aux_sym_8479⟩
  simpa using (hD.box (aux_sym_7087.aux_sym_169 (X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) le_rfl)).box (aux_sym_7087.aux_sym_169 (X.ζ (aux_sym_251 (aux_sym_253 0))) le_rfl)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
