module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.MeasureDistNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs259

theorem dist_sum_le_of_finset_lem_10 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem aux_lem_9926 {w : AuxNs1686} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → AuxStruct302 w Γ} {S Λ e : ℝ}
    (h : ∀ l, AuxNs462 (F l) S Λ e) : AuxNs462 (AuxStruct302.aux_decl_151 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  have h_step_9377 : ∀ l, AuxNs2909 fun o => X o l := fun l =>
    ((aux_iff_lem_1763 (E := fun l o => X o l)).mp hX).1 l
  have h_step_45558 : ∀ l, AuxNs2909 fun o => X' o l := fun l =>
    ((aux_iff_lem_1763 (E := fun l o => X' o l)).mp hX').1 l
  have h_step_27202 : ∀ l, aux_sym_297 (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * aux_sym_406 τ S :=
    fun l => h l _ _ (h_step_9377 l) (h_step_45558 l) τ h_step_31128 hτ1 (h_step_27202 l)
  show dist (AuxStruct302.auxDef_6884 F X) (AuxStruct302.auxDef_6884 F X') ≤ N * e + N * Λ * aux_sym_406 τ S
  unfold AuxStruct302.auxDef_6884
  refine (dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * aux_sym_406 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * aux_sym_406 τ S := by simp; ring

theorem sqrt_card_of_log_lem_7 {w : AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    AuxNs462 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card σ) with hE
  have h_step_4308 : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : AuxNs462 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) S 8 E :=
    aux_sym_7357.card_of_log_nnreal_lem_13 (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have aux_sym_10077 : ∀ l : Fin (r + 1),
      AuxNs462 (AuxStruct302.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine aux_lem_4921 (of_nnreal_lem_76 _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc h_step_4308
  have hpi := aux_lem_9926 aux_sym_10077
  have aux_sym_8282 := aux_lem_29905 (AuxNs207.aux_lem_18682 (zmodDef_82 σ r Q)) hpi
  refine aux_lem_4921 aux_sym_8282 (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end aux_sym_10207.AuxNs259.MeasureDistNs2
