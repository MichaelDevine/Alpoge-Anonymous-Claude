module

public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Metric.ZmodCoprimeDistLe
public import Proofs.Matrix.MatrixZmodDistLe

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

theorem aux_lem_6628 {w : aux_sym_9833.AuxNs1686} {Γ ι : Type} {Z : aux_sym_1797 → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List ι, (∀ i ∈ l, aux_sym_34 Z (u i)) → aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_sym_10174 Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (aux_lem_5172 Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem aux_injective_lem_149 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.auxDef_439 X, e.aux_sym_1769 X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.auxDef_6190 α
  · simpa [aux_sym_6449.aux_sym_1769, hα] using congrFun h.2 α
  · simpa [aux_sym_6449.auxDef_439, hα] using congrFun h.1 α

theorem sqrt_card_of_log_lem_2 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2)
    (hT : aux_sym_7357.auxDef_12108 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn) (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J)
    (h_step_26816 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) :
    aux_sym_7087 (nnreal_aux 1 e.auxDef_439 (aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)))
      (nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
      (aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_20619 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_step_1806 : (Fintype.card Pl : ℝ) * aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 2 := by
    have e1 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
    have e2 : aux_sym_7357.aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (h_step_20619.trans hσ) (Real.rpow_nonneg aux_sym_4786.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786.le _
  have hfin : (Fintype.card Pl : ℝ) * aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ) :=
    h_step_1806.trans (le_mul_of_one_le_right h_step_45179 hσ1)
  have hP := MatrixZmodNs2.card_of_zmod_dist_lem h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)
    (e₁ := aux_sym_7357.aux_decl_302 sc 1) (Real.rpow_nonneg aux_sym_4786.le _)
    (fun X hX π => AuxNs5463.dist_le_of_log_nnreal_lem_3 ha h_step_26397 aux_sym_2090 hT hlo hσ hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 h_step_26816 hQ h_step_49029 J' h_step_42737 X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem sqrt_card_of_log_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2)
    (hT : aux_sym_7357.auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn) (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J)
    (h_step_26816 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) :
    aux_sym_7087 (aux_sym_314 1 e.auxDef_439 e.aux_sym_1769 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
      (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)
      (aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have h_step_18364 : ∀ α, AuxNs2909 fun o => X o α := (aux_iff_lem_1763.1 hX).1
  have hXI : AuxNs2970 fun α o => X o α := (aux_iff_lem_1763.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).toAuxStruct96.toAuxStruct302.Y fun o => X o α with hu
  have h_step_10444 : ∀ α, aux_sym_34 (fun o => X o α) (u α) := fun α => (J' α).toAuxStruct96.toAuxStruct302.fix _ (h_step_18364 α)
  have h_step_28530 : ∀ α, AuxNs3846 (u α) := fun α => aux_lem_25551 w.A.prod ((J' α).toAuxStruct96.toAuxStruct302.mean _ (h_step_18364 α))
  obtain ⟨K, hK, h_step_27856, hKN⟩ := aux_mem_lem_1470 hXI (x := u) fun α => ⟨h_step_28530 α, h_step_10444 α⟩
  have hy : (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y X =
      aux_sym_4518 (Finset.univ.filter fun α => ¬ e.auxDef_6190 α) u ⊞₂ aux_sym_4518 (Finset.univ.filter fun α => e.auxDef_6190 α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.auxDef_6190 α) ∪ Finset.univ.filter fun α => e.auxDef_6190 α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show aux_sym_4518 Finset.univ u = _
    rw [← hK.eq_of_finset_lem_148 (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => h_step_27856 i]
    exact congrArg (aux_sym_4518 · u) hU
  have hm : ∀ T : Finset σ, (aux_sym_4518 T u).aux_sym_181 = 0 := fun T => AuxNs3846.aux_sym_181 (hKN _ (hK.aux_mem_lem_868 fun i _ => h_step_27856 i))
  have hsplit : AuxNs2909 (aux_sym_352 (fun o (i : {α // ¬ e.auxDef_6190 α}) => X o i) (fun o (i : {α // ¬¬ e.auxDef_6190 α}) => X o i)) :=
    aux_sym_1069.aux_lem_17925 hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.auxDef_6190 α) fun α => ZMod (e.aux_sym_4055 a Q α))
  have hI : Indep (fun o => e.auxDef_439 (X o)) (fun o => e.aux_sym_1769 (X o)) := by
    refine (aux_sym_3104.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.auxDef_6190 α
      · simp [aux_sym_6449.auxDef_439, hα]
      · simpa [aux_sym_6449.auxDef_439, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.auxDef_6190 α
      · simpa [aux_sym_6449.aux_sym_1769, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [aux_sym_6449.aux_sym_1769, hα]
  have hx : aux_sym_34 (fun o => e.auxDef_439 (X o)) (aux_sym_4518 (Finset.univ.filter fun α => ¬ e.auxDef_6190 α) u) :=
    aux_lem_6628 _ u fun α hα => (h_step_10444 α).mono fun ω ω' h => by
      have hα' : ¬ e.auxDef_6190 α := (Finset.mem_filter.1 hα).2
      simpa [aux_sym_6449.auxDef_439, hα'] using congrFun h α
  have hx' : aux_sym_34 (fun o => e.aux_sym_1769 (X o)) (aux_sym_4518 (Finset.univ.filter fun α => e.auxDef_6190 α) u) :=
    aux_lem_6628 _ u fun α hα => (h_step_10444 α).mono fun ω ω' h => by
      have hα' : e.auxDef_6190 α := (Finset.mem_filter.1 hα).2
      simpa [aux_sym_6449.aux_sym_1769, hα'] using congrFun h α
  rw [eq_of_nnreal_lem_395 1 (aux_injective_lem_149 e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end aux_sym_10207.aux_sym_5838.AuxNs6233
