module
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero5
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Galois.GaloisNumberFieldDist25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L}

theorem card_le_of_dist_nnreal_lem (hI : distDef_18 h) (p : aux_sym_360 L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ h_step_42516 h_step_13683 h_step_45399 h_step_40567 fld_249 : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (h_step_42516 α)]
    [∀ α, Fintype (h_step_13683 α)] [∀ α, Fintype (h_step_45399 α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, aux_sym_1797 → Γ₁ α) (Y₀ : ∀ α, aux_sym_1797 → Γ₂ α) (X : ∀ α, aux_sym_1797 → h_step_42516 α) (Y' : ∀ α, aux_sym_1797 → h_step_13683 α)
    (Rx : ∀ α, aux_sym_1797 → h_step_45399 α) (C : ∀ α, aux_sym_1797 → h_step_40567 α) (aux_sym_6202 : ∀ α, aux_sym_1797 → fld_249 α) (G : aux_sym_1797 → Θ)
    (hU : AuxNs2909 (aux_sym_352 (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, auxDef_10189 (C α) (aux_sym_352 (X'' α) (Y₀ α))) (h_step_38903 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, AuxNs2909 (aux_sym_352 (X α) (Y' α))) (h_step_12171 : ∀ α, auxDef_10189 (aux_sym_352 (X α) (Y' α)) (aux_sym_352 (X'' α) (Y₀ α)))
    (h_step_11379 : ∀ α, auxDef_10189 (aux_sym_352 (X'' α) (Y₀ α)) (aux_sym_352 (X α) (Y' α))) (h_step_41553 : ∀ α, auxDef_10189 (aux_sym_6202 α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (aux_sym_9505 h.W (aux_sym_352 (X'' α) (C α))) (aux_sym_9505 h.W (aux_sym_352 (aux_sym_6202 α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : AuxNs3846 y) (hy : aux_sym_34 (fun ω α => X α ω) y) {o : ℝ} (h_step_6475 : 0 ≤ o)
    (ho : ∀ α, -o ≤ aux_sym_6129 y (aux_sym_9505 h.W (C α))) {r : h.W.M.F} (hr0 : AuxNs3846 r) (hr : aux_sym_34 G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 (aux_sym_4646 h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        aux_sym_2804 y * (Fintype.card σ * s₀ * φ) ≤
      (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 (aux_sym_4646 h.W (fun α => aux_sym_352 (aux_sym_6202 α) (Rx α)) s ⊞₂ r)) := by
  haveI : h.W.IsDense := h.toExt.aux_lem_6289
  set T : ∀ α, aux_sym_1797 → (Γ₁ α × Γ₂ α) × h_step_45399 α := fun α => aux_sym_352 (aux_sym_352 (X'' α) (Y₀ α)) (Rx α) with h_step_53689
  have hU' : AuxNs2909 (aux_sym_352 (fun ω α => T α ω) G) := hU
  obtain ⟨h_step_73, -, h_step_41943⟩ := aux_sym_3104.1 hU'
  obtain ⟨h_step_20838, h_step_41530⟩ := aux_iff_lem_1763.1 h_step_73
  have h_step_23585 := aux_lem_18645 hU'
  have h_step_23034 : ∀ α, Indep (aux_sym_352 (X'' α) (Y₀ α)) (Rx α) := fun α => (aux_sym_3104.1 (h_step_20838 α)).2.2
  have aux_sym_3294 : ∀ α, auxDef_10189 (aux_sym_352 (X'' α) (Y₀ α)) (T α) := fun α => aux_sym_1069.aux_sym_10186 _ _
  have h_step_8687 : ∀ α, auxDef_10189 (Rx α) (T α) := fun α => aux_sym_1069.aux_sym_2975 _ _
  have h_step_37568 : ∀ α, auxDef_10189 (X'' α) (T α) := fun α => aux_lem_5839 (aux_sym_1069.aux_sym_10186 _ _) (aux_sym_3294 α)
  have aux_sym_5426 : ∀ α, auxDef_10189 (C α) (T α) := fun α => aux_lem_5839 (hC α) (aux_sym_3294 α)
  have h_step_49461 : ∀ α, auxDef_10189 (X α) (aux_sym_352 (X'' α) (Y₀ α)) :=
    fun α => aux_lem_5839 (aux_sym_1069.aux_sym_10186 _ _) (h_step_12171 α)
  have h_step_13512 : ∀ α, auxDef_10189 (Y' α) (aux_sym_352 (X'' α) (Y₀ α)) :=
    fun α => aux_lem_5839 (aux_sym_1069.aux_sym_2975 _ _) (h_step_12171 α)
  have aux_sym_6232 : ∀ α, auxDef_10189 (X α) (T α) := fun α => aux_lem_5839 (h_step_49461 α) (aux_sym_3294 α)
  have h_step_12749 : ∀ α, auxDef_10189 (Y' α) (T α) := fun α => aux_lem_5839 (h_step_13512 α) (aux_sym_3294 α)
  have h_step_20484 : ∀ α, auxDef_10189 (aux_sym_6202 α) (T α) := fun α => aux_lem_5839 (h_step_41553 α) (aux_sym_6232 α)
  have h_step_47042 : ∀ α, auxDef_10189 (aux_sym_6202 α) (aux_sym_352 (X'' α) (Y₀ α)) := fun α => aux_lem_5839 (h_step_41553 α) (h_step_49461 α)
  have hL : ∀ α, Loc (T α) := fun α => (h_step_20838 α).1
  have i₁ : ∀ α, Indep (C α) (aux_sym_352 (X'' α) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    aux_lem_12004 (h_step_38903 α) ((h_step_23585 α).mono (aux_lem_27302 (aux_sym_5426 α) (h_step_37568 α)) (aux_sym_1069.aux_lem_22342 _))
  have h_step_8798 : ∀ α, Indep (X α) (Y' α) := fun α => (aux_sym_3104.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (aux_sym_352 (X α) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    aux_lem_12004 (h_step_8798 α).symm ((h_step_23585 α).mono (aux_lem_27302 (h_step_12749 α) (aux_sym_6232 α)) (aux_sym_1069.aux_lem_22342 _))
  have i₄ : ∀ α, Indep (Rx α)
      (aux_sym_352 (aux_sym_352 (X'' α) (Y₀ α)) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    aux_lem_12004 (h_step_23034 α).symm ((h_step_23585 α).mono (aux_lem_27302 (h_step_8687 α) (aux_sym_3294 α)) (aux_sym_1069.aux_lem_22342 _))

  set a : σ → h.W.M.F := fun α => s α • aux_sym_9505 h.W (X'' α)
  set v : σ → h.W.M.F := fun α => s α • aux_sym_9505 h.W (aux_sym_6202 α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T α) z} :=
    fun α => aux_sym_9833.Field.AuxNs305.of_nnreal_lem_288 (hL α) (h_step_37568 α) (s α)
  have aux_sym_6589 : ∀ α, v α ∈ {z : h.W.M.F | AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T α) z} :=
    fun α => aux_sym_9833.Field.AuxNs305.of_nnreal_lem_288 (hL α) (h_step_20484 α) (s α)
  have h_step_34449 : ∀ α, aux_sym_1256.aux_sym_34 (X'' α) (a α) :=
    fun α => (aux_lem_5172 _).1.smul _ _ (aux_sym_9660 ((hL α).aux_decl_1006 (h_step_37568 α)))
  have h_step_55785 : ∀ α, aux_sym_1256.aux_sym_34 (X α) (v α) :=
    fun α => ((aux_lem_5172 _).1.smul _ _ (aux_sym_9660 ((hL α).aux_decl_1006 (h_step_20484 α)))).mono (h_step_41553 α)
  have h_step_41411 : ∀ α, aux_sym_1256.aux_sym_34 (aux_sym_352 (X'' α) (Y₀ α)) (v α) :=
    fun α => ((aux_lem_5172 _).1.smul _ _ (aux_sym_9660 ((hL α).aux_decl_1006 (h_step_20484 α)))).mono (h_step_47042 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x => (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ x ⊞₂ r)) with hψ
  have s₁ := aux_sym_9833.Field.AuxNs305.finset_sum_le_of_nnreal_lem_2 hI p h_step_41530 h_step_41943 hr hr0 hy0 ha h_step_34449 i₁ aux_sym_5426 s
  have h_step_28577 : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * aux_sym_6129 y (aux_sym_9505 h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * aux_sym_6129 y (aux_sym_9505 h.W (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → h.W.M.F := fun α => a α ⊞₂ s α • aux_sym_9505 h.W (C α)
  set e : σ → h.W.M.F := fun α => v α ⊞₂ s α • aux_sym_9505 h.W (Y' α)
  have hac : ∀ α, ac α = s α • aux_sym_9505 h.W (aux_sym_352 (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(aux_sym_9780 (h_step_38903 α).symm).1, aux_sym_7451]
  have he : ∀ α, e α = s α • aux_sym_9505 h.W (aux_sym_352 (aux_sym_6202 α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(aux_sym_9780 ((h_step_8798 α).mono (h_step_41553 α) (aux_sym_1069.aux_lem_22342 _))).1, aux_sym_7451]
  have hK : ∀ α, AuxNs5943 {z : h.W.M.F | AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T α) z} := fun α => aux_sym_9833.Field.AuxNs305.aux_lem_24811 _
  have h_step_1911 : ∀ α, ac α ∈ {z : h.W.M.F | AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (aux_sym_9833.Field.AuxNs305.of_nnreal_lem_288 (hL α) (aux_sym_5426 α) (s α))
  have hem : ∀ α, e α ∈ {z : h.W.M.F | AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T α) z} :=
    fun α => (hK α).box _ (aux_sym_6589 α) _ (aux_sym_9833.Field.AuxNs305.of_nnreal_lem_288 (hL α) (h_step_12749 α) (s α))
  have h_step_12936 : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T α) z}) →
      (aux_sym_4518 Finset.univ x ⊞₂ r).aux_sym_181 = 0 := fun x hx => by
    rw [aux_sym_6440.aux_eq_lem_2289, ((aux_sym_9833.Field.AuxNs305.aux_lem_24811 (h := h) (fun ω α => T α ω)).aux_sym_4518 (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω => congrFun hω β⟩)).1.aux_sym_181, hr0.aux_sym_181, add_zero]
  have hdist : dist (aux_sym_4518 Finset.univ ac ⊞₂ r) (aux_sym_4518 Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, aux_sym_10020.dist_eq_of_nnreal_lem]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := dist_le_lem_189 (h.aux_sym_195 p) hy0.aux_sym_181 hy0.aux_sym_181 (h_step_12936 ac h_step_1911) (h_step_12936 e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ aux_sym_2804 y := dist_nonneg
  have s₂' : ψ ac - aux_sym_2804 y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := aux_sym_9833.Field.AuxNs305.finset_le_of_nnreal_lem_3 hI p h_step_41530 h_step_41943 hr hr0 hy0 aux_sym_6589 h_step_55785 (fun α => aux_sym_1069.aux_sym_10511 (hXY α)) i₃ h_step_12749
    (fun α => aux_sym_9833.Field.AuxNs305.aux_lem_16044 hy aux_sym_6232 α (aux_sym_1069.aux_lem_22342 _)) s
  have s₄ := aux_sym_9833.Field.AuxNs305.finset_sum_le_of_nnreal_lem_2 hI p h_step_41530 h_step_41943 hr hr0 hy0 aux_sym_6589 h_step_41411 i₄ h_step_8687 s
  have h_step_18515 : ∑ α, (s α : ℝ) * aux_sym_6129 y (aux_sym_9505 h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfr := aux_sym_9833.Field.AuxNs305.aux_lem_16044 (h := h) (G := G) hy aux_sym_6232 α (h_step_49461 α)
    have hip := aux_eq_zero_lem_205 (W := h.W) (i₄ α).symm hfr
    rw [hip.2, mul_zero]
  have aux_sym_9899 : (fun α => v α ⊞₂ s α • aux_sym_9505 h.W (Rx α)) =
      fun α => s α • aux_sym_9505 h.W (aux_sym_352 (aux_sym_6202 α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(aux_sym_9780 ((h_step_23034 α).mono (h_step_47042 α) (aux_sym_1069.aux_lem_22342 _))).1, aux_sym_7451]
  rw [aux_sym_9899, h_step_18515, add_zero] at s₄
  have h_step_44206 : aux_sym_4646 h.W X'' s = aux_sym_4518 Finset.univ a := rfl
  have h_step_36892 : aux_sym_4646 h.W (fun α => aux_sym_352 (aux_sym_6202 α) (Rx α)) s =
      aux_sym_4518 Finset.univ fun α => s α • aux_sym_9505 h.W (aux_sym_352 (aux_sym_6202 α) (Rx α)) := rfl
  rw [h_step_44206, h_step_36892]
  change ψ a - _ - _ ≤ ψ (fun α => s α • aux_sym_9505 h.W (aux_sym_352 (aux_sym_6202 α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * aux_sym_6129 y (aux_sym_9505 h.W (C α)) ≤ ψ ac := s₁
  have h_step_35074 : ψ e ≤ ψ v := s₃
  linarith

end aux_sym_9833.Field.AuxNs305
