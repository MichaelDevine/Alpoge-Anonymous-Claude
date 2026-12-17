module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasureZmodDistLe
import Proofs.Measure.MeasureZmodLog24
import Proofs.Measure.MeasureZmodDist32
import Proofs.Measure.MeasureZmodDist43
import Proofs.Measure.MeasureZmodLogLe8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zmod_nnreal_aux (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y)))

instance h_step_23887 (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def auxDef_6047 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (aux_sym_1256.aux_lem_18682 _)
    (zmod_nnreal_aux θ q' y)

private theorem zmod_eq_of_nnreal_lem_3 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    zmodNnrealDef_21 θ q' y = nnreal_aux θ Prod.snd (aux_sym_254 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_292 a.1 a.2)
      (AuxNs1723.zmod_lem_5 q') y) := rfl

theorem aux_sym_7087.zmod_nnreal_aux (θ : ℝ≥0) {y y' : AuxStruct302 w (∀ α, ZMod (q α))} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (aux_sym_7357.zmod_nnreal_aux θ q' y) (aux_sym_7357.zmod_nnreal_aux θ q' y') e := by
  have h1 : aux_sym_7087 (zmodNnrealDef_21 θ q' y) (zmodNnrealDef_21 θ q' y') e := by
    rw [zmod_eq_of_nnreal_lem_3, zmod_eq_of_nnreal_lem_3]
    exact aux_sym_7087.nnreal_aux θ Prod.snd (aux_sym_7087.aux_sym_254 _ h)
  exact aux_sym_7087.aux_sym_1960 θ (aux_sym_7087.nnreal_aux θ Prod.fst (aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd h1))

theorem log_of_zmod_nnreal_lem_9 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) :
    AuxNs243 (zmod_nnreal_aux θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
  have hro : AuxNs1723.AuxNs1240 S S₁ δ := ⟨hr.fld_2679, hr.fld_780,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.fld_2679]) (by linarith [hr.fld_2679])) hr.fld_1423, hr.fld_2776, hr.aux_sym_7314⟩
  intro V hV
  obtain ⟨h1, h_step_950, hS, aux_sym_6035, hinv, aux_sym_2961, -⟩ := hro.aux_decl_217
  have hδ := hr.fld_1423
  have hδ1 := hr.fld_2776
  have aux_sym_5417 := hro.aux_sym_1586
  have h4 := hro.log_le_lem_295
  have hS₁ := hr.fld_2679
  have h_step_45126 := aux_lem_24513 (AuxNs1723.zmod_lem_5 (q := q) q') V hV
  have hV1 : AuxNs2909 fun o => (V o).1 := aux_lem_24513 aux_lem_22755 V hV
  have hV2 : AuxNs2909 fun o => (V o).2 := aux_lem_24513 aux_lem_22134 V hV
  have aux_sym_1386 := AuxNs1723.prod_le_lem_21 q
  have h_step_36723 := AuxNs1723.prod_le_lem_21 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_step_33329 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg aux_sym_1386
  have h_step_24669 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_step_36723
  have aux_sym_1266 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_step_37984 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [AuxNs2909.H hV1, AuxNs1723.zmod_card_eq_lem_5]
    linarith
  have h_step_5967 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [AuxNs2909.H hV2, AuxNs1723.zmod_card_eq_lem_5]
    linarith
  have aux_sym_8532 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, AuxNs1723.zmod_card_eq_lem_5, AuxNs1723.zmod_card_eq_lem_5]
    exact hH
  have h_step_20021 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  have h_step_54337 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_step_53833 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_step_54337 (by linarith)
  have h_step_12632 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_step_53833 h_step_20021
  have h_step_36291 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_step_20021
  have h_step_45155 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_step_54337 aux_sym_6035.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_step_21851 : δ / 8 ≤ 1 := by linarith
  have h_step_55228 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_step_950) hη
  have aux_sym_10106 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_6083 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := AuxNs1723.log_of_nnreal_lem_2 hro (h _ h_step_45126) hR (by linarith) θ hθ hZ2 hs hs₁ h_step_5967 h_step_55228 h_step_21851
  have hA2 := AuxNs1723.log_of_nnreal_lem_2 hro hA1 (by linarith) (by linarith) 2 h_step_6083 aux_sym_1266 hs hs₁ h_step_37984 h_step_55228 h_step_21851
  rw [h2] at hA2
  have aux_sym_5044 := AuxNs1723.log_of_nnreal_lem_2 hro hA2 (by linarith) (by linarith) 2 h_step_6083 hZ2 hs hs₁ h_step_5967 h_step_55228 h_step_21851
  rw [h2] at aux_sym_5044
  have hfix := (nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst (zmodNnrealDef_21 θ q' y))).fix V hV
  have aux_sym_9466 := AuxNs1723.log_of_nnreal_card_lem hro hη h_step_21851 hV hfix 2 h_step_6083 hs hs₁ aux_sym_8532 aux_sym_5044 (by rw [h2]; linarith) (by linarith)
  rw [h2] at aux_sym_9466
  have aux_sym_1810 := AuxNs1723.log_of_nnreal_lem_2 hro aux_sym_9466 (by linarith) (by linarith) θ hθ aux_sym_1266 hs hs₁ h_step_37984 h_step_55228 h_step_21851
  have h_step_26693 := (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y))).fix V hV
  have h_step_55556 := AuxNs1723.log_of_nnreal_card_lem hro hη h_step_21851 hV h_step_26693 θ hθ hs hs₁ aux_sym_8532 aux_sym_1810 (by linarith) (by linarith)
  exact AuxNs1686.aux_sym_49.mono _ h_step_55556 (by linarith) (by linarith) (by linarith)

theorem of_zmod_log_lem_11 {θ : ℝ≥0} (hθ : θ ≤ 1) {y : AuxStruct302 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : AuxNs462 y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    AuxNs462 (zmod_nnreal_aux θ q' y) S (Λ + 20) e := by
  have aux_sym_8036 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [AuxNs1723.zmod_card_eq_lem_5, Real.log_prod (aux_sym_8036 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [AuxNs1723.zmod_card_eq_lem_5, Real.log_prod (aux_sym_8036 q')]
    exact hq'
  have h1 : AuxNs462 (zmodNnrealDef_21 θ q' y) S (Λ + 2 * θ) e := by
    rw [zmod_eq_of_nnreal_lem_3]
    exact of_log_nnreal_lem_14 θ Prod.snd hc' (aux_lem_29905 _ h)
  have h2 : AuxNs462 (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    of_nnreal_lem_354 2 (of_log_nnreal_lem_14 2 Prod.snd hc' (of_log_nnreal_lem_14 2 Prod.fst hc h1))
  have h3 := of_nnreal_lem_354 θ (of_log_nnreal_lem_14 θ Prod.fst hc h2)
  refine aux_lem_4921 h3 ?_ le_rfl
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem log_nnreal_le_lem_13 : ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → auxDef_12108 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (h_step_49150 : ∀ α, ZmodDistLogStruct2 w sc (q α) fun m μ => min (a α m μ) θ)
      (h_step_44586 : ∀ α, ZmodDistLogStruct2 w sc (q' α) fun m μ => a α m μ - θ)
      (h_step_33576 : ∀ α, ZmodDistLogStruct2 w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, ZmodNnrealStruct (ζ α)) → (∀ α, ZmodNnrealStruct (h_step_49150 α)) → (∀ α, ZmodNnrealStruct (h_step_44586 α)) → (∀ α, ZmodNnrealStruct (h_step_33576 α)) →
    ∀ (h_step_39718 : ∀ α, ZmodDistLogStruct2 w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_step_14729 : ∀ α, ZmodDistLogStruct2 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_step_43552 : ∀ α, ZmodDistLogStruct2 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, ZmodNnrealStruct (h_step_39718 α)) → (∀ α, ZmodNnrealStruct (h_step_14729 α)) → (∀ α, ZmodNnrealStruct (h_step_43552 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.AuxNs3805 sc (Q α) (a α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.AuxNs3805 sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.AuxNs3805 sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    aux_sym_7087 (zmod_nnreal_aux θ q' (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
      (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302))
      (auxDef_10536 sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ h_step_54337 h_step_37396 hT hσ ζ h_step_49150 h_step_44586 h_step_33576 hζ h_step_6966 h_step_25168 h_step_38405 h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621 hq hQ
    h_step_49029 aux_sym_5952 h_step_22564 Q₂ _ hQ₂ h_step_24580 h_step_38028
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ aux_decl_302 sc 3 := Real.rpow_nonneg aux_sym_4786 _
  have key := AuxNs3428.sum_of_zmod_dist_lem (w := w) θ (F := fun α => (ζ α).toAuxStruct302) (G := fun α => (h_step_49150 α).toAuxStruct302)
    (H := fun α => (h_step_44586 α).toAuxStruct302) (e := fun _ => aux_decl_302 sc 3) (fun _ => he0)
    (fun α _ _ h_step_24688 => AuxNs3428.zmod_dist_le_of_log_lem_18 h_step_54337 h_step_37396 hT (hQ α) (h_step_49029 α) (hq α) (aux_sym_5952 α).1.some (aux_sym_5952 α).2.1.some
      (aux_sym_5952 α).2.2.some (h_step_22564 α).1.some (h_step_22564 α).2.1.some (h_step_22564 α).2.2.some (hQ₂ α) (h_step_24580 α) (h_step_38028 α).some
      (hζ α) (h_step_6966 α) (h_step_25168 α) (h_step_38405 α) (h_step_22581 α) (h_step_43173 α) (h_step_45621 α) h_step_24688)
  have hsq : √(∑ _α : σ, aux_decl_302 sc 3 ^ 2) = auxDef_10536 sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, auxDef_10536, mul_comm]
  rw [← hsq]
  exact key

theorem log_of_zmod_nnreal_lem {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_step_54337 : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q' α) (fun m μ => p α m μ - θ), ZmodNnrealStruct ζ)
    (h : AuxNs6750 sc p y lo U δ) :
    AuxNs6750 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (auxDef_6047 θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + aux_decl_302 sc 4) := by
  exact MeasureZmodNs116.zmod_log_of_nnreal_lem hT hσ hU hθ h_step_54337 hq h_step_51167 y hex h

end aux_sym_10207.aux_sym_7357
