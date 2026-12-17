module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberField362
public import Proofs.Measure.MeasureGaloisNumberFieldLe400
public import Proofs.Measure.MeasureGaloisNumberFieldEq131
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero56
public import Proofs.Measure.MeasureGaloisNumberFieldNe15
public import Proofs.Measure.MeasureGaloisNumberFieldLe348

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_finset_le_lem_12 (hH : expNnrealDef_4 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_step_42504 : ℕ, c₂ ≤ h_step_42504 ∧ ∀ cF : ℕ, h_step_42504 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ sc₂ : AuxStruct286, auxDef_13731 w sc sc₂ g c₂ cF →
      Nonempty (AlgHomFinsetStruct3 w c sc sc₂ g σ iA aux_sym_6470 S q J X V Ps) := by
  obtain ⟨cH, h_step_39626, h_step_39555⟩ := alg_hom_log_le_lem_5 hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨aux_sym_2291, h_step_15598⟩ := h_step_39555 cF hcF
  obtain ⟨cS, h_step_13127⟩ := AuxNs896.alg_hom_finset_ne_zero_lem (L := L)
  obtain ⟨aux_sym_9065, aux_sym_10160⟩ := AuxNs896.alg_hom_log_eq_zero_lem (L := L) cH c₂ cF
  obtain ⟨aux_sym_10311, h_step_54585⟩ := AuxNs896.alg_hom_finset_eq_zero_lem_4 (L := L) cH c₂
  obtain ⟨aux_sym_6769, h_step_43568⟩ := AuxNs896.alg_hom_log_le_lem_8 (L := L)
  refine ⟨max (max aux_sym_2291 cS) (max aux_sym_9065 (max aux_sym_10311 aux_sym_6769)), ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp sc₂ aux_sym_7472
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_31635⟩ :=
    h_step_15598 c (by omega) w sc sc₂ g hyp.aux_sym_7415 hyp.eta aux_sym_7472
  have aux_sym_8036 := h_step_13127 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp
  haveI h_step_25364 : ∀ γ : finsetDef_376 κ Ps sc.n, NeZero (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨aux_sym_8036 γ⟩
  obtain ⟨aux_sym_2771, h_step_14431, h_step_12166, Z, aux_sym_1614, hu, hinl, h_step_55675, h_step_9377⟩ :=
    AuxNs896.eq_of_finset_lem_28 w g sc.T sc.n Ps q X V hyp.aux_sym_4795
  obtain ⟨AuxStruct153, h_step_35946, h_step_6912, h_step_9914⟩ :=
    aux_sym_10160 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp sc₂ aux_sym_7472 sc₁ h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_31635 h_step_25364
  have h_step_22776 : AuxNs2909 (fun t γ => aux_sym_1614 γ t) := aux_sym_1069.aux_sym_9113 h_step_9377
  have hunif : ∀ γ, AuxNs2909 (aux_sym_1614 γ) := (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763.mp h_step_22776).1
  obtain ⟨hsplit, h_step_25651, h_step_49082, -⟩ := AuxNs896.AuxStruct302.finset_sum_eq_of_alg_hom_lem_5 AuxStruct153 aux_sym_1614 h_step_22776
  have hfix := AuxNs896.AuxStruct302.finset_of_alg_hom_nnreal_lem AuxStruct153 aux_sym_1614 h_step_22776 Z h_step_55675
  choose y hy hy' using fun x => h_step_9914 x (aux_sym_1614 (Sum.inr x)) (hunif (Sum.inr x))
  have h_step_52683 : (aux_sym_4518 Finset.univ fun i => AuxStruct153.part (Sum.inr i) (aux_sym_1614 (Sum.inr i))) =
      aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, h_step_3428⟩ := h_step_43568 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp
  have h_step_1048 := h_step_54585 c (by omega) w sc sc₂ g cF y hyp.aux_sym_7415 aux_sym_7472 hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have h_step_30720 : (aux_sym_4518 Finset.univ fun α => AuxStruct153.part (Sum.inl α) (aux_sym_1614 (Sum.inl α))) = w.algHomNnrealFinsetDef J X := by
    unfold AuxNs1686.algHomNnrealFinsetDef
    congr 1
    funext α
    rw [hinl α]
    exact h_step_35946 α (X α)
  have hsq : aux_sym_2804 (aux_sym_4518 Finset.univ fun i => AuxStruct153.part (Sum.inr i) (aux_sym_1614 (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [h_step_49082]
    calc ∑ i, aux_sym_2804 (AuxStruct153.part (Sum.inr i) (aux_sym_1614 (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := AuxStruct153.aux_sym_9005 (Sum.inr i) (aux_sym_1614 (Sum.inr i)) (hunif (Sum.inr i))
          rwa [aux_sym_7472.1.2.1, aux_sym_7472.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := h_step_3428
      _ = (sc.T ^ 4) ^ 2 := by ring
  have aux_sym_2708 : 0 ≤ sc.T ^ 4 := by have := sc.aux_sym_5686; positivity
  refine ⟨{
    aux_sym_2771 := aux_sym_2771
    Z := Z
    aux_sym_4795 := hu
    aux_sym_4990 := (aux_sym_4518 Finset.univ fun i => AuxStruct153.part (Sum.inr i) (aux_sym_1614 (Sum.inr i)))
    aux_sym_3123 := h_step_25651
    fix := hfix
    aux_sym_9458 := ?_
    approx := h_step_52683 ▸ h_step_1048
    aux_sym_1614 := aux_sym_1614
    fld_1334 := hinl
    fld_1972 := h_step_55675
    fld_2415 := h_step_9377
    Λ := AuxStruct153
    aux_sym_10726 := ?_
    aux_sym_1223 := h_step_6912 }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, aux_sym_2708]
  · rw [hsplit, h_step_30720]

end aux_sym_9833.Field.AuxNs305.AuxNs6869
