module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero50
public import Proofs.Measure.MeasureGaloisNumberField354
public import Proofs.Measure.MeasureGaloisNumberField357
public import Proofs.Measure.MeasureGaloisNumberFieldLe369
public import Proofs.Measure.MeasureGaloisNumberFieldLe320

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def algHomFinsetDef_3 {κ : Type} {Ps : Finset (aux_sym_360 L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : finsetDef_376 κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem alg_hom_log_eq_zero_lem (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ sc₂ : AuxStruct286, auxDef_13731 w sc sc₂ g c₂ cF → ∀ sc₁ : AuxStruct286,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (aux_sym_5829 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], AuxNs5949 sc.n a →
        (logDef_70 g sc.T).AuxNs4445 a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.AuxNs3805 sc₁ aux_sym_5829 N a, ∀ X', AuxNs2909 X' → w.aux_sym_49 (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : finsetDef_376 κ Ps sc.n, NeZero (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.AuxStruct302 sc₂ (finsetDef_376 κ Ps sc.n) (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : aux_sym_1797 → aux_sym_8728 w.D (q α)), Λ.part (Sum.inl α) X' = w.aux_sym_8035 (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : aux_sym_1797 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr x))), AuxNs2909 X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = aux_sym_4518 Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (AuxNs3846 (y τ') ∧ w.aux_sym_49 (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := MeasureGaloisNs156.alg_hom_log_le_lem_10 (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee h_step_35702 hG₂
    aux_sym_5417 h_step_31635 aux_sym_8036 => ?_⟩
  haveI := aux_sym_8036
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).log_fld_15
  obtain ⟨aux_sym_903, h_step_51285, hcard, h_step_53920⟩ := hc₀ c hc w sc g σ κ iA aux_sym_6470 S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, h_step_2773, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, h_step_24380⟩ := hI
  obtain ⟨hω₁, hn₁, h_step_1110, h_step_1081⟩ := h₁
  have hW₂ : w.AuxNs5751 c₂ sc₂ (logDef_70 g sc.T) sc₂.T := h_step_24380.2
  have hω : w.AuxStruct101 sc₂.ω := hW₂.2.1.aux_sym_1790
  have hW : w.AuxNs5751 c sc g sc.T := h.aux_sym_7415.2
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := hW.2.2
  let aux_sym_4525 : Finset (finsetDef_376 κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => algHomFinsetDef_3 σ sc.n i.1
  have ha0 : ∀ i ∉ aux_sym_4525, algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ algHomFinsetDef_3 σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [algHomNnrealFinsetDef_2, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact MeasureGaloisNs58.eq_zero_of_alg_hom_finset_lem_2 σ iA aux_sym_6470 S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.aux_sym_5686]) (by norm_num)
  have h_step_3082 : ∀ α τ', ∃ J' : w.AuxNs3805 sc₁ τ' (q α) ((algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831),
      J'.Y = (J α τ').Y := fun α τ' =>
    AuxNs1686.AuxNs3805.aux_decl_337 w (J α τ') hω₁ hn₁ h_step_1110 h_step_1081 hT hee h_step_35702 (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, h_step_1081, hn₁]; exact aux_sym_903 α)
  have h_step_27904 : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.AuxNs3805 sc₁ τ' (finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S (Sum.inr x, τ')),
        ∀ X', AuxNs2909 X' → w.aux_sym_49 (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    h_step_31635 τ' _ _ (MeasureGaloisNs58.of_alg_hom_finset_lem_8 σ iA aux_sym_6470 S h.depth sc.aux_sym_1418 x τ')
      (MeasureGaloisNs58.of_alg_hom_finset_lem σ iA aux_sym_6470 S sc.T x τ') (MeasureGaloisNs58.le_of_alg_hom_finset_lem_7 σ iA aux_sym_6470 S x τ')
      (h_step_51285 x).1 (h_step_51285 x).2
  let h_step_32604 : ∀ (γ : finsetDef_376 κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.AuxNs3805 sc₁ τ' (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.AuxNs3805 sc₁ τ' (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S (γ, τ')))
      (fun α => (h_step_3082 α τ').choose) (fun x => (h_step_27904 x τ').choose) γ
  let aux_sym_4195 : ∀ i : aux_sym_4525, w.AuxNs3805 sc₁ i.1.2 (finsetDef_61 (Ps := Ps) g sc.T sc.n q i.1.1) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S i.1) :=
    fun i => h_step_32604 i.1.1 i.1.2
  have h_step_21010 : (aux_sym_4525.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : aux_sym_4525.card ≤ Fintype.card (finsetDef_376 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (aux_sym_4525.card : ℝ) ≤ (Fintype.card (finsetDef_376 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, h_step_6791, ho, hc⟩ := MeasureGaloisNs62.exp_le_lem_185 sc.aux_sym_5686 hT₂ he₁ he₂ sc₂.aux_sym_2272 h_step_21010
    h_step_53920 aux_sym_10160 (by linarith [sc₁.aux_sym_10381, sc₁.aux_sym_5686]) hG₂
  have hst : ∀ i : finsetDef_376 κ Ps sc.n × (L ≃ₐ[ℚ] L), AuxNs5949 sc₂.n (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').aux_sym_3831
    · rw [hn₂]; exact MeasureGaloisNs58.of_alg_hom_finset_lem_8 σ iA aux_sym_6470 S h.depth sc.aux_sym_1418 x τ'
  obtain ⟨Λ, aux_sym_11019, aux_sym_6647⟩ := AuxNs1686.AuxStruct302.eq_zero_of_alg_hom_exp_lem w (sc := sc₂) (sc' := sc₁) aux_sym_4525 ha0 aux_sym_4195 hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (h_step_1081.trans h_step_2773.symm) hT₁.ge hst hε he aux_sym_5417 hN hG h_step_6791
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => aux_sym_6647 _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (aux_sym_11019 (Sum.inl α) X').trans ?_
    unfold AuxNs1686.algHomNnrealFinsetDef_3 AuxNs1686.aux_sym_8035
    refine congrArg (aux_sym_4518 Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ aux_sym_4525 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (h_step_3082 α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.algHomNnrealFinsetDef_3 aux_sym_4525 aux_sym_4195 (Sum.inr x) X' from aux_sym_11019 _ X']
    unfold AuxNs1686.algHomNnrealFinsetDef_3
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ aux_sym_4525
    · right
      simp only [dif_pos hm]
      exact ⟨(aux_sym_4195 ⟨_, hm⟩).aux_sym_3123 X' hX', (h_step_27904 x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
