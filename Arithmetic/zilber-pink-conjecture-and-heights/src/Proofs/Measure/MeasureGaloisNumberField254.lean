module
public import Proofs.Measure.MeasureGaloisNumberFieldLe346
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14
public import Proofs.Measure.MeasureGaloisNumberFieldLe360
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_finset_lem_13 {w : AuxNs1686 L} {c c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
    {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)} (U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps) (p : aux_sym_360 L)
    (hp : p ∈ Ps) : aux_sym_1974 p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.fld_1039
  have hT : (100 : ℝ) ≤ sc.T := K.fld_1559
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.fld_2271
    rwa [inv_le_one₀ this] at hβ₁
  have aux_sym_1561 : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.fld_2857
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at aux_sym_1561
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at aux_sym_1561
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem alg_hom_finset_le_lem_3 (hH : expNnrealDef_4 L) : ∃ h_step_9426 : ℕ, 10 ≤ h_step_9426 ∧ ∀ c₂ : ℕ, h_step_9426 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s → σ = 1 →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) (nnrealDef_53 w p U.lv.aux_sym_1614 Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨h_step_24267, -, hg⟩ := aux_sym_229 (L := L) hH
  refine ⟨max 10 h_step_24267, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have h_step_42554 : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have aux_sym_8786 : h_step_24267 ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := alg_hom_finset_le_lem_21 (L := L) c₂ cF h_step_42554
  obtain ⟨c₃, h₃⟩ := alg_hom_finset_le_lem_15 (L := L) c₂ cF h_step_42554
  obtain ⟨c₄, h₄⟩ := alg_hom_finset_le_lem (L := L) c₂ cF h_step_42554
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.h_step_30265
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_8279 : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have aux_sym_9871 := U.fld_97 p hp
  have hpos : K.U.aux_sym_7570 fun α => finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.aux_lem_28808 fun α => aux_sym_9871.2 (Sum.inl α)
  have h_step_45997 : AuxNs2909 (fun o γ => U.lv.aux_sym_1614 γ o) := (aux_sym_3104.1 U.lv.fld_2415).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.fld_1039
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := aux_lem_9289 (κ → aux_sym_8728 w.D K.Γ) h_step_45997.1
  have hW : AuxNs2909 (fun o => ((fun γ => U.lv.aux_sym_1614 γ o), (fun α => E o α))) :=
    aux_sym_3104.2 ⟨h_step_45997, hE, hI.symm⟩
  have hdvd : aux_sym_1974 p ∣ K.Γ := of_alg_hom_finset_lem_13 U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hC U
  have h_step_14260 := h₄ c h_step_8279 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hC U
  have key := hg c₂ aux_sym_8786 cF hcF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ K (finsetDef_376 κ Ps sc.n)
    (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) _ U.lv.Λ le_rfl aux_sym_9871 hcard U.lv.aux_sym_1614 h_step_45997 h_step_14260
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
