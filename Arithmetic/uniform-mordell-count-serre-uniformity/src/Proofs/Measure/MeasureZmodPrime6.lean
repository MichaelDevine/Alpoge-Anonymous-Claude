module

public import Proofs.Measure.MeasureFilterNnrealEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1266
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

def zmodPrimeDef_23 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (zmod_bijective_lem_5 n)
theorem eq_of_zmod_lem_326 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : aux_sym_1611 p i ((zmodPrimeDef_23 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zmodPrimeDef_23 p n).apply_symm_apply v) ⟨i, hi⟩
def aux_sym_8216 (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → Fin n → ZMod p) : W.M.F := nnreal_aux_3 D n γ ((zmodPrimeDef_23 p n).symm ∘ E)

variable [W.IsDense] (D : AuxNs413 W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (hγ' : ∀ i, aux_sym_5666 p (γ' i))
  {E E' : aux_sym_1797 → Fin n → ZMod p}
omit [W.IsDense] in
theorem finset_eq_of_zmod_lem {E : aux_sym_1797 → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.aux_sym_2265 (γ i) (fun ω => E ω i) = u i) : aux_sym_8216 D γ E = aux_sym_4518 (Finset.range n) u :=
  aux_eq_lem_11186 fun i hi => (congrArg _ (funext fun ω => eq_of_zmod_lem_326 (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem aux_eq_lem_12896 (hE : AuxNs2909 E) : aux_sym_8216 D (fun _ => 1) E = aux_sym_9505 W E :=
  (aux_sym_10185 (aux_lem_17925 hE _)).trans
    (aux_eq_lem_12077 (fun _ _ e => congrArg (zmodPrimeDef_23 p n).symm e) fun _ _ e => (zmodPrimeDef_23 p n).symm.injective e)
theorem nnreal_mem_lem_3 (hE : AuxNs2909 E) : ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (γ i)) → aux_sym_8216 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (aux_lem_28937 flat).aux_sym_4518 fun i hi => ?_⟩
  exact (congrArg (D.aux_sym_2265 (γ i)) (funext fun ω => eq_of_zmod_lem_326 (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem aux_lem_16717 : AuxStruct273 (aux_sym_8216 (n := n) D γ) :=
  ⟨(of_nnreal_lem_153 hγ).eqv.comp (aux_lem_18682 _), fun _ hE => (of_nnreal_lem_153 hγ).aux_sym_3123 _ (aux_lem_17925 hE _)⟩
theorem aux_eq_lem_3243 (hE : AuxNs2909 E) : aux_sym_8216 D γ (fun ω => -E ω) = aux_sym_8216 D γ E := by
  refine finset_eq_of_zmod_lem D fun i => ?_
  have := D.aux_sym_303 (hγ i) ((aux_iff_lem_1763 (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (eq_of_zmod_lem_326 i.2 (E ω)).symm))
include hγ'
theorem aux_eq_lem_2327 (hE : AuxNs2909 E) : aux_sym_8216 D (γ + γ') E = aux_sym_8216 D γ E ⊞₂ aux_sym_8216 D γ' E :=
  (integral_finset_eq_of_zmod_lem hγ hγ' 1 (aux_lem_17925 hE _)).1
theorem finset_eq_lem_123 (hE : AuxNs2909 (aux_sym_352 E E')) : aux_sym_8216 D γ E ⊞₂ aux_sym_8216 D γ' E' = aux_sym_4518 (Finset.range n) fun i =>
    D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ (zmodPrimeDef_23 p n).symm ∘ E) ⊞₂ D.aux_sym_2265 (γ' i) (aux_sym_1611 p i ∘ (zmodPrimeDef_23 p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (aux_lem_17925 hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine aux_sym_8544 flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.aux_sym_2265 (γ i)) (funext fun ω => eq_of_zmod_lem_326 (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.aux_sym_2265 (γ' i)) (funext fun ω => eq_of_zmod_lem_326 (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem aux_lem_30105 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (aux_sym_8216 (n := n) D γ) (aux_sym_8216 D γ') := fun E E' hE => by
  rw [finset_eq_lem_123 D hγ hγ' hE, finset_eq_lem_123 D hγ hγ' (aux_lem_5798 (aux_lem_10428 hE))]
  refine aux_eq_lem_11186 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, eq_of_zmod_lem_326 hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (aux_sym_3104.2 ⟨?_, ?_, ?_⟩)
  · exact ((aux_iff_lem_1763 (E := fun α ω => E ω α)).1 (aux_sym_9113 hE)).1 _
  · exact ((aux_iff_lem_1763 (E := fun α ω => E' ω α)).1 (aux_sym_10511 hE)).1 _
  · exact (aux_lem_29603 hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem eq_of_nnreal_lem_282 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_step_2350 : ∀ i μ, γ i μ ≤ ϱ) (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E (aux_sym_8216 D γ E' ⊞₂ aux_sym_8216 D γ' fun ω => E ω + E' ω) = aux_sym_8216 D (γ' ⊓ γ) E := by
  have aux_sym_3843 : ∀ i, aux_sym_5666 p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, aux_sym_5666 p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).aux_sym_60 (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, aux_sym_5666 p ((γ' - γ) i) := fun i => (hγ' i).aux_sym_60 (hγ i).1
  have pc : ∀ i, aux_sym_5666 p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (aux_sym_5666.const 1).aux_sym_60 (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (h_step_2350 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have aux_sym_7898 : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : aux_sym_1797 → Fin n → ZMod p, AuxNs2909 E →
      aux_sym_8216 D (ϱ⁻¹ • (γ - γ')) E ⊞₂ aux_sym_8216 D (1 - ϱ⁻¹ • (γ - γ')) E = aux_sym_9505 W E := fun E hE => by
    rw [← aux_eq_lem_2327 D pa pc hE, ac, aux_eq_lem_12896 D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (δ i)) → ∀ E : aux_sym_1797 → Fin n → ZMod p, AuxNs2909 E →
      aux_sym_6129 (aux_sym_8216 D δ E) (aux_sym_9505 W E) = aux_sym_6129 (aux_sym_8216 D δ E) (aux_sym_8216 D (ϱ⁻¹ • (γ - γ')) E) +
        aux_sym_6129 (aux_sym_8216 D δ E) (aux_sym_8216 D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := nnreal_mem_lem_3 D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : aux_sym_1797 → Fin n → ZMod p, AuxNs2909 E → aux_sym_8216 D (γ' ⊓ γ) E ⊞₂ aux_sym_8216 D (γ' - γ) E = aux_sym_8216 D γ' E := fun E hE => by
    rw [← aux_eq_lem_2327 D aux_sym_3843 pb hE, aux_sym_7898]
  have := of_nnreal_lem_227 (aux_lem_16717 D pa) (aux_lem_16717 D pc) (aux_lem_16717 D aux_sym_3843) (aux_lem_16717 D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.aux_decl_574 g), (aux_lem_16717 D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (aux_lem_16717 D hγ').aux_sym_3123 E hE⟩
    (aux_lem_30105 D pc pc fun _ _ => le_rfl) (aux_lem_30105 D aux_sym_3843 aux_sym_3843 fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (aux_sym_10511 hE)]
      exact aux_lem_30105 D aux_sym_3843 hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => aux_eq_lem_3243 D aux_sym_3843 hE) compl (fun E hE => (add _ aux_sym_3843 E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (aux_sym_10511 (aux_lem_3356 hE)), aux_sym_8216, aux_sym_8216, ← (integral_finset_eq_of_zmod_lem pa pa ϱ (aux_lem_17925 (aux_sym_10511 hE) _)).2.1,
      ← (integral_finset_eq_of_zmod_lem (γ' := ϱ • ϱ⁻¹ • (γ - γ')) aux_sym_3843 (fun i => (pa i).smul ϱ) 1 (aux_lem_17925 (aux_sym_10511 hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, aux_sym_8216, aux_sym_8216, (integral_finset_eq_of_zmod_lem pb pa 1 (aux_lem_17925 hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end aux_sym_4249.aux_sym_1256.AuxNs1266
