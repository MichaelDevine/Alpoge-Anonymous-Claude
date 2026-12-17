module

public import Proofs.Measure.MeasureFilterNnrealEq8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (zmod_bijective_lem_5 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

def zmodPrimeDef_23 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (zmod_bijective_lem_5 n)

theorem eq_of_zmod_lem_326 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    aux_sym_1611 p i ((zmodPrimeDef_23 p n).symm v) = v ⟨i, hi⟩ := by
  simpa [zmodPrimeDef_23] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (zmod_bijective_lem_5 (p := p) n) v) ⟨i, hi⟩

private theorem eq_of_zmod_nnreal_lem_61 (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ (zmodPrimeDef_23 p n).symm ∘ E) = D.aux_sym_2265 (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => eq_of_zmod_lem_326 hi _)

def aux_sym_8216 (D : AuxNs413 W) (γ : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → Fin n → ZMod p) : W.M.F :=
  nnreal_aux_3 D n γ ((zmodPrimeDef_23 p n).symm ∘ E)

variable [W.IsDense] (D : AuxNs413 W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i))
  (hγ' : ∀ i, aux_sym_5666 p (γ' i)) {E E' : aux_sym_1797 → Fin n → ZMod p}

omit [W.IsDense] in
theorem finset_eq_of_zmod_lem {E : aux_sym_1797 → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.aux_sym_2265 (γ i) (fun ω => E ω i) = u i) :
    aux_sym_8216 D γ E = aux_sym_4518 (Finset.range n) u :=
  aux_eq_lem_11186 fun i hi => (eq_of_zmod_nnreal_lem_61 D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem aux_eq_lem_12896 (hE : AuxNs2909 E) : aux_sym_8216 D (fun _ => 1) E = aux_sym_9505 W E := by
  rw [aux_sym_8216, aux_sym_10185 (D := D) (hE.comp (aux_lem_18682 _))]
  unfold aux_sym_9505; congr 2; ext a b; exact (zmodPrimeDef_23 p n).symm.injective.eq_iff

theorem nnreal_mem_lem_3 (hE : AuxNs2909 E) : ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (γ i)) → aux_sym_8216 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_11735, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, h_step_11735, fun γ hγ => (aux_lem_28937 h_step_11735).aux_sym_4518 fun i hi =>
    (eq_of_zmod_nnreal_lem_61 D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem aux_lem_16717 : AuxStruct273 (aux_sym_8216 (n := n) D γ) := by
  have h := of_nnreal_lem_153 (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (aux_lem_18682 _), fun _ hE => h.aux_sym_3123 _ (hE.comp (aux_lem_18682 _))⟩

theorem aux_eq_lem_3243 (hE : AuxNs2909 E) : aux_sym_8216 D γ (fun ω => -E ω) = aux_sym_8216 D γ E := by
  have hc := ((aux_iff_lem_1763 (E := fun α ω => E ω α)).1 hE).1
  refine aux_eq_lem_11186 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [eq_of_zmod_nnreal_lem_61 D γ _ hi, eq_of_zmod_nnreal_lem_61 D γ _ hi]
  simpa [neg_one_mul] using D.aux_sym_303 (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem aux_eq_lem_2327 (hE : AuxNs2909 E) : aux_sym_8216 D (γ + γ') E = aux_sym_8216 D γ E ⊞₂ aux_sym_8216 D γ' E :=
  (integral_finset_eq_of_zmod_lem (D := D) hγ hγ' 0 (hE.comp (aux_lem_18682 _))).1

theorem finset_eq_lem_123 (hE : AuxNs2909 (aux_sym_352 E E')) : aux_sym_8216 D γ E ⊞₂ aux_sym_8216 D γ' E' = aux_sym_4518 (Finset.range n) fun i =>
    D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ (zmodPrimeDef_23 p n).symm ∘ E) ⊞₂
      D.aux_sym_2265 (γ' i) (aux_sym_1611 p i ∘ (zmodPrimeDef_23 p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → aux_sym_1797 → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : AuxNs2909 fun ω α => F α ω := by
    convert hE.comp
      (aux_lem_18682 (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, h_step_11735, mem, -, -⟩ := D.flat hF
  refine aux_sym_8544 h_step_11735 (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [eq_of_zmod_nnreal_lem_61 D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [eq_of_zmod_nnreal_lem_61 D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem aux_lem_30105 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (aux_sym_8216 (n := n) D γ) (aux_sym_8216 D γ') := by
  intro E E' hE
  have aux_sym_5944 : AuxNs2909 fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (aux_lem_18682 (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((aux_iff_lem_1763 (E := fun α ω => (E ω α, E' ω α))).1 aux_sym_5944).1
  rw [finset_eq_lem_123 D hγ hγ' (aux_lem_5798 (aux_lem_10428 hE)), finset_eq_lem_123 D hγ hγ' hE]
  refine aux_eq_lem_11186 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [eq_of_zmod_nnreal_lem_61 D γ _ hi, eq_of_zmod_nnreal_lem_61 D γ' _ hi, eq_of_zmod_nnreal_lem_61 D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem eq_of_nnreal_lem_282 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_step_2350 : ∀ i μ, γ i μ ≤ ϱ) (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E (aux_sym_8216 D γ E' ⊞₂ aux_sym_8216 D γ' fun ω => E ω + E' ω) = aux_sym_8216 D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have h_step_878 : ∀ i, aux_sym_5666 p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, aux_sym_5666 p ((γ' - δ) i) := fun i => (hγ' i).aux_sym_60 (h_step_878 i).1
  have aux_sym_6909 : ∀ i, aux_sym_5666 p ((γ - δ) i) := fun i => (hγ i).aux_sym_60 (h_step_878 i).1
  have pa : ∀ i, aux_sym_5666 p (α i) := fun i => (aux_sym_6909 i).smul ϱ⁻¹
  have pc : ∀ i, aux_sym_5666 p ((1 - α) i) := fun i => (aux_sym_5666.const 1).aux_sym_60 (pa i).1
  have h_step_42058 := aux_sym_10511 hE
  have aux_sym_7377 : ∀ u : aux_sym_1797 → Fin n → ZMod p, AuxNs2909 u →
      aux_sym_8216 D γ' u = aux_sym_8216 D δ u ⊞₂ aux_sym_8216 D (γ' - δ) u := fun u hu => by
    rw [← aux_eq_lem_2327 D h_step_878 pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have aux_sym_2347 : aux_sym_8216 D γ E' = aux_sym_8216 D δ E' ⊞₂ ϱ • aux_sym_8216 D α E' := by
    have hs : ϱ • aux_sym_8216 D α E' = aux_sym_8216 D (ϱ • α) E' :=
      (integral_finset_eq_of_zmod_lem (D := D) pa pa ϱ (h_step_42058.comp (aux_lem_18682 _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← aux_eq_lem_2327 D h_step_878 aux_sym_6909 h_step_42058]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : aux_sym_1797 → Fin n → ZMod p) (hu : AuxNs2909 u) : aux_sym_8216 D α u ⊞₂ aux_sym_8216 D (1 - α) u = aux_sym_9505 W u := by
    rw [← aux_eq_lem_2327 D pa pc hu, ← aux_eq_lem_12896 D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (h_step_2350 i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [aux_sym_2347, aux_sym_7377 _ (aux_sym_10511 (aux_lem_3356 hE))]
  refine of_nnreal_lem_227 (aux_lem_16717 D pa) (aux_lem_16717 D pc) (aux_lem_16717 D h_step_878) (aux_lem_16717 D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (aux_lem_30105 D pc pc fun _ _ => le_rfl)
    (aux_lem_30105 D h_step_878 h_step_878 fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => aux_eq_lem_3243 D h_step_878 hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← aux_sym_7377 _ hu, ← aux_sym_7377 _ (hu.aux_decl_574 g)]; exact (aux_lem_16717 D hγ').eqv g u hu
  · rw [← aux_sym_7377 _ hu]; exact (aux_lem_16717 D hγ').aux_sym_3123 u hu
  · dsimp only; rw [← aux_sym_7377 _ (aux_sym_10511 hu)]; exact aux_lem_30105 D h_step_878 hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, h_step_11735, m⟩ := nnreal_mem_lem_3 D hu
    rw [← compl u hu]; exact (h_step_11735.add _ (m _ pa) _ (m _ pc) _ (m _ h_step_878)).le
  · obtain ⟨𝒦, h_step_11735, m⟩ := nnreal_mem_lem_3 D hu
    rw [← compl u hu, h_step_11735.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (integral_finset_eq_of_zmod_lem (D := D) (j := n) pb pa 0 (hu.comp (aux_lem_18682 (zmodPrimeDef_23 p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change aux_sym_6129 (aux_sym_8216 D (γ' - δ) u) (aux_sym_8216 D α u) = 0 at this
    rw [this, zero_add]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
