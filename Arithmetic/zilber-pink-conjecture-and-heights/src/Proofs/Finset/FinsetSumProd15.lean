module

public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, aux_sym_1797 → Λ α}

open Classical in
theorem aux_lem_33519 (hT : AuxNs2970 T) {Δ : σ → Type} {A : ∀ α, aux_sym_1797 → Δ α}
    (hA : ∀ α, auxDef_10189 (A α) (T α)) : AuxNs2970 A := by
  refine ⟨fun α => (hT.1 α).aux_decl_1006 (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.aux_decl_151 hT.1
  have e1 : aux_sym_297 (fun ω => ∀ α, A α ω = c α) = aux_sym_297 (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine aux_eq_lem_4678 fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : aux_sym_297 (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, aux_sym_297 (fun ω => T α ω = v α) := by
    rw [aux_eq_lem_12531 hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact aux_eq_lem_4678 fun ω => funext_iff
  have aux_sym_7858 : ∀ α, aux_sym_297 (fun ω => A α ω = c α) = ∑ u ∈ S α, aux_sym_297 (fun ω => T α ω = u) := by
    intro α
    rw [aux_eq_lem_4678 fun ω => hS α ω]
    rw [aux_eq_lem_12531 (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => aux_sym_7858 α, Finset.prod_univ_sum]

theorem aux_lem_22004 (hT : AuxNs2970 T) {Δ Δ' : σ → Type} {A : ∀ α, aux_sym_1797 → Δ α} {B : ∀ α, aux_sym_1797 → Δ' α}
    (hA : ∀ α, auxDef_10189 (A α) (T α)) (hB : ∀ α, auxDef_10189 (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, auxDef_10189 (aux_sym_352 (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := aux_lem_33519 hT hA
  have aux_sym_6562 := aux_lem_33519 hT hB
  have h_step_20903 := aux_lem_33519 hT hAB
  refine ⟨Loc.aux_decl_151 iA.1, Loc.aux_decl_151 aux_sym_6562.1, fun a b => ?_⟩
  have e1 : aux_sym_297 (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      aux_sym_297 (fun ω => ∀ α, aux_sym_352 (A α) (B α) ω = (a α, b α)) := by
    refine aux_eq_lem_4678 fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, aux_sym_352]
    exact forall_and.symm
  have e2 : aux_sym_297 (fun ω => (fun α => A α ω) = a) = aux_sym_297 (fun ω => ∀ α, A α ω = a α) :=
    aux_eq_lem_4678 fun ω => funext_iff
  have aux_sym_7858 : aux_sym_297 (fun ω => (fun α => B α ω) = b) = aux_sym_297 (fun ω => ∀ α, B α ω = b α) :=
    aux_eq_lem_4678 fun ω => funext_iff
  rw [e1, e2, aux_sym_7858, h_step_20903.2, iA.2, aux_sym_6562.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine aux_eq_lem_4678 fun ω => ?_
  simp only [aux_sym_352, Prod.mk.injEq]

theorem aux_lem_32021 {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : aux_sym_1797 → Λ₀}
    (hM : AuxNs2909 M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := aux_lem_17925 hM e
  have h' : AuxNs2909 (aux_sym_352 (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [aux_sym_352] using h
  exact (aux_sym_3104.1 h').2.2

theorem aux_lem_29309 {Γ₀ h_step_54303 : Type} (c : Γ₀) {B : aux_sym_1797 → h_step_54303} (hB : Loc B) : Indep (fun _ : aux_sym_1797 => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [aux_eq_lem_2827 (A := fun _ : aux_sym_1797 => c = c) fun _ => rfl, one_mul]
    exact aux_eq_lem_4678 fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [aux_eq_zero_lem_86 (A := fun _ : aux_sym_1797 => c = a) fun _ => h, zero_mul]
    exact aux_eq_zero_lem_86 fun ω h' => h h'.1

theorem aux_lem_31417 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j} {Z' : ∀ j, aux_sym_1797 → Δ j}
    (hP : AuxNs2970 fun j => aux_sym_352 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    AuxNs2970 (fun x : ι ⊕ ι => Sum.rec (motive := fun x => aux_sym_1797 → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : aux_sym_297 (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => aux_sym_1797 → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        aux_sym_297 (fun ω => ∀ j, aux_sym_352 (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine aux_eq_lem_4678 fun ω => ?_
      simp only [Sum.forall, aux_sym_352]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (aux_eq_lem_4678 fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end aux_sym_9833
