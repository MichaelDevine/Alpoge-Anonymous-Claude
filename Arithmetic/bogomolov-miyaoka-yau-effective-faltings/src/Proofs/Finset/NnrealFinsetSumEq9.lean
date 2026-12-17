import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι]
  {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem aux_eq_lem_16096 (β : aux_sym_788 dep) : aux_sym_363 K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.aux_sym_788.aux_sym_73 β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show aux_decl_713 K dep τ β (top K τ (G.aux_sym_788.aux_sym_73 β)) = _
  rw [hc, aux_decl_713, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem finset_sum_lem_9 (u : ℤ) (β : aux_sym_788 dep) (w : aux_sym_6119 K dep → ℤ) :
    aux_sym_3809 K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.aux_sym_788.aux_sym_73 β)),
      u ^ (top K τ (G.aux_sym_788.aux_sym_73 β) - (k + 1)) * w (aux_decl_713 K dep τ β (k + 1))) + u ^ top K τ (G.aux_sym_788.aux_sym_73 β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

section AuxNs2764
variable [DecidableEq ι]

private theorem aux_eq_lem_516 (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ) (x : aux_sym_404 K dep)
    (c : K.C) :
    auxDef_13614 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [auxDef_13614, finsetSumDef_120]

private theorem aux_lem_11496 (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ)
    (β : aux_sym_788 dep) (c : K.C) :
    auxDef_13614 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.aux_sym_788.aux_sym_73 β) c * v (.inr (β, true), ∅) := by
  simp [auxDef_13614, finsetSumDef_120]

private theorem aux_eq_lem_11260 (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ)
    (β : aux_sym_788 dep) (c : K.C) :
    auxDef_13614 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [auxDef_13614, finsetSumDef_120]

private theorem aux_lem_24037 (hR : AuxNs2081 K dep τ) (z : ι → K.C → ℤ)
    (v : aux_sym_6119 K dep × K.C → ℤ) :
    aux_sym_7287 K dep τ z v ∘ Prod.map (aux_sym_363 K dep τ) id =
      auxDef_1630 K dep z (v ∘ Prod.map (aux_sym_363 K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, aux_sym_7287, auxDef_1630, finsetSumDef_120, hR.aux_sym_11033.eq_iff]
  rfl

private theorem aux_lem_1250 (u : ℤ) (y : ι → K.C → ℤ) (v : aux_sym_6119 K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    finsetDef_372 (aux_sym_3809 K dep τ u) (auxDef_13614 K dep y v) ∘ Prod.map (aux_sym_363 K dep τ) id =
      auxDef_1630 K dep (fun l I => y l I * u ^ top K τ l) (finsetDef_372 (aux_sym_3809 K dep τ u) v ∘ Prod.map (aux_sym_363 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : aux_sym_788 dep, ((β', false) : AuxStruct196 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, finsetDef_372, auxDef_1630, finsetSumDef_120, hsum, aux_eq_lem_16096, finset_sum_lem_9,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, aux_decl_713, aux_eq_lem_516, aux_lem_11496, aux_sym_363, aux_sym_3809]
      ring
    · simp [hc, aux_eq_lem_516, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, finsetDef_372, auxDef_1630, finsetSumDef_120, aux_sym_363, aux_sym_3809, aux_eq_lem_11260]
    simp

end AuxNs2764

theorem aux_lem_21858 : auxDef_13706 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : AuxNs2081 K dep τ := hR K dep τ hN hS
  exact ⟨aux_lem_24037 h, fun y v x c => aux_eq_lem_516 y v x c, aux_lem_1250, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.aux_sym_788.aux_sym_73 β)), u ^ (top K τ (G.aux_sym_788.aux_sym_73 β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.aux_sym_788.aux_sym_73 β) - (k + 1))), fun v => aux_eq_lem_16096 (K := K) (τ := τ) β ▸ finset_sum_lem_9 u β v⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
