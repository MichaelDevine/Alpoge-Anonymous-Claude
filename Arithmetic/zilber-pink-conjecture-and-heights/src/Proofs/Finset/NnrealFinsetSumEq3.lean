import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι]
  {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem aux_eq_lem_1560 (hR : AuxNs2081 K dep τ) (β : aux_sym_788 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) = (i : ℕ) + 1 ∧
      aux_sym_363 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
  unfold aux_sym_74 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem finset_sum_lem_9 (u : ℤ) (β : aux_sym_788 dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_step_12771 : aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) = (i : ℕ) + 1) (hb : aux_sym_363 K dep τ (β, false) = .inl (β, i))
    (w : aux_sym_6119 K dep → ℤ) :
    aux_sym_3809 K dep τ u w (aux_sym_363 K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (aux_decl_713 K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, aux_sym_3809, h_step_12771, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [aux_decl_713, Nat.sub_zero]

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

private theorem aux_lem_1250 (hR : AuxNs2081 K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : aux_sym_6119 K dep × K.C → ℤ) :
    aux_sym_805 (aux_sym_3809 K dep τ u) (auxDef_13614 K dep y v) ∘ Prod.map (aux_sym_363 K dep τ) id =
      auxDef_1630 K dep (fun l I => y l I * u ^ aux_sym_74 K τ l)
        (aux_sym_805 (aux_sym_3809 K dep τ u) v ∘ Prod.map (aux_sym_363 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_step_12771, hb⟩ := aux_eq_lem_1560 hR β
    have hsum : ∀ β' : aux_sym_788 dep, ((β', false) : AuxStruct196 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, aux_sym_805, auxDef_1630, finsetSumDef_120, hsum]
    rw [finset_sum_lem_9 u β h_step_12771 hb, finset_sum_lem_9 u β h_step_12771 hb]
    simp only [aux_decl_713, aux_eq_lem_516, aux_lem_11496, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_step_12771]
    simp only [aux_sym_363, aux_sym_3809]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, aux_sym_805, auxDef_1630, finsetSumDef_120, aux_sym_363, aux_sym_3809, aux_eq_lem_11260]
    simp

end AuxNs2764

private theorem aux_exists_lem_486 (hR : AuxNs2081 K dep τ) (u : ℤ) (β : aux_sym_788 dep) :
    ∃ f : (aux_sym_404 K dep → ℤ) → ℤ, ∀ v, aux_sym_3809 K dep τ u v (aux_sym_363 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_step_12771, hb⟩ := aux_eq_lem_1560 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [finset_sum_lem_9 u β h_step_12771 hb, h_step_12771]
  rfl

theorem aux_lem_21858 : auxDef_13706 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : AuxNs2081 K dep τ := hR K dep τ hN hS
  exact ⟨aux_lem_24037 h, fun y v x c => aux_eq_lem_516 y v x c, aux_lem_1250 h,
    aux_exists_lem_486 h⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
