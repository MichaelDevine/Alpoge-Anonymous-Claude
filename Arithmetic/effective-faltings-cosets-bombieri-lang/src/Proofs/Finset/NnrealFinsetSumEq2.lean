import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem aux_eq_lem_1560 (hR : AuxNs2081 K dep τ) (β : aux_sym_788 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) = (i : ℕ) + 1 ∧ aux_sym_363 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.aux_sym_9259 (G.aux_sym_788.aux_sym_73 β)).2.1
  unfold aux_sym_74 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem aux_eq_lem_2110 (β : aux_sym_788 dep) : aux_sym_363 K dep τ (β, true) = .inr (β, true) := rfl

theorem aux_eq_lem_516 (y : ι → ℤ) (v : aux_sym_6119 K dep → ℤ) (x : aux_sym_404 K dep) : auxDef_13614 K dep y v (.inl x) = v (.inl x) := by
  simp [auxDef_13614, aux_sym_7135]

theorem aux_lem_11496 (y : ι → ℤ) (v : aux_sym_6119 K dep → ℤ) (β : aux_sym_788 dep) :
    auxDef_13614 K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, true)) := by
  simp [auxDef_13614, aux_sym_7135]

theorem aux_lem_24037 (hR : AuxNs2081 K dep τ) (z : ι → ℤ) (v : aux_sym_6119 K dep → ℤ) :
    aux_sym_7287 K dep τ z v ∘ aux_sym_363 K dep τ = G.aux_sym_53 dep z (v ∘ aux_sym_363 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : aux_sym_788 dep, aux_sym_363 K dep τ (b, false) = aux_sym_363 K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.aux_sym_11033 h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, aux_sym_7287, aux_sym_7135, hinj, G.aux_sym_53, smul_eq_mul]
    simp [aux_eq_lem_2110]
  · have aux_sym_8036 : ∀ b : aux_sym_788 dep, aux_sym_363 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := aux_eq_lem_1560 hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, aux_sym_7287, aux_sym_7135, G.aux_sym_53, aux_eq_lem_2110]
    simp [aux_sym_8036]

theorem aux_lem_1250 (hR : AuxNs2081 K dep τ) (u : ℤ) (y : ι → ℤ) (v : aux_sym_6119 K dep → ℤ) :
    aux_sym_3809 K dep τ u (auxDef_13614 K dep y v) ∘ aux_sym_363 K dep τ =
      G.aux_sym_53 dep (fun l => y l * u ^ aux_sym_74 K τ l) (aux_sym_3809 K dep τ u v ∘ aux_sym_363 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, h_step_12771, hb⟩ := aux_eq_lem_1560 hR β
    simp only [Function.comp_apply, G.aux_sym_53, smul_eq_mul, hb, aux_eq_lem_2110, aux_sym_3809, h_step_12771, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', aux_decl_713, aux_eq_lem_516, aux_lem_11496, Nat.sub_zero]
    ring
  · simp [aux_eq_lem_2110, aux_sym_3809, auxDef_13614, aux_sym_7135, G.aux_sym_53]

theorem aux_exists_lem_486 (hR : AuxNs2081 K dep τ) (u : ℤ) (β : aux_sym_788 dep) :
    ∃ f : (aux_sym_404 K dep → ℤ) → ℤ, ∀ v, aux_sym_3809 K dep τ u v (aux_sym_363 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_step_12771, hb⟩ := aux_eq_lem_1560 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, aux_sym_3809, h_step_12771, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', aux_decl_713, Nat.sub_zero, Function.comp_apply]

theorem aux_lem_21858 : auxDef_13706 := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : AuxNs2081 K dep τ := hR K dep τ hN hS
  exact ⟨aux_lem_24037 h, aux_eq_lem_516, aux_lem_1250 h, aux_exists_lem_486 h⟩

end aux_sym_5167.E.AuxStruct286
