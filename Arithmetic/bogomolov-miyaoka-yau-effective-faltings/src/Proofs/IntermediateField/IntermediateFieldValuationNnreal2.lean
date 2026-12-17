import Proofs.IntermediateField.IntermediateFieldValuationSubmodule5
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module
open scoped NNReal

theorem aux_lem_3353 : auxDef_544 := by
  intro hP hD hH hI hM hV hT F M _ _ _ _ _ r x hx
  obtain ⟨I, L⟩ := hI F M r x hx
  obtain ⟨X, aux_sym_768, aux_sym_7779⟩ := hM F M _ x hx
  have ex : ∀ φ, ∃ A : Finset M, φ ∈ Cone F → AuxNs6264 F A ∧ aux_decl_224 id A = φ := fun φ => by
    by_cases h : φ ∈ Cone F (M := M)
    exacts [h.imp fun _ e _ => e, ⟨∅, fun e => absurd e h⟩]
  choose rep hr using ex
  have cone : AuxStruct5 (Cone F (M := M)) (aux_sym_7037 F) :=
    ⟨by
      rintro _ ⟨A, a, rfl⟩ _ ⟨B, -, rfl⟩
      obtain ⟨S, s, -, e⟩ := hP M A B
      exact ⟨S, a.mono s, e⟩, by
      rintro _ ⟨A, -, rfl⟩
      exact aux_sym_7037.aux_mem_lem_7 (le_of_finset_lem_35 _ _), aux_sym_7037.aux_mem_lem_7 le_rfl, fun _ a _ b => aux_sym_7037.add a b⟩
  have inter : Inter (Cone F (M := M)) (aux_sym_7037 F) fun A => (I (rep ∘ A) : ℝ) :=
    { cone with
      symm := fun σ A => congrArg _ (L.symm σ (rep ∘ A))
      pos := fun A h => Nat.cast_pos.2 (L.pos _ fun j => (hr _ (h j)).1)
      add := fun A h B b B' b' => by
        obtain ⟨η, γ, e, -, c⟩ := L.aux_sym_5632 (rep ∘ A) fun j => (hr _ (h j)).1
        have s := cone.aux_sym_10502 B b B' b'
        simp only [Fin.comp_cons]
        rw [c _ (hr _ s).1, c _ (hr _ b).1, c _ (hr _ b').1,
          (hH F M η e).1 (rep B) (rep B') _ (by rw [(hr _ s).2, (hr _ b).2, (hr _ b').2]), mul_add]
      mono := fun A h B b B' b' d => by
        obtain ⟨η, γ, e, g, c⟩ := L.aux_sym_5632 (rep ∘ A) fun j => (hr _ (h j)).1
        simp only [Fin.comp_cons]
        rw [c _ (hr _ b).1, c _ (hr _ b').1]
        exact mul_le_mul_of_nonneg_left ((hH F M η e).2 _ _ (by rwa [(hr _ b).2, (hr _ b').2])) g.le }
  have diag : ∀ A : Valuation M ℝ≥0 → ℝ, rep ∘ (Fin.cons A fun _ => A : Fin (r + 1) → _) = fun _ => rep A :=
    fun A => funext fun j => Fin.cases rfl (fun _ => rfl) j
  refine ⟨_, aux_decl_224 id X, ⟨hT _ _ _ r _ inter, ⟨X, aux_sym_768, rfl⟩, ?_, fun A a B b θ t0 t1 n₀ => ?_⟩, fun φ h => ?_⟩
  · rintro _ ⟨A, a, rfl⟩ _ ⟨B, -, rfl⟩
    exact hD F M A B a
  · simp only [diag] at t1 ⊢
    rw [Fin.comp_cons] at t1
    obtain ⟨n, hn, e, A', a', e', H⟩ := hV F M r I L X _ _ aux_sym_768 aux_sym_7779 (hr _ a).1 (hr _ b).1 θ t0 t1 n₀
    rw [(hr _ a).2, (hr _ b).2] at e e'
    exact ⟨n, hn, e, _, ⟨A', a', rfl⟩, e', H _ (hr _ ⟨A', a', rfl⟩).1 (hr _ ⟨A', a', rfl⟩).2⟩
  · obtain ⟨η, γ, e, g, c⟩ := L.aux_sym_5632 (fun _ => rep φ) fun _ => (hr _ h).1
    refine ⟨η, γ, e, g, fun B b => ?_⟩
    have s := hr _ ⟨B, b, rfl⟩
    simp only [Fin.comp_cons]
    refine (c _ s.1).trans (congrArg _ (le_antisymm ((hH F M η e).2 _ _ ?_) ((hH F M η e).2 _ _ ?_))) <;>
    · rw [s.2, sub_self]
      exact cone.zero

end aux_sym_5167.AuxNs727.AuxNs266
