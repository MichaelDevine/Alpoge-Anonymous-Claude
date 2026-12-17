module
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

def auxDef_10455 (n' : ℕ) (ℓ : ℕ → aux_sym_1797 → ℤ) (j : ℕ) : aux_sym_1797 → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def zmodDef_5 (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem aux_lem_19417 {n' : ℕ} {ℓ : ℕ → aux_sym_1797 → ℤ} {j : ℕ} (hj : j < n') :
    auxDef_10189 (aux_sym_352 (ℓ j) (auxDef_10455 n' ℓ (j + 1))) (auxDef_10455 n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [auxDef_10455, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [auxDef_10455] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem of_zmod_lem_250 {Q : ℕ} [NeZero Q] (Y : aux_sym_1797 → ZMod Q) : auxDef_10189 Y (aux_sym_1850 Y) := by
  intro ω ω' h
  simp only [aux_sym_1850, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem zmod_le_lem_23 (n' m : ℕ) [NeZero m] (ℓ : ℕ → aux_sym_1797 → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : aux_sym_1797 → ZMod Q), AuxNs2909 Y ∧ ℓ j = aux_sym_1850 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (auxDef_10455 n' ℓ (j + 1))) :
    ∃ G : aux_sym_1797 → (Fin n' → ZMod m), AuxNs2909 G ∧ ∀ j : Fin n', aux_sym_297 (fun ω => G ω j ≠ aux_sym_4713 m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (auxDef_10455 n' ℓ j) := by
    intro j hj
    exact Loc.aux_decl_151 fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : aux_sym_1797 → (Fin j → ZMod m), AuxNs2909 G ∧ Indep G (auxDef_10455 n' ℓ j) ∧
      ∀ i : Fin j, aux_sym_297 (fun ω => G ω i ≠ aux_sym_4713 m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨AuxNs325.aux_lem_10750 _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [aux_sym_1069.aux_eq_lem_2827 fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (AuxNs325.aux_lem_29309 (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, h_step_38913, h_step_28050, h_step_23409⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, h_step_21911, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (aux_sym_352 (ℓ j) (auxDef_10455 n' ℓ (j + 1))) :=
      h_step_28050.mono (fun _ _ h => h) (aux_lem_19417 (by omega))
    obtain ⟨h2, h3⟩ := Indep.aux_lem_58 h1 (hI j (by omega))
    have h_step_32810 : auxDef_10189 Y (ℓ j) := by rw [hℓ]; exact of_zmod_lem_250 Y
    have h4 : Indep Y (aux_sym_352 G (auxDef_10455 n' ℓ (j + 1))) := h3.mono h_step_32810 (fun _ _ h => h)
    obtain ⟨E, h_step_50981, h_step_53596, h_step_42209⟩ : ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E (aux_sym_352 G (auxDef_10455 n' ℓ (j + 1))) ∧
        aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (ℓ j) ω) ≤ ε j := by
      by_cases h_step_40041 : m ≤ Q
      · obtain ⟨E, aux_sym_3604, hu, hi, hp⟩ := aux_lem_18055 h_step_40041 h_step_21911 h4
        refine ⟨E, (aux_sym_3104.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (AuxNs325.aux_le_lem_3747 fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [aux_sym_1850]
      · obtain ⟨E, h_step_50981, h_step_53596⟩ := aux_lem_9289 (ZMod m) h4.2.1
        refine ⟨E, h_step_50981, h_step_53596, le_trans (AuxNs325.aux_sym_607 _) ?_⟩
        have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ h_step_18664, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp h_step_40041))
        linarith
    have hGE : Indep G E := (h_step_53596.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => zmodDef_5 j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact aux_sym_1069.aux_lem_17925 (aux_sym_3104.mpr ⟨h_step_38913, h_step_50981, hGE⟩) (zmodDef_5 j m)
    · have h5 : Indep G (auxDef_10455 n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨aux_sym_10106, -⟩ := Indep.aux_lem_58 h_step_53596 h5
      refine aux_sym_10106.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [zmodDef_5, Fin.snoc_last] using h_step_42209
      · simpa [zmodDef_5, Fin.snoc_castSucc] using h_step_23409 i
end aux_sym_9833
