import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5959

open Module IntermediateField

theorem aux_le_lem_8031 (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem aux_eq_lem_12866 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (h_step_33362 : finrankLinearMapDef_2) (h_step_28077 : auxDef_145 k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : aux_sym_1962 k ψ m ≤ aux_sym_1962 k ψ M := by
  have hs := (h_step_33362 k K h_step_28077 ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (h_step_33362 : finrankLinearMapDef_2) (h_step_28077 : auxDef_145 k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ aux_sym_1962 k ψ m) (l : ℕ) :
    aux_sym_1962 k φ l ≤ aux_sym_1962 k ψ (m * l) := by
  have hs := (h_step_33362 k K h_step_28077 ψ hψ).2.2.2.1
  have ht := (h_step_33362 k K h_step_28077 φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem aux_eq_lem_1442 (h_step_33362 : finrankLinearMapDef_2) (h_step_28077 : auxDef_145 k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : aux_sym_1962 k (ψ ^ m) l = aux_sym_1962 k ψ (m * l) := by
  have hs := (h_step_33362 k K h_step_28077 ψ hψ).2.2.2.1
  have ht := (h_step_33362 k K h_step_28077 (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, aux_eq_lem_12866, pow_mul]

theorem fin (e : AuxStruct306) (hsep : AuxNs2341) (h_step_33362 : finrankLinearMapDef_2) (h_step_28077 : auxDef_145 k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (aux_sym_1962 k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_step_28077).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (aux_sym_1962 k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (aux_sym_1962 k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono h_step_33362 h_step_28077 hψ (by omega : m ≤ M))

end

theorem aux_decl_21 : auxDef_11099 := by
  intro e hsep h_step_33362 k K _ _ _ _ h_step_28077 ψ m hψ
  have h_step_9358 : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_step_28077).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ h_step_9358
  refine ⟨fin e hsep h_step_33362 h_step_28077 hψ m, fun hm => ?_, fun φ h_step_32964 hφ => ?_⟩
  · have h_step_38366 := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K h_step_28077).1 _ h_step_38366
    obtain ⟨c', hc'⟩ := e.slope k K _ h_step_38366 this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [aux_eq_lem_1442 h_step_33362 h_step_28077 hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := aux_le_lem_8031 (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := aux_le_lem_8031 (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K h_step_28077).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := aux_le_lem_8031 (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep h_step_33362 h_step_28077 hψ (m * l)
      have h0 : finrank k (aux_sym_1962 k φ l) ≤ finrank k (aux_sym_1962 k ψ (m * l)) :=
        Submodule.finrank_mono (comp h_step_33362 h_step_28077 hψ hφ h_step_32964 l)
      have h_step_51736 : (finrank k (aux_sym_1962 k φ l) : ℤ) ≤ finrank k (aux_sym_1962 k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end AuxNs5959

theorem AuxNs5959 : auxDef_11099 := AuxNs5959.aux_decl_21

end aux_sym_5167.AuxNs2369
