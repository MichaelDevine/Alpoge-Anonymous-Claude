module
public import Proofs.NumberField.NumberFieldPolyRingHom5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField

def AuxNs5010 (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) {α : Type}
    [Fintype α] (e : α → K) (m n : ℕ) (w : K) : Prop :=
  ∃ c : (Fin m → α) → F, (∀ τ, (auxDef_6454 F J).size (c τ) ≤ n) ∧ w = ∑ τ, c τ • ∏ l, e (τ l)

namespace AuxNs5010

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m m' n n' : ℕ} {w w' : K}

theorem mono (h : AuxNs5010 F J e m n w) (hn : n ≤ n') : AuxNs5010 F J e m n' w := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, fun τ => (hc τ).trans hn, hw⟩

theorem aux_sym_7810 (a : α) : AuxNs5010 F J e 1 n (e a) := by
  classical
  refine ⟨fun τ => if τ 0 = a then 1 else 0, fun τ => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp

theorem aux_decl_186 {l : α → ℕ} (hl : ∀ a, l a ≤ n) : AuxNs5010 F J e 1 n (∑ a, (l a : K) * e a) := by
  refine ⟨fun τ => (l (τ 0) : F), fun τ => ((auxDef_6454 F J).aux_le_lem_1983 _).trans (hl _), ?_⟩
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

theorem mul (h : AuxNs5010 F J e m n w) (h' : AuxNs5010 F J e m' n' w') :
    AuxNs5010 F J e (m + m') (n + n') (w * w') := by
  obtain ⟨c₁, hc₁, rfl⟩ := h
  obtain ⟨c₂, hc₂, rfl⟩ := h'
  refine ⟨fun τ => c₁ (fun i => τ (Fin.castAdd m' i)) * c₂ (fun i => τ (Fin.natAdd m i)), fun τ =>
    ((auxDef_6454 F J).aux_sym_9371 _ _).trans (add_le_add (hc₁ _) (hc₂ _)), ?_⟩
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m m') _ _ fun p => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Fin.prod_univ_add]
  rw [smul_mul_smul_comm]

theorem pow (h : AuxNs5010 F J e 1 n w) (k : ℕ) : AuxNs5010 F J e k (k * n) (w ^ k) := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun _ => by simp, by simp⟩
  | succ k ih =>
    have := ih.mul h
    rw [← pow_succ, ← Nat.succ_mul] at this
    exact this

theorem smul {c : F} (h : AuxNs5010 F J e m n w) (hc : (auxDef_6454 F J).size c ≤ n') :
    AuxNs5010 F J e m (n' + n) (c • w) := by
  obtain ⟨c₀, hc₀, rfl⟩ := h
  refine ⟨fun τ => c * c₀ τ, fun τ => ((auxDef_6454 F J).aux_sym_9371 _ _).trans (add_le_add hc (hc₀ τ)), ?_⟩
  simp only [Finset.smul_sum, mul_smul]

theorem aux_sym_39 {β : Type*} {s : Finset β} {u : β → K} (hu : ∀ a ∈ s, AuxNs5010 F J e m n (u a)) :
    AuxNs5010 F J e m (s.card * (n + 1)) (∑ a ∈ s, u a) := by
  have key : ∀ a, ∃ c : (Fin m → α) → F, a ∈ s →
      (∀ τ, (auxDef_6454 F J).size (c τ) ≤ n) ∧ u a = ∑ τ, c τ • ∏ l, e (τ l) := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨c, hc, hw⟩ := hu a ha
      exact ⟨c, fun _ => ⟨hc, hw⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose c hc using key
  refine ⟨fun τ => ∑ a ∈ s, c a τ, fun τ => (auxDef_6454 F J).aux_lem_18012 fun a ha => (hc a ha).1 τ, ?_⟩
  rw [Finset.sum_congr rfl fun a ha => (hc a ha).2, Finset.sum_comm]
  simp only [Finset.sum_smul]

end AuxNs5010

end aux_sym_5167.aux_sym_3096
