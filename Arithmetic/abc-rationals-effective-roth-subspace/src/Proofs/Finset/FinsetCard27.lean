import Proofs.MvPolynomial.MvpolyMatrixDet176

namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_9190.AuxNs4048
open Fintype (card)

namespace AuxNs1189

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def aux_decl_109 (κ : AuxStruct121 σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem aux_injective_lem_226 : Function.Injective (aux_decl_109 : AuxStruct121 σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [aux_decl_109, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def finsetDef_202 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem aux_mem_lem_2623 {W : ℕ} {κ : AuxStruct121 σ s s' r} (h : κ.auxDef_3529 W) :
    aux_decl_109 κ ∈ finsetDef_202 σ s s' r W := by
  simp only [finsetDef_202, aux_decl_109, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
    Finset.mem_Icc, true_and, and_true]
  intro l
  have := h.1 l
  omega

theorem card_le_lem_68 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_le_lem_232 (W : ℕ) : (finsetDef_202 σ s s' r W).card ≤ auxDef_6097 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_step_32804 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_step_32804, Finset.prod_const, Finset.card_univ, hN]
  simp only [finsetDef_202, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_le_lem_68 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold auxDef_6097
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end AuxNs1189

open AuxNs1189 in
theorem aux_lem_2955 : AuxNs1189 := by
  intro σ _ _ s s' r W
  have hsub : aux_decl_109 '' {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W} ⊆ ↑(finsetDef_202 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact aux_mem_lem_2623 hκ
  have hinj : Set.InjOn aux_decl_109 {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W} := aux_injective_lem_226.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (aux_decl_109 '' {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W}).ncard ≤
        (↑(finsetDef_202 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (finsetDef_202 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ auxDef_6097 (card σ + r) s' W := card_le_lem_232 W

end aux_sym_4781.aux_sym_9190.AuxNs207
