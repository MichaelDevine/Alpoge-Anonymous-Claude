import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs4193

theorem aux_eq_lem_3879 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_6360 a = aux_sym_6360 b) (h2 : aux_sym_9748 a = aux_sym_9748 b) :
    a = b := by
  simp only [aux_sym_6360, aux_sym_9748, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem finset_eq_lem_32 {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem aux_sym_9759 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  exact finset_eq_lem_32 σ (fun i => w (u i))

theorem eq_of_valuation_lem_306 (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  unfold aux_sym_2
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, aux_sym_9759]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact finset_eq_lem_32 _ _

theorem aux_lem_17142 {D : Derivation K F F} {u : Fin 4 → F} (h : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (σ : Perm (Fin 4)) : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, hij⟩ := h.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem aux_lt_lem_393 [CharZero K] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have aux_sym_8036 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.aux_sym_6643 2 := by
    refine aux_eq_lem_3879 ((Valuation.ne_zero_iff _).2 aux_sym_8036) ((Valuation.ne_zero_iff _).2 aux_sym_8036)
      (S.size d 2) ?_
    rw [hc, S.aux_sym_4058]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end AuxNs4193

theorem AuxNs4193 : auxDef_7608 := by
  intro h_step_34248 h_step_3933 aux_sym_1499 hO h_step_18078 K F _ _ _ _ _ D u h_step_2799 S q0 q hb aux_sym_706 hf
  have h0 : S.aux_sym_6643 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases aux_sym_8976 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u
  · by_cases hz : auxDef_5698 D S.aux_sym_6643 u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have aux_sym_5927 := (h_step_34248 K F D u h_step_2799 S.aux_sym_6643 S.δ0 q0 h0 S.aux_sym_1668 aux_sym_706).2.1
      have h_step_23541 := AuxNs4193.aux_lem_17142 h_step_2799 σ
      have h_step_7295 : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [aux_sym_5927 σ]
        exact aux_sym_8976 (σ * τ) E hE
      have hnn : aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_2 D S.aux_sym_6643 (u ∘ σ) := by
        rw [AuxNs4193.eq_of_valuation_lem_306]
        exact hi
      obtain ⟨f, hf1, hf2, h_step_39363⟩ := (h_step_18078 K F D (u ∘ σ) h_step_23541 S q0 q hb aux_sym_706 hf h_step_7295 hnn).1
      refine ⟨f, hf1, fun d => ?_, h_step_39363⟩
      have e := (h_step_34248 K F D u h_step_2799 (S.w d) (S.δ d) (q d) (AuxNs4193.aux_lt_lem_393 S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold AuxNs336 at h ⊢
      rwa [e] at h
    · by_cases ho : auxDef_11970 S.aux_sym_6643 u
      · exact (hO K F D u h_step_2799 S q0 q hb aux_sym_706 hf aux_sym_8976 hz ho).1
      · exact (aux_sym_1499 K F D u h_step_2799 S q0 q hb aux_sym_706 hf aux_sym_8976 hz ho).1
  · exact h_step_3933 K F D u h_step_2799 S q0 q hb aux_sym_706 hf aux_sym_8976

end aux_sym_5167.aux_sym_6426
