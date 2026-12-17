import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.MvPolynomial.MvpolyPolySubmoduleNonempty
set_option autoImplicit false
open MvPolynomial
open Sum (inl inr elim)

theorem aux_sym_3085.P.aux_sym_1043.aux_sym_62 (aux_sym_6360 : aux_sym_3085.auxDef_1208) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ aux_sym_3085.Q) : ∃ C : ℝ, ∀ p : σ → aux_sym_3085.Q, p ∘ u ≠ 0 →
    (∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) → aux_sym_3085.ht p ≤ C + aux_sym_3085.ht (p ∘ u) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (σ →₀ ℕ), ∀ k i, (G k i).support ⊆ D :=
    ⟨Finset.univ.biUnion fun x : σ × ι => (G x.1 x.2).support, fun k i => Finset.subset_biUnion_of_mem (fun x : σ × ι => (G x.1 x.2).support) (Finset.mem_univ (k, i))⟩
  refine ⟨Real.log ((Fintype.card (ι × D) + 1 : ℕ) : ℝ) + aux_sym_3085.ht (aux_sym_3085.aux_sym_62 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2), fun p hp h => ?_⟩
  have := aux_sym_6360 σ ι (Option (σ × ι × D)) p (p ∘ u) (aux_sym_3085.aux_sym_62 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) 1 1 1 (Fintype.card (ι × D) + 1) one_ne_zero hp
    (fun h0 => one_ne_zero (congrFun h0 none)) (Nat.succ_pos _) fun v => by
      rw [map_one, one_mul, pow_one, pow_one]
      exact aux_sym_3085.P.aux_sym_1043.aux_sym_6827 v u G D hD (Real.iSup_nonneg fun _ => v.nonneg _)
        (fun k i m => le_ciSup (f := fun o => v (aux_sym_3085.aux_sym_62 (fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) o)) (Finite.bddAbove_range _) (some (k, i, m))) p
        (fun h0 => hp (by rw [h0]; rfl)) h
  rw [Nat.cast_one, one_mul, one_mul] at this
  linarith

theorem aux_sym_3085.P.aux_sym_6591 (hk : aux_sym_3085.aux_sym_7685) (aux_sym_6360 : aux_sym_3085.auxDef_1208) : aux_sym_3085.auxDef_12418 := by
  intro ι κ _ _ e S hh h0
  let := e.toAlgebra
  obtain ⟨G, hG⟩ := aux_sym_3085.P.aux_sym_1043.aux_sym_216 (K := aux_sym_3085.Q) S hh h0
  obtain ⟨C1, h1⟩ := aux_sym_3085.P.aux_sym_1043.aux_sym_62 aux_sym_6360 (inl : ι → ι ⊕ κ) fun k i => G k (inl i)
  obtain ⟨aux_sym_2246, h2⟩ := aux_sym_3085.P.aux_sym_1043.aux_sym_62 aux_sym_6360 (inr : κ → ι ⊕ κ) fun k i => G k (inr i)
  refine ⟨max C1 aux_sym_2246, fun a b s t hs hS => ?_⟩
  obtain ⟨l, aux_sym_7933, a0, aux_sym_3389, h⟩ := hG a b s t hs hS
  have a1 : aux_sym_3085.ht (elim a (l • b)) ≤ C1 + aux_sym_3085.ht a := h1 (elim a (l • b)) a0 fun k c hc => (h k c hc).1
  have a2 : aux_sym_3085.ht (elim a (l • b)) ≤ aux_sym_2246 + aux_sym_3085.ht (l • b) := h2 (elim a (l • b)) (smul_ne_zero aux_sym_7933 aux_sym_3389) fun k c hc => (h k c hc).2
  have a3 : aux_sym_3085.ht a ≤ aux_sym_3085.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) a).2.2.2.2.2.1 fun j => Or.inr ⟨inl j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have aux_sym_6438 : aux_sym_3085.ht (l • b) ≤ aux_sym_3085.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) (l • b)).2.2.2.2.2.1 fun j => Or.inr ⟨inr j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have aux_sym_6135 : aux_sym_3085.ht (l • b) = aux_sym_3085.ht b := (hk _ _ (l • b) b).2.1 b ⟨l, aux_sym_7933, rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left C1 aux_sym_2246, le_max_right C1 aux_sym_2246]
