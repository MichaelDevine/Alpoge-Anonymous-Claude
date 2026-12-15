import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.PolynomialRingsNs272ConvexMeasureEq
set_option autoImplicit false
open MvPolynomial
open Sum (inl inr elim)

theorem CanonicalHeights.P.PolynomialRingsNs272.mvpoly_poly_eq_lem (matrixLinearDef_900 : CanonicalHeights.LogStruct6) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ CanonicalHeights.Q) : ∃ C : ℝ, ∀ p : σ → CanonicalHeights.Q, p ∘ u ≠ 0 →
    (∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) → CanonicalHeights.ht p ≤ C + CanonicalHeights.ht (p ∘ u) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (σ →₀ ℕ), ∀ k i, (G k i).support ⊆ D :=
    ⟨Finset.univ.biUnion fun x : σ × ι => (G x.1 x.2).support, fun k i => Finset.subset_biUnion_of_mem (fun x : σ × ι => (G x.1 x.2).support) (Finset.mem_univ (k, i))⟩
  refine ⟨Real.log ((Fintype.card (ι × D) + 1 : ℕ) : ℝ) + CanonicalHeights.ht (CanonicalHeights.mvpoly_poly_eq_lem fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2), fun p hp h => ?_⟩
  have := matrixLinearDef_900 σ ι (Option (σ × ι × D)) p (p ∘ u) (CanonicalHeights.mvpoly_poly_eq_lem fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) 1 1 1 (Fintype.card (ι × D) + 1) one_ne_zero hp
    (fun h0 => one_ne_zero (congrFun h0 none)) (Nat.succ_pos _) fun v => by
      rw [map_one, one_mul, pow_one, pow_one]
      exact CanonicalHeights.P.PolynomialRingsNs272.norm_le_lem_740 v u G D hD (Real.iSup_nonneg fun _ => v.nonneg _)
        (fun k i m => le_ciSup (f := fun o => v (CanonicalHeights.mvpoly_poly_eq_lem (fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) o)) (Finite.bddAbove_range _) (some (k, i, m))) p
        (fun h0 => hp (by rw [h0]; rfl)) h
  rw [Nat.cast_one, one_mul, one_mul] at this
  linarith

theorem CanonicalHeights.P.polynomial_rings_eq_lem_4332 (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (matrixLinearDef_900 : CanonicalHeights.LogStruct6) : CanonicalHeights.IsPolynomialRingsExistsPred454 := by
  intro ι κ _ _ e S hh h0
  let := e.toAlgebra
  obtain ⟨G, hG⟩ := CanonicalHeights.P.PolynomialRingsNs272.matrix_linear_prop_of_matrix_lem (K := CanonicalHeights.Q) S hh h0
  obtain ⟨C1, h1⟩ := CanonicalHeights.P.PolynomialRingsNs272.mvpoly_poly_eq_lem matrixLinearDef_900 (inl : ι → ι ⊕ κ) fun k i => G k (inl i)
  obtain ⟨ArtinGaloisNs674, h2⟩ := CanonicalHeights.P.PolynomialRingsNs272.mvpoly_poly_eq_lem matrixLinearDef_900 (inr : κ → ι ⊕ κ) fun k i => G k (inr i)
  refine ⟨max C1 ArtinGaloisNs674, fun a b s t hs hS => ?_⟩
  obtain ⟨l, convexMeasureDef_642, a0, matrix_linear_eq_lem_4104, h⟩ := hG a b s t hs hS
  have a1 : CanonicalHeights.ht (elim a (l • b)) ≤ C1 + CanonicalHeights.ht a := h1 (elim a (l • b)) a0 fun k c hc => (h k c hc).1
  have a2 : CanonicalHeights.ht (elim a (l • b)) ≤ ArtinGaloisNs674 + CanonicalHeights.ht (l • b) := h2 (elim a (l • b)) (smul_ne_zero convexMeasureDef_642 matrix_linear_eq_lem_4104) fun k c hc => (h k c hc).2
  have a3 : CanonicalHeights.ht a ≤ CanonicalHeights.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) a).2.2.2.2.2.1 fun j => Or.inr ⟨inl j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have polynomial_rings_le_lem_1128 : CanonicalHeights.ht (l • b) ≤ CanonicalHeights.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) (l • b)).2.2.2.2.2.1 fun j => Or.inr ⟨inr j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have polynomial_rings_le_lem_1056 : CanonicalHeights.ht (l • b) = CanonicalHeights.ht b := (hk _ _ (l • b) b).2.1 b ⟨l, convexMeasureDef_642, rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left C1 ArtinGaloisNs674, le_max_right C1 ArtinGaloisNs674]
