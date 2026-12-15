module
public import Proofs.ArtinGalois.PolynomialRingsNs1876MvpolyPolyNe
public import Proofs.PolynomialRings.PolynomialRingsNs1876PolynomialRingsExists
public import Proofs.PolynomialRings.PolynomialRingsNs1876PolynomialRings1404
public import Proofs.MatrixLinear.WittSubspaceNs1084MatrixLinearEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem polynomial_rings_exists_lem_316 (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.IsSumProdExistsPred2 m k (f i)) :
    ∃ g T, IsWittSubspaceLePred192 g P T m k f ∧ CoreArithmeticNs2054 g P m k f := by
  classical
  obtain ⟨𝒞⟩ := WittSubspaceNs1084.prime_exists_lem_56 P m k N f hf
  obtain ⟨T, hT⟩ := polynomial_rings_prop_lem_1020 P P.x P.adjoin_x
  let ι : Type :=
    (Fin 𝒞.convexMeasureDef_460 × Fin 𝒞.sum_eq_lem_2612 × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have h_step_hyp_48964 : IsMatrixLinearEqPred736 P m k u f := polynomial_rings_prop_lem_1404 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := artin_galois_exists_lem_442 P u
  obtain ⟨g₂, hg₂⟩ := artin_galois_exists_lem_442 P fun i => f i / P.matrixDetDef_90 (P.x ∘ T) ^ m
  choose g₃ hg₃ using polynomial_rings_exists_lem_800 P hT
  choose g₄ hg₄ using fun j => polynomial_rings_exists_of_mvpoly_poly_lem_54 (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, h_le_hyp_9182, h_step_hyp_18278⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => artin_galois_prop_lem_3028 (h_le_hyp_9182 b) (hg₃ b),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_18278 j) (hg₄ j)⟩, hN, fun i => artin_galois_prop_lem_1126 hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => artin_galois_prop_lem_1126 hG₁ (hg₁ l), h_step_hyp_48964⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
