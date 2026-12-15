module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.ArtinGalois.CoreArithmeticNs144Trans
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolySuppPart5

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.CoreArithmeticNs144
open Fintype (card)

private def IsArtinGaloisLtPred50 {E : ArtinGaloisNs758} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem polynomial_rings_lt_lem_234 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem artin_galois_le_lem_2676 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem combinatorics_graph_prop_lem_44 {E : ArtinGaloisNs758} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : IsPolynomialRingsPropPred6 E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    IsPolynomialRingsPropPred6 E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (artin_galois_prop_lem_3028 hg hs)

private theorem artin_galois_prop_lem_2170 {E : ArtinGaloisNs758} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.ConvexMeasureNs1988 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : AlgOfSize m E.y (IsArtinGaloisLtPred50 c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact artin_galois_prop_lem_3028 (by omega) (hF.2.2 i)
  · exact artin_galois_prop_lem_3028 (by omega) (PolynomialRingsNs10.PolynomialRingsNs930.combinatorics_graph_prop_lem_1190 E.y j)

private theorem artin_galois_prop_lem_1240 {E : ArtinGaloisNs758} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.ConvexMeasureNs1988 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.ConvexMeasureNs1988 m (IsArtinGaloisLtPred50 c s) := by
  refine ⟨hF.1.trans (by omega), ?_, artin_galois_prop_lem_2170 hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem artin_galois_eq_lem_7034 {E : ArtinGaloisNs758} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.ConvexMeasureNs1988 g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.ConvexMeasureNs1988 m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (IsArtinGaloisLtPred50 c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact artin_galois_prop_lem_3028 (by omega) (PolynomialRingsNs10.PolynomialRingsNs930.combinatorics_graph_prop_lem_1190 E.y a)
    · exact artin_galois_prop_lem_2170 hF hm s l

private theorem artin_galois_le_lem_3016 {E : ArtinGaloisNs758} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (IsArtinGaloisLtPred50 c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem artin_galois_le_lem_3178 {E : ArtinGaloisNs758} {γ : Type} (c : γ → E.K) :
    gen (IsArtinGaloisLtPred50 c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem artin_galois_le_lem_2034 {E : ArtinGaloisNs758} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (IsArtinGaloisLtPred50 c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (IsArtinGaloisLtPred50 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem artin_galois_le_lem_1236 {E : ArtinGaloisNs758} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (IsArtinGaloisLtPred50 c s)) (E.y a)) :
    gen (IsArtinGaloisLtPred50 c (insert a s)) ≤ IsArtinGaloisIffPred98 (gen (IsArtinGaloisLtPred50 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact artin_galois_le_lem_754 _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact artin_galois_iff_lem_476.2 ha
    · exact artin_galois_le_lem_754 _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem artin_galois_prop_lem_1890 {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : AlgOfSize g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact h_ne_zero_hyp_280 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using mvpoly_poly_coeff_eq_lem_106))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem artin_galois_eq_lem_9454 : IsPolynomialRingsEqPred464 := by
  intro G G' matrix_eq_zero_lem_168 hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hlt : ∀ x, x < G x := polynomial_rings_lt_lem_234 hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        IsPolynomialRingsPropPred6 E O strict D₁ (gen (IsArtinGaloisLtPred50 c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, combinatorics_graph_prop_lem_44 hB (artin_galois_le_lem_3178 c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ h_step_hyp_53872 hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have h_le_hyp_8414 : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, h_le_hyp_11480, hB₁⟩ := ih (G (G ℓ)) (h_step_hyp_53872.trans (h1.trans h2)) h_le_hyp_8414
      by_cases halg : IsAlgebraic (gen (IsArtinGaloisLtPred50 c s)) (E.y a)
      · refine ⟨D₁, h_le_hyp_11480, ?_⟩
        have hC := hA E O ℓ _ (IsArtinGaloisLtPred50 c s) hq (artin_galois_prop_lem_1240 hF h_step_hyp_53872 s) strict D₁ (combinatorics_graph_prop_lem_44 hB₁ le_rfl h2)
        exact combinatorics_graph_prop_lem_44 hC (fun x hx => artin_galois_iff_lem_476.1 (artin_galois_le_lem_1236 c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (IsArtinGaloisLtPred50 c s) hq (artin_galois_prop_lem_1240 hF (h_step_hyp_53872.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, h_le_hyp_440, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (IsArtinGaloisLtPred50 c s))
          (artin_galois_eq_lem_7034 hF h_step_hyp_53872 ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (h_le_hyp_440 x (artin_galois_le_lem_3016 c s hx)).trans (h_le_hyp_11480 x hx),
          combinatorics_graph_prop_lem_44 hB₂ (artin_galois_le_lem_2034 c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := artin_galois_le_lem_2676 hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have h_step_hyp_53004 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := artin_galois_le_lem_2676 hG g
          simp only [Function.iterate_one] at h_step_hyp_53004
          omega)
      _ = jump G g := rfl
      _ ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g
  obtain ⟨D₁, h_le_hyp_11480, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (IsArtinGaloisLtPred50 c Finset.univ) hq (artin_galois_prop_lem_1240 hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, h_le_hyp_11480, fun f _ hf => hC f ?_ (artin_galois_prop_lem_3028 (by omega) hf)⟩
  exact artin_galois_prop_lem_1890
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
