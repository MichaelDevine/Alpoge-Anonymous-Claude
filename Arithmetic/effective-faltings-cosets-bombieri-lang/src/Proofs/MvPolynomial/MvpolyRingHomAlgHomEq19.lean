module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq10

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2694
open aux_sym_5167.V.aux_sym_7037 MvPolynomial AuxNs3590

theorem aux_eq_lem_1839 {E n : Type} [CommRing E] (τ : E →+* E) {V : Finset E} (hτ : ∀ t ∈ V, τ t = t)
    {q : MvPolynomial n E} (hq : ∀ α, q.coeff α ∈ V) : map τ q = q := by
  ext α
  rw [coeff_map, hτ _ (hq α)]

theorem aeval_eq_zero_of_mvpoly_lem_43 {E L n : Type} [Field E] [Field L] [Algebra E L] {s : Finset (MvPolynomial n E)}
    {V : Finset E} (hV : ∀ q ∈ s, ∀ α, q.coeff α ∈ V) {b : n → L}
    (hs : ∀ (L' : Type) [Field L'] [Algebra E L'] (x : n → L'), (∀ q ∈ s, aeval x q = 0) ↔ AuxNs2546 E b x)
    (τ : E →+* E) (hτ : ∀ t ∈ V, τ t = t) (q : MvPolynomial n E) (hq : aeval b q = 0) :
    aeval b (map τ q) = 0 := by
  have e : ∀ p : MvPolynomial n E,
      @aeval E L n _ _ ((algebraMap E L).comp τ).toAlgebra b p = aeval b (map τ p) := fun p => by
    show eval₂ ((algebraMap E L).comp τ) b p = _
    rw [aeval_def, eval₂_map]
  have hb : ∀ p ∈ s, aeval b p = 0 := (hs L b).2 fun p hp => hp
  have h := (@hs L _ ((algebraMap E L).comp τ).toAlgebra b).1 fun p hp => by
    rw [e, aux_eq_lem_1839 τ hτ (hV p hp)]
    exact hb p hp
  rw [← e]
  exact h q hq

theorem aeval_iff_of_mvpoly_lem_12 {S : AuxNs1802} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.AuxStruct13 L} {x : Fin (S.r + 1) → L} (h : P.AuxNs346 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := AuxStruct13.AuxNs346.aux_sym_7477 (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩) h
  exact ⟨fun h0 => this.1 (fun _ => h0) (), fun h0 => this.2 (fun _ => h0) ()⟩

theorem alg_hom_finset_iff_lem_2 {G : ℕ → ℕ} (aux_sym_8237 : mvpolyFinsetCardDef_9 G) {S : AuxNs1802} {m : ℕ} {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.AuxStruct13 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.AuxNs3565 m δ o b T) (hm : 2 * (S.r + 1) ≤ m) :
    ∃ V : Finset S.E, AuxNs6548 (G m) V ∧ ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
      ∀ x, x ∈ S.aux_sym_2671 δ ↔ S.aux_sym_47 τ x ∈ S.aux_sym_2671 δ := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨-, hb, hind, hsize⟩ := hδ
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ m := by
    have hT := T.card_le_univ
    simp only [Fintype.card_fin, Fintype.card_coe] at hT ⊢
    omega
  obtain ⟨V, s, hV, -, hs, h_step_26491⟩ := aux_sym_8237 m (Fin (S.r + 1)) T S.E L (fun t : T => b t) b hcard hind hsize
  have hK : ∀ σ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, σ t = t) → ∀ q, aeval b q = 0 →
      aeval b (map (σ : S.E →+* S.E) q) = 0 := fun σ hσ q hq =>
    aeval_eq_zero_of_mvpoly_lem_43 (fun q hq => (hs q hq).2) h_step_26491 (σ : S.E →+* S.E) (fun t ht => hσ t ht) q hq
  refine ⟨V, hV, fun τ hτ x => ?_⟩
  have hτ' : ∀ t ∈ V, τ.symm t = t := fun t ht => by
    rw [AlgEquiv.symm_apply_eq, hτ t ht]
  have hx := AuxNs2865.of_alg_hom_lem_151 S τ x
  constructor
  · intro hl q e hq h0
    have h1 := hK τ.symm hτ' q ((aeval_iff_of_mvpoly_lem_12 hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((aeval_iff_of_mvpoly_lem_12 hb (hq.map _)).2 h1)
    refine (aeval_iff_of_mvpoly_lem_12 hx hq).2 ?_
    rw [← AuxNs2865.aux_eq_lem_15723 S τ q, AuxNs2865.ring_hom_aeval_eq_of_mvpoly_lem_2, h2, map_zero]
  · intro hl q e hq h0
    have h1 := hK τ hτ q ((aeval_iff_of_mvpoly_lem_12 hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((aeval_iff_of_mvpoly_lem_12 hb (hq.map _)).2 h1)
    rw [aeval_iff_of_mvpoly_lem_12 hx (hq.map _), AuxNs2865.ring_hom_aeval_eq_of_mvpoly_lem_2] at h2
    simpa using h2

end AuxNs3019.AuxNs3294.AuxNs2694
