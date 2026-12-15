module
public import Proofs.PolynomialRings.PolynomialRingsNs284PolynomialRings1454

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem polynomial_rings_exists_lem_164 {ω : PolynomialRingsNs1216 ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (polynomialRingsDef_1166 S ω).IsAbelianHeightsEqZeroPred8 o' x) :
    ∃ o, o' = abelianHeightsDef_4 S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := polynomial_rings_prop_lem_1454 (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((abelianHeightsDef_4 S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem polynomial_rings_prop_lem_1666 {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (abelianHeightsDef_4 S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (abelianHeightsDef_4 S r (o, abelian_heights_le_lem_14 s t)) * x (abelianHeightsDef_4 S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := polynomial_rings_eq_lem_442 hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [abelian_heights_le_lem_14, den] using h0
  · simpa [abelian_heights_le_lem_14, den] using h2

private theorem polynomial_rings_eq_lem_202 {ω : PolynomialRingsNs1216 ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (polynomialRingsDef_1166 S ω).IsAbelianHeightsEqZeroPred8 (abelianHeightsDef_4 S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.IsAbelianHeightsEqZeroPred8 o (fun l => x (abelianHeightsDef_4 S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem polynomial_rings_eq_lem_3146 {ω : PolynomialRingsNs1216 ρ} (h : ω.IsMvpolyPolySumExistsPred) : (polynomialRingsDef_1166 S ω).IsMvpolyPolySumExistsPred := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, h_step_hyp_7720⟩ := polynomial_rings_exists_lem_164 hx
  have hx1 := hx.2.1
  have hrel := polynomial_rings_prop_lem_1666 hx.2.2 hx1
  have hDz : ∀ l, D (x (abelianHeightsDef_4 S r (l, none))) = 0 := by
    refine h L o _ (polynomial_rings_eq_lem_202 hx h_step_hyp_7720) D fun a => ?_
    simpa [polynomial_rings_eq_lem_5034 ω a o hx1] using hD (cardDef_118 S ω.g (.inl a))
  have hnum : ∀ s t, D (x (abelianHeightsDef_4 S r (o, abelian_heights_le_lem_14 s t))) = 0 := by
    intro s t
    have h0 := hD (cardDef_118 S ω.g (.inr (s, t)))
    rw [polynomial_rings_eq_lem_6684 ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (abelianHeightsDef_4 S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (abelianHeightsDef_4 S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (abelianHeightsDef_4 S r).surjective j
  rw [polynomial_rings_eq_lem_1242 hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem polynomial_rings_eq_lem_736 {ω : PolynomialRingsNs1216 ρ} (h : ω.Closed2) : (polynomialRingsDef_1166 S ω).Closed2 := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, h_step_hyp_7720⟩ := polynomial_rings_exists_lem_164 hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (cardDef_118 S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [polynomial_rings_eq_lem_5034 ω a o hx1]
    exact h L o _ (polynomial_rings_eq_lem_202 hx h_step_hyp_7720) a D D'
  · have hrel := polynomial_rings_prop_lem_1666 hx.2.2 hx1 s t
    simp only [polynomial_rings_eq_lem_6684 ω s t o hx1]
    set v := x (abelianHeightsDef_4 S r (o, abelian_heights_le_lem_14 s t))
    set u := x (abelianHeightsDef_4 S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end Corollaries.LogCotangent.PolynomialRingsNs284
