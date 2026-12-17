module
public import Proofs.Derivation.DerivationMvpolyFinsetEq10

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aux_eq_lem_2971 {ω : AuxNs3590 ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (cardCoeffDef_2 S ω).auxDef_5983 o' x) :
    ∃ o, o' = aux_decl_164 S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := eq_of_finset_lem_309 (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((aux_decl_164 S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem eq_of_aeval_lem_10 {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (aux_decl_164 S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (aux_decl_164 S r (o, aux_sym_373 s t)) * x (aux_decl_164 S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := aux_eq_lem_1127 hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [aux_sym_373, den] using h0
  · simpa [aux_sym_373, den] using h2

private theorem aux_lem_1044 {ω : AuxNs3590 ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (cardCoeffDef_2 S ω).auxDef_5983 (aux_decl_164 S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.auxDef_5983 o (fun l => x (aux_decl_164 S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem aux_lem_14168 {ω : AuxNs3590 ρ} (h : ω.aux_decl_392) : (cardCoeffDef_2 S ω).aux_decl_392 := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, h_step_6787⟩ := aux_eq_lem_2971 hx
  have hx1 := hx.2.1
  have hrel := eq_of_aeval_lem_10 hx.2.2 hx1
  have hDz : ∀ l, D (x (aux_decl_164 S r (l, none))) = 0 := by
    refine h L o _ (aux_lem_1044 hx h_step_6787) D fun a => ?_
    simpa [aux_lem_22597 ω a o hx1] using hD (cardDef_146 S ω.g (.inl a))
  have hnum : ∀ s t, D (x (aux_decl_164 S r (o, aux_sym_373 s t))) = 0 := by
    intro s t
    have h0 := hD (cardDef_146 S ω.g (.inr (s, t)))
    rw [of_derivation_lem_263 ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (aux_decl_164 S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (aux_decl_164 S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (aux_decl_164 S r).surjective j
  rw [aux_eq_lem_3084 hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem aux_lem_3514 {ω : AuxNs3590 ρ} (h : ω.aux_sym_223) : (cardCoeffDef_2 S ω).aux_sym_223 := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, h_step_6787⟩ := aux_eq_lem_2971 hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (cardDef_146 S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [aux_lem_22597 ω a o hx1]
    exact h L o _ (aux_lem_1044 hx h_step_6787) a D D'
  · have hrel := eq_of_aeval_lem_10 hx.2.2 hx1 s t
    simp only [of_derivation_lem_263 ω s t o hx1]
    set v := x (aux_decl_164 S r (o, aux_sym_373 s t))
    set u := x (aux_decl_164 S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end AuxNs3019.AuxNs3294.AuxNs961
