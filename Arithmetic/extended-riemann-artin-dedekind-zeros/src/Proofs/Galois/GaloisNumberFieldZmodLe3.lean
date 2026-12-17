module

public import Proofs.Galois.GaloisNumberFieldLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs724

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5192 (E : AuxNs3964 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (aux_sym_7739 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (aux_sym_6518 : ℕ) (hF : E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : aux_sym_2804 (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894) ≤ 2 * E.Z ^ aux_sym_6518 := by
  obtain ⟨hm1, h_step_38147, hU, -, -, h_step_7401, h_step_38384, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (aux_sym_8728 E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [aux_sym_8728, Fintype.card_fun, ZMod.card]
  have h_step_42629 : AuxNs2909 (fun o => fun b => aux_sym_7894 b o) :=
    aux_sym_10511 (E := fun o => fun k => X k o) (E' := fun o => fun b => aux_sym_7894 b o) hU
  have eA : (fun o => fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) =
      (fun u : (κ → aux_sym_8728 E.w.D q) × (ι → aux_sym_8728 E.w.D q') =>
        fun k => auxDef_3892 (E.w.aux_decl_33 1) (u.1 k) (-aux_sym_1850 (E.w.aux_decl_33 1) (u.2 (aux_sym_7739 k)))) ∘
        (fun o => ((fun k => X k o), fun b => aux_sym_7894 b o)) := rfl
  have aux_sym_2971 : (fun o => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o)) =
      (fun t : ι → aux_sym_8728 E.w.D q' => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (aux_sym_1850 (E.w.aux_decl_33 1) (t b))) ∘
        (fun o => fun b => aux_sym_7894 b o) := rfl
  have hA : Loc (fun o => fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o)) := by
    rw [aux_sym_2971]; exact Loc.comp h_step_42629.1 _
  have h_step_6656 : H (fun o => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o)) ≤ E.logCardDef_10 ι q' := by
    have hf : auxDef_10189 (fun o => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o)) (fun o => fun b => aux_sym_7894 b o) := by
      rw [aux_sym_2971]
      exact fun ω ω' h =>
        congrArg (fun t : ι → aux_sym_8728 E.w.D q' => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (aux_sym_1850 (E.w.aux_decl_33 1) (t b))) h
    refine (aux_le_lem_9674 h_step_42629.1 hf).trans (le_of_eq ?_)
    rw [h_step_42629.H, AuxNs3964.logCardDef_10, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have h_step_43708 : H (fun o => fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) ≤ E.logCardDef_10 κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [eq_of_finset_lem_220 hI]
    refine (aux_sym_10343.log_card_le_lem_38 _).trans (le_of_eq ?_)
    rw [AuxNs3964.logCardDef_10, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : aux_sym_2804 (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894) ^ 2 ≤ 2 * E.Z ^ aux_sym_6518 := by
    have e : E.auxDef_5154 aux_sym_7739 N X aux_sym_7894 = aux_sym_9505 E.w.W (aux_sym_352 (fun o => fun b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o))
        (fun o => fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o)) := rfl
    rw [e, aux_eq_lem_12804 (Loc.aux_sym_352 hN hA)]
    linarith [aux_le_lem_268 hN hA]
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) h_step_38147
  have h_step_45489 : (1 : ℝ) ≤ E.Z ^ aux_sym_6518 := one_le_pow₀ aux_sym_1266
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ aux_sym_6518) hc
  nlinarith

end aux_sym_10207.AuxNs724

end
