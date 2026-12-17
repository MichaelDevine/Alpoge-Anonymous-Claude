import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe20

set_option autoImplicit false
namespace AuxNs2186.AuxNs3455.W
open MvPolynomial IntermediateField Set
theorem aux_sym_1032 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_1508 : aux_sym_9017.auxDef_13631) : AuxNs2186.W.auxDef_13518 := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι _ x top s y i _ rel sub
  have poly := fun (tb : IsTranscendenceBasis k y) θ (m : θ ∈ Submodule.span k (range x)) => (rel (Fintype.card (Option σ)) (by
      choose J aux_sym_5952 using range_subset_iff.1 sub
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (Fintype.card_le_of_injective J fun a b e => tb.1.injective ((aux_sym_5952 a).symm.trans ((congrArg x e).trans (aux_sym_5952 b)))))
    ((fun o : Option σ => o.elim θ y) ∘ (Fintype.equivFin _).symm) (fun j => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm j with
      | none => exact m
      | some a => exact Submodule.subset_span (sub ⟨a, rfl⟩))
    fun q => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 q)).2 (tb.isAlgebraic.1 θ)).elim fun A h =>
      opt (A := rename (Fintype.equivFin (Option σ)).symm A) (s := s) (θ := θ) (y := y) ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 h.1)
        ((totalDegree_rename_le _ _).trans h.2.1) ((aeval_rename _ _ _).trans h.2.2)
  refine ⟨?_, fun O π d u => ?_⟩
  · rcases eq_empty_or_nonempty {O | aux_sym_9017.aux_sym_2744 k O y i} with e | ⟨O, d⟩
    · simp [e]
    obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
    exact (aux_sym_4293 fun O d => (aux_sym_4978 k K fg σ O y i d).1.imp fun _ h => h.2).trans (Nat.cast_le.2 l)
  obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
  have aux_sym_9982 := aux_sym_204 d u l
  have aux_sym_8407 : ∀ p ≠ (0 : MvPolynomial σ k), ∀ n, p.totalDegree ≤ n → O.valuation π ^ (s * n) ≤ O.valuation (aeval y p) := fun p p0 n h => by
    obtain ⟨a, la, e⟩ := aux_sym_61 y i _ p p0 (Nat.lt_succ_self _)
    rw [e O d, pow_mul]
    exact (pow_le_pow_left' aux_sym_9982 n).trans (pow_le_pow_right_of_le_one' d.2.1.le (la.trans h))
  refine ⟨fun p p0 => aux_sym_8407 p p0 _ le_rfl, fun a a0 => (le_total 1 (O.valuation (x a))).elim (pow_le_one' u.2.1.le _).trans fun q => ?_, fun w hw => ?_⟩
  · obtain ⟨Q, aux_sym_9284, -, c, e⟩ := poly d.1 _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨m, n, t, m0, -, t0, -, e⟩ := aux_sym_105 O d.1.1 aux_sym_9284 a0 e
    exact (aux_sym_8407 _ m0 s (c m)).trans (e.le.trans ((mul_le_of_le_one_left' (aux_sym_4613 d _)).trans ((pow_le_pow_right_of_le_one' q t0).trans_eq (pow_one _))))
  · obtain ⟨aux_sym_8177, -, -, up, -⟩ := aux_sym_1466 k K fg σ O y i d
    obtain ⟨-, D', f', c, aux_sym_4428⟩ := AuxNs993.aux_sym_6199 aux_sym_7649 aux_sym_1508 aux_sym_4243 (up π u) (by rwa [Function.update_self])
    have e := AuxNs993.aux_sym_2698 f'.dual i (y i)
    rw [Function.update_idem, Function.update_eq_self] at e
    have a := (O.valuation_le_one_iff _).2 (AuxNs993.aux_sym_139 (D := D') w 1 fun a b => (one_mul (D' a (w b))).symm ▸ aux_sym_4428 a _ (hw b))
    have b := AuxNs993.drop aux_sym_8177.2 (aux_sym_4428 i) u (by simpa using f'.dual i i) ((pow_le_pow_right_of_le_one' u.2.1.le s.le_succ).trans aux_sym_9982) d.2.1
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at a
    rw [c w, c y, e, map_mul, map_mul, map_mul, map_pow, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' a).trans b)
end AuxNs2186.AuxNs3455.W
