import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs
open aux_sym_10583 (aux_sym_138)
variable {κ : Type} [Field κ]

theorem aux_lem_18075 (aux_sym_3735 : ∀ {κ : Type} [Field κ] {f : aux_sym_328 κ 2} {Y : Set (aux_sym_3077 → κ)}, AuxNs848 f → AuxNs534 Y → auxDef_10044 f Y → False) : auxDef_5049 := fun aux_sym_1002 mem h_step_37973 h_step_47966 h_step_28936 κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu aux_sym_10448 cl aux_sym_9054 tt fx => by
  have aux_sym_10535 := fun h => aux_sym_3735 h aux_sym_9054 fx
  have aux_sym_6281 := fun h => (h_step_28936 κ f d2 kt Y cl h aux_sym_9054 tt).resolve_right aux_sym_10535
  have fj := (AuxNs781.mvpoly_eq_lem_164 f.aux_lem_28674 f.aux_sym_3190).1
  by_cases h : AuxNs3358 f f.aux_sym_211
  · exact aux_sym_6281 ((aux_sym_1002 κ f d2 h).resolve_right aux_sym_10535)
  obtain ⟨E, hE, aux_sym_6275, aux_sym_7388⟩ : ∃ E, Prime E ∧ E ∣ f.aux_sym_211 ∧ ¬ AuxNs3358 f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := h_step_47966 κ Ω f d2 P p φ e N Z₂ E j nu hE aux_sym_6275 aux_sym_7388 v
    exact aux_sym_6281 ((mem κ f d2 b E hb).resolve_left aux_sym_7388)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [aux_sym_328.aux_eq_lem_5227, aux_sym_328.aux_sym_3247]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, aux_eq_lem_8020, f.aux_eq_lem_114] at ha
      exact (congrArg (aeval · _) hc).trans ((aeval_eq_lem_68 ((f.pow i).aux_lem_10327 (fj.aux_sym_339 aux_sym_6275).2) c _).trans
        (mul_eq_zero_of_right _ ((f.aeval_eq_lem_87 _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (aux_sym_10535 (h_step_37973 κ f d2 _ O E aux_sym_10448 hE (fj.aux_sym_339 aux_sym_6275) aux_sym_7388 fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end aux_sym_10004.AuxNs3998
