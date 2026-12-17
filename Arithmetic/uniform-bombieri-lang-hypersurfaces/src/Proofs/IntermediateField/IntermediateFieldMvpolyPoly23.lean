import Mathlib
import Proofs.IntermediateField.IntermediateFieldPolyFinrank7
import Proofs.MvPolynomial.MvpolyMatrixDetLe18
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly81

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs5780

open MvPolynomial aux_sym_8266.E aux_sym_8266.G

theorem aux_lem_10708 : aux_sym_8266.X.aux_sym_8729 := by
  intro F _ _ z δ ξ lam m hδ aux_sym_9700 _ _ η hG w hw aux_sym_3759 h_step_38770 aux_sym_8921 ht h_step_38661
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have aux_sym_6778 : Transcendental (intermediateFieldDef_78 z η) (η w) := AuxNs5968.aux_lem_14226 z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 ≤ δ ^ 10 := by
    rw [AuxNs5968.intermediate_field_finrank_lem_2 z η w hw]
    simpa [aux_sym_7793] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 := by
    apply FiniteDimensional.of_finrank_pos
    rw [AuxNs5968.intermediate_field_finrank_lem_2 z η w hw]
    exact Module.finrank_pos
  have h_step_11800 : aux_sym_3759.vars ⊆ aux_sym_5967 z := by
    intro i hi
    have h1 := h_step_38770.1.1 hi
    simp only [aux_sym_277, aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have h_step_46142 : aux_sym_3759 ≠ 0 := by
    intro h
    apply h_step_38770.1.2
    rw [h]
    simp
  set N := aeval (AuxNs5968.intermediateFieldPolyDef z η w) aux_sym_3759 with hN
  have h_step_872 : Polynomial.aeval (η w) N = aeval η aux_sym_3759 := AuxNs5968.poly_aeval_eq_of_mvpoly_lem_18 z η w hw aux_sym_3759 h_step_11800
  have hNe : aeval η aux_sym_3759 ≠ 0 := AuxNs5968.aeval_ne_zero_lem_28 z η hind aux_sym_3759 h_step_11800 h_step_46142
  have aux_sym_6804 : N ≠ 0 := by
    intro h
    apply hNe
    rw [← h_step_872, h, map_zero]
  have h_step_3918 : N.natDegree ≤ δ ^ 14 := (AuxNs5968.mvpoly_poly_le_lem_28 z η w aux_sym_3759).trans aux_sym_8921
  let ι := {nu : AddValuation aux_sym_9700 (WithTop ℤ) //
    (∃ π, algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π) ∧ 0 < nu (aeval η aux_sym_3759)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := aux_lem_8552 (intermediateFieldDef_78 z η) aux_sym_9700 (η w) aux_sym_6778 hfin N (δ ^ 10) (δ ^ 14) aux_sym_6804 h_step_3918 hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [h_step_872]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have h_step_10088 : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → aux_sym_9700 := fun i => aeval η (lam i) with hx
  have aux_sym_398 : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : mvpolyDef_114 lam η = aeval x auxDef_1531 := by simp [mvpolyDef_114, mvpolyAevalDef_71, auxDef_2285, auxDef_1531, mvpolyDef_290, auxDef_2734, hx]
  have aux_sym_1276 : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : aux_sym_9700) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : intermediateFieldDef_78 z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, aux_sym_10642, aux_sym_514⟩ := aux_lem_16333 aux_sym_9700 ι (fun j => j.1) aux_sym_1276 x (auxDef_7947 δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := h_step_38661 j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, aux_sym_1276 j _ (Nat.factorial_ne_zero _), sub_zero, aux_sym_398] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [aux_sym_398]; exact aux_sym_10642, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := aux_sym_514 ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [aux_sym_398, htx]
  exact ⟨h1, h2⟩

end aux_sym_8266.X.AuxNs5780

namespace aux_sym_8266.X

theorem aux_lem_7309 : aux_sym_8729 := AuxNs5780.aux_lem_10708

end aux_sym_8266.X
