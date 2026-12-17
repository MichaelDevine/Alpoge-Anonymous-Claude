import Proofs.Galois.GaloisIntermediateFieldValuation6

noncomputable section

namespace aux_sym_5167.AuxNs6291.IntermediateFieldFinrankNs7

open aux_sym_5167.AuxNs6291 IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem aux_sym_10392 (W : Submodule Ω V) (i : Fin (finrank Ω W)) : aux_sym_363 W i ∈ W := by
  unfold aux_sym_363
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem eq_of_submodule_nnreal_lem_2 {ν ν' : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : aux_sym_2348 ν W = aux_sym_2348 ν' W := by
  unfold aux_sym_2348
  refine congrArg _ (funext fun b => congrArg aux_sym_6360 ?_)
  unfold aux_sym_10069
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (aux_sym_10392 W j)

theorem finrank_eq_of_submodule_lem_5 {H U : Submodule Ω V} (h_step_5967 : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe h_step_5967).finrank_eq]

theorem finrank_le_of_submodule_lem_10 (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem aux_decl_98 (hB : AuxNs311 L t) (hSub : submoduleNnrealDef_10) (h_step_49374 : submoduleNnrealDef_4) (h_step_20468 : submoduleLinearMapNnrealDef_2) (aux_sym_2643 : finrankSubmoduleNnrealDef_3)
    {ν : aux_sym_3292 L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : AuxNs1126 ν W) (h_step_29359 : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (aux_sym_2348 ν H + aux_sym_2348 ν W) / 2 - η ≤ aux_sym_2348 ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := h_step_20468 L Ω t hB V (V ⧸ H) V ν f W hW
  have h_step_6652 : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr h_step_29359
  rw [h_step_6652] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := finrank_eq_of_submodule_lem_5 h_step_29359
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, h_step_33282⟩ :=
    aux_sym_2643 L Ω t hB (V ⧸ H) V V (fun b => aux_decl_310 (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, aux_sym_4173⟩ := h_step_49374 L Ω t hB (V ⧸ H) V V (fun b => aux_decl_310 (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have h_step_18235 : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf h_step_29359 fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have h_step_16401 : AuxNs1126 ν G := hSub L Ω t hB V V V ν W G hW h_step_18235
  have h_step_17327 : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have h_step_36882 : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, h_step_23409⟩ := h_step_20468 L Ω t hB V (V ⧸ H) V ν f G h_step_16401
  rw [h_step_36882, h_step_17327] at h_step_23409
  have hcong : aux_sym_2348 (fun b => aux_decl_310 (ν b) f G) (Ω ∙ y) = aux_sym_2348 (fun b => aux_decl_310 (ν b) f W) (Ω ∙ y) := by
    refine eq_of_submodule_nnreal_lem_2 fun b z hz => ?_
    unfold aux_decl_310
    congr 1
    ext s
    constructor
    · rintro ⟨v, aux_sym_6589, hfv, hs⟩
      exact ⟨v, h_step_18235 aux_sym_6589, hfv, hs⟩
    · rintro ⟨v, aux_sym_6589, hfv, hs⟩
      exact ⟨v, ⟨aux_sym_6589, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le h_step_18235
  have h_step_44704 := finrank_eq_of_submodule_lem_5 hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at h_step_44704
  rw [h_step_17327, finrank_span_singleton hy0] at h_step_44704
  refine ⟨G, hHG, h_step_18235, by omega, ?_⟩
  linarith

theorem finrank_submodule_le_of_nnreal_lem (hB : AuxNs311 L t) (hSub : submoduleNnrealDef_10) (h_step_49374 : submoduleNnrealDef_4) (h_step_20468 : submoduleLinearMapNnrealDef_2)
    (h_step_14542 : submoduleNnrealDef_3) (aux_sym_2643 : finrankSubmoduleNnrealDef_3) (ν : aux_sym_3292 L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, AuxNs1126 ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * aux_sym_2348 ν W ≤ ((m : ℝ) + 2) * aux_sym_2348 ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, aux_sym_6589, aux_sym_10642, h_step_35170⟩ := aux_sym_2643 L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, h_step_756⟩ := h_step_49374 L Ω t hB V V V ν W v hW aux_sym_6589 aux_sym_10642
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr aux_sym_6589, finrank_span_singleton aux_sym_10642, ?_⟩
    rw [h_step_756]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := h_step_14542 L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ aux_sym_2348 ν U = x}
    have h_step_50788 : S.Nonempty := by
      obtain ⟨U, hU, h_step_7080⟩ := finrank_le_of_submodule_lem_10 W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, h_step_7080, rfl⟩
    have h_step_32340 : BddAbove S := by
      refine ⟨aux_sym_2348 ν W + a, ?_⟩
      rintro _ ⟨U, hU, h_step_7080, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [h_step_7080, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have h_step_21612 : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, h_step_5656, h_step_34781, rfl⟩, hF⟩ := exists_lt_of_lt_csSup h_step_50788 (sub_lt_self (sSup S) hδ)
    obtain ⟨H, h_step_20790, h_step_5067, h_step_46829⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW h_step_5656) h_step_34781 (ε / 2) (half_pos hε)
    obtain ⟨G, -, h_step_18235, h_step_44704, h_step_43943⟩ :=
      aux_decl_98 hB hSub h_step_49374 h_step_20468 aux_sym_2643 hW (h_step_20790.trans h_step_5656) h_step_5067 hWr hδ
    have h_step_39906 : aux_sym_2348 ν G ≤ sSup S := le_csSup h_step_32340 ⟨G, h_step_18235, h_step_44704, rfl⟩
    refine ⟨F, h_step_5656, h_step_34781, ?_⟩
    have h1 : aux_sym_2348 ν W ≤ 2 * aux_sym_2348 ν F + 4 * δ - aux_sym_2348 ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem finrank_submodule_ne_zero_of_nnreal_lem (hB : AuxNs311 L t) (hSub : submoduleNnrealDef_10) (h_step_49374 : submoduleNnrealDef_4) (h_step_20468 : submoduleLinearMapNnrealDef_2)
    (h_step_14542 : submoduleNnrealDef_3) (aux_sym_2643 : finrankSubmoduleNnrealDef_3) (ν : aux_sym_3292 L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, AuxNs1126 ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ aux_sym_2348 ν W / ((n : ℝ) + 1) - ε ≤ aux_sym_6081 ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have aux_sym_8036 : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have h_step_144 : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr aux_sym_6589) (by rw [finrank_span_singleton aux_sym_10642, hWr])
    obtain ⟨-, h_step_756⟩ := h_step_49374 L Ω t hB V V V ν W v hW aux_sym_6589 aux_sym_10642
    refine ⟨v, aux_sym_6589, aux_sym_10642, ?_⟩
    rw [← h_step_756, h_step_144]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, h_step_29359, h_step_5067, h_step_46829⟩ :=
      finrank_submodule_le_of_nnreal_lem hB hSub h_step_49374 h_step_20468 h_step_14542 aux_sym_2643 ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, aux_sym_6589, aux_sym_10642, h_step_35170⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW h_step_29359) h_step_5067 (ε / 2) (half_pos hε)
    refine ⟨v, h_step_29359 aux_sym_6589, aux_sym_10642, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : aux_sym_2348 ν W / ((n : ℝ) + 1 + 1) - aux_sym_2348 ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end aux_sym_5167.AuxNs6291.IntermediateFieldFinrankNs7

namespace aux_sym_5167.AuxNs6291

open Module

theorem aux_lem_31431 : auxDef_13277 := by
  intro _ _ hSub _ h_step_49374 h_step_20468 h_step_14542 _ aux_sym_2643 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW h_step_30850 hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact h_step_30850 (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, aux_sym_6589, aux_sym_10642, h_step_35170⟩ :=
    IntermediateFieldFinrankNs7.finrank_submodule_ne_zero_of_nnreal_lem hB hSub h_step_49374 h_step_20468 h_step_14542 aux_sym_2643 ν n W hW hn ε hε
  refine ⟨v, aux_sym_6589, aux_sym_10642, ?_⟩
  rw [hn]
  push_cast
  exact h_step_35170

end aux_sym_5167.AuxNs6291
