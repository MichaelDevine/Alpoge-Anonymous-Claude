import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2040

open Arithmetic2.CoreArithmeticNs3662 IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem core_arithmetic_mem_lem_1252 (W : Submodule Ω V) (i : Fin (finrank Ω W)) : ArtinGaloisStruct12 W i ∈ W := by
  unfold ArtinGaloisStruct12
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem artin_galois_eq_of_submodule_lem_18 {ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : submoduleDef_78 ν W = submoduleDef_78 ν' W := by
  unfold submoduleDef_78
  refine congrArg _ (funext fun b => congrArg matrixLinearDef_900 ?_)
  unfold convex_measure_eq_lem_7024
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (core_arithmetic_mem_lem_1252 W j)

theorem finrank_eq_of_submodule_lem_36 {H U : Submodule Ω V} (h_le_hyp_1604 : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe h_le_hyp_1604).finrank_eq]

theorem finrank_exists_of_submodule_lem (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem wittSubspaceDef_10 (hB : CoreArithmeticValuesNs L t) (hSub : SubmoduleStruct86) (h_eq_hyp_8652 : SubmoduleStruct34) (h_step_hyp_23118 : SubmoduleStruct38) (polynomialRingsDef_310 : FinrankSubmoduleStruct20)
    {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : MatrixLinearLocalNs ν W) (h_le_hyp_8184 : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (submoduleDef_78 ν H + submoduleDef_78 ν W) / 2 - η ≤ submoduleDef_78 ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := h_step_hyp_23118 L Ω t hB V (V ⧸ H) V ν f W hW
  have h_step_hyp_7586 : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr h_le_hyp_8184
  rw [h_step_hyp_7586] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := finrank_eq_of_submodule_lem_36 h_le_hyp_8184
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, h_step_hyp_37684⟩ :=
    polynomialRingsDef_310 L Ω t hB (V ⧸ H) V V (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, artin_galois_eq_lem_3756⟩ := h_eq_hyp_8652 L Ω t hB (V ⧸ H) V V (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have h_eq_hyp_3202 : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf h_le_hyp_8184 fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have h_le_hyp_4510 : MatrixLinearLocalNs ν G := hSub L Ω t hB V V V ν W G hW h_eq_hyp_3202
  have h_step_hyp_19572 : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have h_le_hyp_10348 : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, h_step_hyp_26470⟩ := h_step_hyp_23118 L Ω t hB V (V ⧸ H) V ν f G h_le_hyp_4510
  rw [h_le_hyp_10348, h_step_hyp_19572] at h_step_hyp_26470
  have hcong : submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f G) (Ω ∙ y) = submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f W) (Ω ∙ y) := by
    refine artin_galois_eq_of_submodule_lem_18 fun b z hz => ?_
    unfold coreArithmeticDef_68
    congr 1
    ext s
    constructor
    · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, hs⟩
      exact ⟨v, h_eq_hyp_3202 core_arithmetic_eq_lem_15176, hfv, hs⟩
    · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, hs⟩
      exact ⟨v, ⟨core_arithmetic_eq_lem_15176, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le h_eq_hyp_3202
  have h_mem_hyp_3442 := finrank_eq_of_submodule_lem_36 hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at h_mem_hyp_3442
  rw [h_step_hyp_19572, finrank_span_singleton hy0] at h_mem_hyp_3442
  refine ⟨G, hHG, h_eq_hyp_3202, by omega, ?_⟩
  linarith

theorem finrank_exists_of_submodule_lem_4 (hB : CoreArithmeticValuesNs L t) (hSub : SubmoduleStruct86) (h_eq_hyp_8652 : SubmoduleStruct34) (h_step_hyp_23118 : SubmoduleStruct38)
    (h_step_hyp_16512 : SubmoduleStruct24) (polynomialRingsDef_310 : FinrankSubmoduleStruct20) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, MatrixLinearLocalNs ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * submoduleDef_78 ν W ≤ ((m : ℝ) + 2) * submoduleDef_78 ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, h_eq_hyp_6104⟩ := polynomialRingsDef_310 L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, h_step_hyp_914⟩ := h_eq_hyp_8652 L Ω t hB V V V ν W v hW core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr core_arithmetic_eq_lem_15176, finrank_span_singleton abs_sum_le_lem_246, ?_⟩
    rw [h_step_hyp_914]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := h_step_hyp_16512 L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ submoduleDef_78 ν U = x}
    have h_nonempty_hyp_44 : S.Nonempty := by
      obtain ⟨U, hU, h_le_hyp_1910⟩ := finrank_exists_of_submodule_lem W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, h_le_hyp_1910, rfl⟩
    have h_step_hyp_36644 : BddAbove S := by
      refine ⟨submoduleDef_78 ν W + a, ?_⟩
      rintro _ ⟨U, hU, h_le_hyp_1910, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [h_le_hyp_1910, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have h_le_hyp_6022 : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, h_le_hyp_1532, h_step_hyp_39358, rfl⟩, hF⟩ := exists_lt_of_lt_csSup h_nonempty_hyp_44 (sub_lt_self (sSup S) hδ)
    obtain ⟨H, h_step_hyp_23480, h_ne_zero_hyp_174, h_step_hyp_52890⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW h_le_hyp_1532) h_step_hyp_39358 (ε / 2) (half_pos hε)
    obtain ⟨G, -, h_eq_hyp_3202, h_mem_hyp_3442, h_eq_hyp_7670⟩ :=
      wittSubspaceDef_10 hB hSub h_eq_hyp_8652 h_step_hyp_23118 polynomialRingsDef_310 hW (h_step_hyp_23480.trans h_le_hyp_1532) h_ne_zero_hyp_174 hWr hδ
    have h_step_hyp_45194 : submoduleDef_78 ν G ≤ sSup S := le_csSup h_step_hyp_36644 ⟨G, h_eq_hyp_3202, h_mem_hyp_3442, rfl⟩
    refine ⟨F, h_le_hyp_1532, h_step_hyp_39358, ?_⟩
    have h1 : submoduleDef_78 ν W ≤ 2 * submoduleDef_78 ν F + 4 * δ - submoduleDef_78 ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem artin_galois_exists_of_finrank_submodule_lem (hB : CoreArithmeticValuesNs L t) (hSub : SubmoduleStruct86) (h_eq_hyp_8652 : SubmoduleStruct34) (h_step_hyp_23118 : SubmoduleStruct38)
    (h_step_hyp_16512 : SubmoduleStruct24) (polynomialRingsDef_310 : FinrankSubmoduleStruct20) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, MatrixLinearLocalNs ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ submoduleDef_78 ν W / ((n : ℝ) + 1) - ε ≤ submoduleDef_186 ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have coeff_ne_zero_of_val_lem : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have h_step_hyp_192 : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr core_arithmetic_eq_lem_15176) (by rw [finrank_span_singleton abs_sum_le_lem_246, hWr])
    obtain ⟨-, h_step_hyp_914⟩ := h_eq_hyp_8652 L Ω t hB V V V ν W v hW core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    refine ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, ?_⟩
    rw [← h_step_hyp_914, h_step_hyp_192]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, h_le_hyp_8184, h_ne_zero_hyp_174, h_step_hyp_52890⟩ :=
      finrank_exists_of_submodule_lem_4 hB hSub h_eq_hyp_8652 h_step_hyp_23118 h_step_hyp_16512 polynomialRingsDef_310 ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, h_eq_hyp_6104⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW h_le_hyp_8184) h_ne_zero_hyp_174 (ε / 2) (half_pos hε)
    refine ⟨v, h_le_hyp_8184 core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : submoduleDef_78 ν W / ((n : ℝ) + 1 + 1) - submoduleDef_78 ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2040

namespace Arithmetic2.CoreArithmeticNs3662

open Module

theorem artin_galois_eq_lem_9934 : IsArtinGaloisEqPred2106 := by
  intro _ _ hSub _ h_eq_hyp_8652 h_step_hyp_23118 h_step_hyp_16512 _ polynomialRingsDef_310 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW h_prod_ne_zero_hyp_6 hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact h_prod_ne_zero_hyp_6 (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, h_eq_hyp_6104⟩ :=
    ArtinGaloisNs2040.artin_galois_exists_of_finrank_submodule_lem hB hSub h_eq_hyp_8652 h_step_hyp_23118 h_step_hyp_16512 polynomialRingsDef_310 ν n W hW hn ε hε
  refine ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, ?_⟩
  rw [hn]
  push_cast
  exact h_eq_hyp_6104

end Arithmetic2.CoreArithmeticNs3662
