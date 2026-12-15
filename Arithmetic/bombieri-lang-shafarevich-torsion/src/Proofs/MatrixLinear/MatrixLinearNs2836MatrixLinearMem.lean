module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial MatrixLinearNs24 Module Matrix

private theorem matrix_linear_mem_of_mvpoly_poly_lem_52 {κ S : Type} [Field S] (O : ValuationSubring S)
    {y : κ → S} (hy : ∀ k, y k ∈ O) (P : MvPolynomial κ ℤ) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hy i)

private theorem sum_eq_lem_2486 {κ M : Type} [Fintype κ] [AddCommMonoid M] (B : Finset κ)
    (f : κ → M) (h : ∀ l, l ∉ B → f l = 0) : ∑ j : B, f j = ∑ l, f l := by
  rw [Finset.sum_coe_sort B f]
  exact Finset.sum_subset (Finset.subset_univ B) fun l _ hl => h l hl

private def submoduleDef_278 (p : ℕ) {H S κ : Type} [CommRing H] [Field S] (x : H →+* S)
    (z : κ → H) : Submodule S (κ → S) where
  carrier := {w | ∃ d, CoreArithmeticNs1076 p x 0 d ∧ w = fun l => d (z l)}
  add_mem' := by
    rintro _ _ ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
    have h := hd.add hd'
    rw [add_zero] at h
    exact ⟨fun a => d a + d' a, h, rfl⟩
  zero_mem' := ⟨fun _ => 0, ⟨fun _ _ => by simp, fun _ _ => by simp⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨d, hd, rfl⟩
    have h := hd.sum_mem_lem_8 c
    rw [mul_zero] at h
    exact ⟨fun a => c * d a, h, rfl⟩

public theorem matrix_linear_eq_lem_734 : IsPolynomialRingsEqPred38 := by
  intro hchain p _ H S κ μ σ _ _ _ _ _ _ O x z t rel hrel hO h_step_hyp_22058 hsurj
  obtain ⟨B, e, hcard, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_22058
  choose Q hQ using fun i => hchain p κ (rel i)
  set a : μ → κ → S := fun i l => aeval (x ∘ z) (pderiv l (rel i))
  set q : μ → S := fun i => aeval (x ∘ z) (Q i)
  have h_mem_hyp_1278 : ∀ i l, a i l ∈ O := fun i l => matrix_linear_mem_of_mvpoly_poly_lem_52 O hO _
  have h_poly_hyp_98 : ∀ i, q i ∈ O := fun i => matrix_linear_mem_of_mvpoly_poly_lem_52 O hO _
  have h_step_hyp_20072 : ∀ δ, CoreArithmeticNs1076 p x 1 δ → ∀ i, q i + ∑ l, a i l ^ p * δ (z l) = 0 := by
    intro δ hδ i
    have h := hQ i H S x δ z (CharP.cast_eq_zero S p) hδ
    rw [hrel i, hδ.core_arithmetic_eq_zero_lem_6] at h
    exact h.symm
  set M : Matrix B B S := Matrix.of fun i j : B => a (e i) j ^ p
  have hMdet : O.valuation M.det = 1 := by
    have h : M.det = frobenius S p
        (Matrix.of fun i j : B => aeval (x ∘ z) (pderiv (j : κ) (rel (e i)))).det := by
      rw [RingHom.map_det]
      congr 1
    rw [h, frobenius_def, map_pow, diff_det_eq_of_matrix_lem_6, one_pow]
  have prop_fld_1538 : M.det ≠ 0 := fun h => by simp [h] at hMdet
  obtain ⟨δ₀, hδ₀, -⟩ := hsurj 0
  set W := submoduleDef_278 p x z
  have hhom : ∀ w ∈ W, ∀ i, ∑ l, a i l ^ p * w l = 0 := by
    rintro _ ⟨d, hd, rfl⟩ i
    have h₁ := h_step_hyp_20072 δ₀ hδ₀ i
    have hd₁ := hδ₀.add hd
    rw [add_zero] at hd₁
    have h₂ := h_step_hyp_20072 _ hd₁ i
    simp only [mul_add, Finset.sum_add_distrib] at h₂
    linear_combination h₂ - h₁
  let ρ := (LinearMap.funLeft S S (fun l : ↥(Bᶜ : Finset κ) => (l : κ))).comp W.subtype
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hoff : ∀ l, l ∉ B → (w : κ → S) l = 0 := fun l hl =>
      congrFun hw ⟨l, Finset.mem_compl.2 hl⟩
    have core_arithmetic_eq_lem_15176 : M *ᵥ (fun j : B => (w : κ → S) j) = 0 := by
      funext i
      show ∑ j : B, a (e i) j ^ p * (w : κ → S) j = 0
      rw [sum_eq_lem_2486 B (fun l => a (e i) l ^ p * (w : κ → S) l) fun l hl => by
        simp [hoff l hl]]
      exact hhom w w.2 (e i)
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero prop_fld_1538 core_arithmetic_eq_lem_15176
    ext l
    by_cases hl : l ∈ B
    · exact congrFun h0 ⟨l, hl⟩
    · exact hoff l hl
  have hτ : Function.Surjective ((LinearMap.funLeft S S t).comp W.subtype) := by
    intro ξ
    obtain ⟨δ, hδ, hξ⟩ := hsurj fun j => ξ j + δ₀ (z (t j))
    have hd := hδ.core_arithmetic_prop_lem_12 hδ₀
    rw [sub_self] at hd
    refine ⟨⟨fun l => δ (z l) - δ₀ (z l), fun a => δ a - δ₀ a, hd, rfl⟩, ?_⟩
    funext j
    simp [LinearMap.funLeft_apply, hξ]
  have h_card_hyp_90 : Fintype.card ↥(Bᶜ : Finset κ) = Fintype.card σ := by
    rw [Fintype.card_coe, Finset.card_compl]
    omega
  have h₁ : Fintype.card σ ≤ finrank S W := by
    have h := LinearMap.finrank_range_le ((LinearMap.funLeft S S t).comp W.subtype)
    rwa [LinearMap.range_eq_top.2 hτ, finrank_top, Module.finrank_fintype_fun_eq_card] at h
  have h₂ : finrank S W ≤ Fintype.card σ := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, h_card_hyp_90] at h
  have hρ : Function.Surjective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, h_card_hyp_90]; omega)).1 hinj
  obtain ⟨w, hw⟩ := hρ fun l => -δ₀ (z l)
  obtain ⟨d, hd, h_deriv_hyp_20⟩ := w.2
  have hδ := hδ₀.add hd
  rw [add_zero] at hδ
  have hoff : ∀ l, l ∉ B → δ₀ (z l) + d (z l) = 0 := by
    intro l hl
    have h := congrFun hw ⟨l, Finset.mem_compl.2 hl⟩
    simp only [ρ, LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
      Submodule.coe_subtype, h_deriv_hyp_20] at h
    rw [h, add_neg_cancel]
  have h_det_hyp_42 : M *ᵥ (fun j : B => δ₀ (z j) + d (z j)) = fun i => -q (e i) := by
    funext i
    have h := h_step_hyp_20072 _ hδ (e i)
    show ∑ j : B, a (e i) j ^ p * (δ₀ (z j) + d (z j)) = -q (e i)
    rw [sum_eq_lem_2486 B (fun l => a (e i) l ^ p * (δ₀ (z l) + d (z l))) fun l hl => by
      simp [hoff l hl]]
    linear_combination h
  have hu : (fun j : B => δ₀ (z j) + d (z j)) = M⁻¹ *ᵥ fun i => -q (e i) := by
    rw [← h_det_hyp_42, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 prop_fld_1538), one_mulVec]
  let N : Matrix B B O := Matrix.of fun i j => ⟨M i j, pow_mem (h_mem_hyp_1278 _ _) p⟩
  have hNM : O.subtype.mapMatrix N = M := by
    ext i j
    rfl
  have hadj : ∀ i j, M.adjugate i j ∈ O := fun i j => by
    rw [← hNM, ← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  have hinv : M.det⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hMdet, inv_one])
  refine ⟨fun a => δ₀ a + d a, hδ, fun k => ?_⟩
  show δ₀ (z k) + d (z k) ∈ O
  by_cases hk : k ∈ B
  · have h := congrFun hu ⟨k, hk⟩
    simp only at h
    rw [h]
    refine sum_mem fun i _ => mul_mem ?_ (neg_mem (h_poly_hyp_98 _))
    show M⁻¹ ⟨k, hk⟩ i ∈ O
    rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact mul_mem hinv (hadj _ _)
  · rw [hoff k hk]
    exact zero_mem O

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
