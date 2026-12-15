import Proofs.WittSubspace.SharpFormWittSubspacePred8

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace AbelianHeightsNs570

variable {σ ν μ F : Type}

theorem deriv_eq_zero_of_mvpoly_poly_lem_58 [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (contradiction_of_plaquette_and_expander_routing R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem abelian_heights_eq_of_mvpoly_poly_lem_36 (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (contradiction_of_plaquette_and_expander_routing (R ∘ k) l) = contradiction_of_plaquette_and_expander_routing R (k l) := by
  simp only [contradiction_of_plaquette_and_expander_routing, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem deriv_eq_of_mvpoly_poly_lem_120 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (contradiction_of_plaquette_and_expander_routing (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (contradiction_of_plaquette_and_expander_routing R (k l))) := by
  rw [← abelian_heights_eq_of_mvpoly_poly_lem_36 R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem matrix_deriv_eq_of_mvpoly_poly_lem [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (contradiction_of_plaquette_and_expander_routing (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (contradiction_of_plaquette_and_expander_routing R (k i))) := by
  ext i j
  rw [Matrix.of_apply, deriv_eq_of_mvpoly_poly_lem_120 R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, deriv_eq_zero_of_mvpoly_poly_lem_58 R (hk.ne (Ne.symm hij)), map_zero]

theorem abelian_heights_eq_of_mvpoly_poly_lem_70 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : Tangent2 (contradiction_of_plaquette_and_expander_routing R) x v) :
    Tangent2 (contradiction_of_plaquette_and_expander_routing (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_15176, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (contradiction_of_plaquette_and_expander_routing R l)) ≠ 0 := by
    have := matrix_deriv_eq_of_mvpoly_poly_lem R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (contradiction_of_plaquette_and_expander_routing R i))) = _ from this,
      Matrix.det_diagonal] at diff_det_eq_of_matrix_lem_6
    exact fun l => Finset.prod_ne_zero_iff.1 diff_det_eq_of_matrix_lem_6 l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => core_arithmetic_eq_lem_15176 s t, fun s l => ?_⟩
  · rw [← aeval_rename, abelian_heights_eq_of_mvpoly_poly_lem_36]
    exact h0 (k l)
  · rw [matrix_deriv_eq_of_mvpoly_poly_lem R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have coeff_ne_zero_of_val_lem : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [deriv_eq_zero_of_mvpoly_poly_lem_58 R coeff_ne_zero_of_val_lem, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (deriv_eq_of_mvpoly_poly_lem_120 R hk x m l)

theorem abelian_heights_ne_zero_lem_118 [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : matrixDetDef_4 x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem abelian_heights_prop_lem_696 [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : IsWittSubspacePropPred8 (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : IsWittSubspacePropPred8 x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), matrixDetDef_4 x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := abelian_heights_ne_zero_lem_118 x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb

end AbelianHeightsNs570

open AbelianHeightsNs570 in
theorem abelian_heights_eq_lem_1358 : AbelianHeightsNs570 := by
  intro h_step_hyp_1820 h_step_hyp_29652 h_step_hyp_25026 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : 0 < wittSubspaceDef_326 m β := by unfold wittSubspaceDef_326; positivity
  have hE : 2 ^ size (wittSubspaceDef_460 m β) ≤ wittSubspaceDef_220 m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ witt_subspace_prop_of_mvpoly_poly_lem_138).trans (h_step_hyp_25026 m β))
  by_cases h_supp_mem_hyp_54 : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := h_supp_mem_hyp_54
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at h_supp_mem_hyp_54
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : IsMvpolyPolyPropPred230 m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      abelian_heights_eq_of_mvpoly_poly_lem_70 R hk x v hT⟩
    rintro (i | j)
    · exact h_supp_mem_hyp_54 i
    · exact (e j).2
  have hN : (wittSubspaceDef_326 m β : ℝ) * (1 + ((2 ^ size (wittSubspaceDef_460 m β) : ℕ) : ℝ)) ≤ wittSubspaceDef_220 m β := by
    exact_mod_cast h_step_hyp_25026 m β
  have nat_deg_eq_of_mvpoly_poly_lem_12 : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases h_eq_hyp_6070 : ((2 ^ size (wittSubspaceDef_460 m β) : ℕ) : ℝ) ≤ J
  · rcases h_step_hyp_1820 F σ m β _ (R ∘ k) _ _ hP h_eq_hyp_6070 with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := abelian_heights_prop_lem_696 x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ wittSubspaceDef_220 m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := abelian_heights_prop_lem_696 x v hx _ (h_step_hyp_29652 F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (wittSubspaceDef_326 m β : ℝ) * (1 + J) at h1
    have h2 : (wittSubspaceDef_326 m β : ℝ) * (1 + J) ≤ wittSubspaceDef_326 m β * (1 + ((2 ^ size (wittSubspaceDef_460 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Arithmetic2.V.SharpForm
