import Proofs.NumberField.NumberFieldPlaceDerivation2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Height aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs6779

variable {σ ν μ F : Type}

theorem mvpoly_eq_zero_of_option_lem_5 [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (aux_sym_100 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem eq_of_mvpoly_option_lem_12 (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (aux_sym_100 (R ∘ k) l) = aux_sym_100 R (k l) := by
  simp only [aux_sym_100, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem mvpoly_aeval_of_option_lem_2 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (aux_sym_100 (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (aux_sym_100 R (k l))) := by
  rw [← eq_of_mvpoly_option_lem_12 R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem mvpoly_matrix_of_option_lem [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (aux_sym_100 (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (aux_sym_100 R (k i))) := by
  ext i j
  rw [Matrix.of_apply, mvpoly_aeval_of_option_lem_2 R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, mvpoly_eq_zero_of_option_lem_5 R (hk.ne (Ne.symm hij)), map_zero]

theorem of_mvpoly_option_lem_23 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : AuxNs332 (aux_sym_100 R) x v) :
    AuxNs332 (aux_sym_100 (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, aux_sym_6395, aux_sym_6589, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (aux_sym_100 R l)) ≠ 0 := by
    have := mvpoly_matrix_of_option_lem R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (aux_sym_100 R i))) = _ from this,
      Matrix.det_diagonal] at aux_sym_6395
    exact fun l => Finset.prod_ne_zero_iff.1 aux_sym_6395 l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => aux_sym_6589 s t, fun s l => ?_⟩
  · rw [← aeval_rename, eq_of_mvpoly_option_lem_12]
    exact h0 (k l)
  · rw [mvpoly_matrix_of_option_lem R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have aux_sym_8036 : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [mvpoly_eq_zero_of_option_lem_5 R aux_sym_8036, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (mvpoly_aeval_of_option_lem_2 R hk x m l)

theorem aux_ne_zero_lem_411 [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : matrixDetDef_2 x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem of_number_field_lem_89 [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : auxDef_4412 (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : auxDef_4412 x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), matrixDetDef_2 x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := aux_ne_zero_lem_411 x v I hI s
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

end AuxNs6779

open AuxNs6779 in
theorem aux_sym_4715 : AuxNs6779 := by
  intro h_step_1583 h_step_26201 h_step_22159 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with aux_sym_5952
  have h_step_35628 : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have aux_sym_5102 : 0 < aux_sym_3113 m β := by unfold aux_sym_3113; positivity
  have hE : 2 ^ size (auxDef_5744 m β) ≤ auxDef_2572 m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ aux_sym_5102).trans (h_step_22159 m β))
  by_cases h_step_31574 : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := h_step_31574
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at h_step_31574
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : numberFieldMvpolyFinrankDef_118 m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      of_mvpoly_option_lem_23 R hk x v hT⟩
    rintro (i | j)
    · exact h_step_31574 i
    · exact (e j).2
  have hN : (aux_sym_3113 m β : ℝ) * (1 + ((2 ^ size (auxDef_5744 m β) : ℕ) : ℝ)) ≤ auxDef_2572 m β := by
    exact_mod_cast h_step_22159 m β
  have aux_sym_3318 : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases h_step_34892 : ((2 ^ size (auxDef_5744 m β) : ℕ) : ℝ) ≤ J
  · rcases h_step_1583 F σ m β _ (R ∘ k) _ _ hP h_step_34892 with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := of_number_field_lem_89 x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ auxDef_2572 m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := of_number_field_lem_89 x v hx _ (h_step_26201 F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (aux_sym_3113 m β : ℝ) * (1 + J) at h1
    have h2 : (aux_sym_3113 m β : ℝ) * (1 + J) ≤ aux_sym_3113 m β * (1 + ((2 ^ size (auxDef_5744 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end aux_sym_5167.V.AuxNs1303
