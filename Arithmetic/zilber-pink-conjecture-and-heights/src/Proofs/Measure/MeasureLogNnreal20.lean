module
public import Proofs.Measure.MeasureZmodNnreal32

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem AuxNs2219.split {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    AuxNs2219 ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).of_nnreal_lem θ, ((ha.1 P hP).1 α).aux_lem_464 θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem AuxNs2219.swap {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : AuxNs2219 ω S n fun P => Sum.elim (a P) (a' P)) :
    AuxNs2219 ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem AuxNs2219.aux_lem_60 {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : AuxNs2219 ω S n fun P => Sum.elim (a P) (a' P)) :
    AuxNs2219 ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith

private theorem AuxNs1686.AuxNs346.swap {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ}
    {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.AuxNs346 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.AuxNs346 ω S n (fun P => Sum.elim (a' P) (a P)) (Sum.elim q' q) B e := by
  have h1 := (h.of_nnreal_lem_238 (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).aux_sym_89 hst (Equiv.sumComm σ σ')
  exact h1.of_nnreal_lem_210 fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem AuxNs1686.AuxNs346.of_log_nnreal_lem_6 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, AuxNs5949 n (a P))
    (h_step_38524 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (h_step_38679 : AuxNs2627 ω S n fun _ : Unit => Q₀) (hQ₁ : AuxNs2627 ω S n fun _ : Unit => Q₁)
    (hQ₂ : AuxNs2627 ω S n fun _ : Unit => Q₂) (aux_sym_3145 : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1)
    (h : w.AuxNs346 ω S n (fun P (β : Fin (2 ^ r)) m μ => aux_sym_8131 (2 * t) β (a P m μ)) (fun _ => Q₀) B e) :
    w.AuxNs346 ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => aux_sym_8131 t k (a P m μ)) (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.2.1
  have h_step_52864 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_step_41095 : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have h_step_32498 : 2 / S = 1 / S + 1 / S := by ring
  have h_step_35900 : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have aux_sym_4440 : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have h_step_30513 : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_14798
    linarith
  have hF : AuxNs2219 ω S n fun P (β : Fin (2 ^ r)) m μ => aux_sym_8131 (2 * t) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).aux_sym_8131 _ _, fun β m μ => aux_sym_4440 _ (aux_le_lem_3651 _ _ _)⟩, ?_, h_step_38524⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (aux_lem_3515 h_step_38679 _) (aux_lem_3515 hQ₁ _) (fun _ => aux_sym_3145) (θ := t) (by linarith) (by linarith) (by linarith)
  have hF₁ : AuxNs2219 ω S n fun P => Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (aux_sym_8131 (2 * t) β (a P m μ)) t)
      (fun (β : Fin (2 ^ r)) m μ => aux_sym_8131 (2 * t) β (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_step_38524⟩
    · rintro (β | β)
      exacts [((ha P hP).aux_sym_8131 _ _).of_nnreal_lem t, ((ha P hP).aux_sym_8131 _ _).aux_lem_464 t]
    · rintro (β | β) m μ
      · exact aux_sym_4440 _ ((min_le_right _ _).trans h2t)
      · exact aux_sym_4440 _ (tsub_le_self.trans (aux_le_lem_3651 _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (aux_lem_20656 (aux_lem_3515 h_step_38679 _) (aux_lem_3515 hQ₁ _)) (aux_lem_3515 hQ₂ _)
    (by rintro (x | x); exacts [h_step_30513, h12]) (θ := 0) (by simp; linarith) (by linarith) (by linarith)
  have h_step_12117 := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap h_step_12117
  have h5 := h4.drop hreg h_step_12117.swap (aux_lem_20656 (aux_lem_3515 hQ₂ _) (aux_lem_20656 (aux_lem_3515 h_step_38679 _) (aux_lem_3515 hQ₁ _)))
    (by linarith) (by linarith)
  have aux_sym_10106 := h5.aux_sym_89 h_step_12117.swap.aux_lem_60 (auxDef_5066 r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (aux_sym_8131 (2 * t) β (a P m μ)) t)
        (fun (β : Fin (2 ^ r)) m μ => aux_sym_8131 (2 * t) β (a P m μ) - t) x m μ - 0 =
        aux_sym_8131 t (auxDef_5066 r x) (a P m μ) := by
    rintro P (β | β) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [aux_eq_lem_7722, eq_of_nnreal_lem_243]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [aux_eq_lem_7890, eq_of_nnreal_lem_263]
  have h7 := aux_sym_10106.of_nnreal_lem_210 (b := fun P (k : Fin (2 ^ (r + 1))) m μ => aux_sym_8131 t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((auxDef_5066 r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end aux_sym_9833
