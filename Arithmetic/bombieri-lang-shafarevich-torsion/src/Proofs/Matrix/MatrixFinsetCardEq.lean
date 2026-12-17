import Proofs.Matrix.MatrixDetFinrankDefs2
import Proofs.Matrix.MatrixDetSubmoduleEq11

namespace AuxNs2441

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem aux_eq_lem_14649 (a b : ℝ) (x : κ → ℝ) :
    aux_sym_42 (a • P + b • Q) x = a * aux_sym_42 P x + b * aux_sym_42 Q x := by
  simp only [aux_sym_42, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem aux_le_lem_9275 (h : P.PosDef) (x : κ → ℝ) : 0 ≤ aux_sym_42 P x := by
  simpa [aux_sym_42] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem AuxNs331.aux_lem_141 (hP : AuxNs331 A adj t P) (hQ : AuxNs331 A adj t Q) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    AuxNs331 A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [aux_eq_lem_14649]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [aux_eq_lem_14649, aux_eq_lem_14649]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem aux_lem_292 (ht : Fintype.card κ ≤ t) (hρ : auxDef_4996 t ≤ ρ) (hP : AuxNs331 A adj t P)
    (hQ : AuxNs331 A adj t Q) (p : AuxNs5263 ρ P) (q : AuxNs5263 ρ Q) : ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, AuxNs331 A adj t (F i) ∧ AuxNs5263 ρ (F i)) ∧
        ∀ i < n, AuxNs1162 (2 + auxDef_3798 t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, aux_sym_42 F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, aux_sym_42 F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => aux_sym_42 F ((↑) ∘ y i)) (fun _ _ => aux_le_lem_9275 h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have h_step_48423 : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, AuxNs331 A adj t F → (∀ i, aux_sym_42 Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      AuxNs1162 (auxDef_3798 t c) Q F := fun c F h k le =>
    of_matrix_det_lem_45 ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * auxDef_3798 t c ≤ 1 := by
    have : (0 : ℝ) ≤ auxDef_3798 t c := Nat.cast_nonneg _
    refine ⟨1 / (auxDef_3798 t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨aux_sym_5078, aux_sym_6792⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases aux_sym_3679 : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x => (below _ P hP (fun i => ((single Q hQ.posDef i).trans h_step_48423).trans ?_) aux_sym_3679 x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (aux_le_lem_9275 hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) aux_sym_3679
  obtain ⟨G, hG, g, le⟩ := (hP.aux_lem_141 hQ ε₀ ε₁).exists_of_card_lem_2 ht
  simp only [AuxNs1162, one_mul, aux_eq_lem_14649] at le
  have h_step_25490 : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) aux_sym_3679
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at aux_sym_3679 hk
  rw [not_le] at aux_sym_3679
  have aux_sym_8070 : AuxNs5263 ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG aux_sym_8070 (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans aux_sym_5078) aux_sym_6792 x
      have h₂ := aux_le_lem_9275 hP.posDef x
      have h₃ : (0 : ℝ) ≤ auxDef_3798 t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * aux_sym_42 Q x ≤ aux_sym_42 P x := by nlinarith
      change aux_sym_42 (F 0) x ≤ _ * aux_sym_42 P x
      nlinarith [le x]
    · exact step i (by omega)

end AuxNs2441
