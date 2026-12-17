module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4794
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_lem_27466 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_83 : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem mvpoly_lem_66 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m hm

private theorem aux_sym_413 : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_66 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem aux_lem_16499 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 hP

private theorem aux_lem_33424 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_le_lem_8643 (hP : aux_sym_388 g P) : P.support.card ≤ 2 ^ g :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem aux_sym_3880 (h : AuxNs6360 N w x) (hN : N ≤ N') : AuxNs6360 N' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ := h
  exact ⟨a, b, aux_lem_27466 hN ha, aux_lem_27466 hN hb, aux_sym_989, hx⟩

theorem aeval_lem_77 {P : MvPolynomial ι ℤ} (hP : aux_sym_388 N P) : AuxNs6360 N w (aeval w P) :=
  ⟨P, 1, hP, aux_sym_413, by simp, by simp⟩

private theorem aux_lem_1836 : AuxNs6360 0 w (0 : K) :=
  ⟨0, 1, mvpoly_lem_83, aux_sym_413, by simp, by simp⟩

private theorem aux_lem_8413 : AuxNs6360 0 w (1 : K) :=
  ⟨1, 1, aux_sym_413, aux_sym_413, by simp, by simp⟩

theorem aux_lem_32494 (hx : AuxNs6360 N w x) (hy : AuxNs6360 N' w y) : AuxNs6360 (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_step_1158, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', aux_lem_33424 (aux_lem_8754 ha hb')
    (by simpa [Nat.add_comm] using aux_lem_8754 hb ha'), aux_lem_27466 (by omega) (aux_lem_8754 hb hb'),
    by rw [map_mul]; exact mul_ne_zero aux_sym_989 h_step_1158, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem aux_lem_32900 (hx : AuxNs6360 N w x) : AuxNs6360 N w (-x) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ := hx
  exact ⟨-a, b, aux_lem_16499 ha, hb, aux_sym_989, by rw [map_neg, ← hx]; ring⟩

theorem aux_lem_9051 (hx : AuxNs6360 N w x) (hy : AuxNs6360 N' w y) : AuxNs6360 (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact aux_lem_32494 hx (aux_lem_32900 hy)

theorem aux_lem_33085 (hx : AuxNs6360 N w x) (hy : AuxNs6360 N' w y) : AuxNs6360 (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_step_1158, hy⟩ := hy
  refine ⟨a * a', b * b', aux_lem_8754 ha ha', aux_lem_8754 hb hb',
    by rw [map_mul]; exact mul_ne_zero aux_sym_989 h_step_1158, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem aux_lem_26012 (hx : AuxNs6360 N w x) (hy : AuxNs6360 N' w y) (h0 : y ≠ 0) :
    AuxNs6360 (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_step_1158, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero h_step_1158 h0
  refine ⟨a * b', b * a', aux_lem_8754 ha hb', aux_lem_8754 hb ha',
    by rw [map_mul]; exact mul_ne_zero aux_sym_989 ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem sum_lem_247 {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, AuxNs6360 N w (f j)) :
    AuxNs6360 (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_lem_1836 : AuxNs6360 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := aux_lem_32494 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact aux_sym_3880 hs (le_of_eq (by ring))

private theorem aux_lem_15565 (hx : AuxNs6360 N w x) (k : ℕ) : AuxNs6360 (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (aux_lem_8413 : AuxNs6360 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_33085 ih hx

private theorem sum_prod_mem_of_finset_lem_34 {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, AuxNs6360 (g j) w (f j)) : AuxNs6360 (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_lem_8413 : AuxNs6360 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact aux_lem_33085 (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aeval_of_mvpoly_lem_50 {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 M P) (u : σ → K)
    (hu : ∀ j, AuxNs6360 N w (u j)) : AuxNs6360 (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have h_step_12338 : ∀ α ∈ P.support, AuxNs6360 (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : AuxNs6360 M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : aux_sym_388 M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        mvpoly_lem_66 _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using aeval_lem_77 (w := w) hC
    have aux_sym_8200 : AuxNs6360 ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact sum_prod_mem_of_finset_lem_34 _ _ _ fun j _ => aux_lem_15565 (hu j) (α j)
    have aux_sym_8921 : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N aux_sym_8921
    exact aux_sym_3880 (aux_lem_33085 hc aux_sym_8200) (by omega)
  rw [P.as_sum, map_sum]
  exact aux_sym_3880 (sum_lem_247 _ _ h_step_12338) (Nat.mul_le_mul_right _ (aux_le_lem_8643 hP))

end AuxNs3019.AuxNs3294.AuxNs4794
