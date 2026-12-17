module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem14
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3388
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aeval_of_mvpoly_lem_96 (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (AuxNs4389.aux_sym_9076 θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [AuxNs4389.aux_sym_9076]
  | add p q hp hq => simp only [AuxNs4389.aux_sym_9076, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [AuxNs4389.aux_sym_9076, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem mem_of_intermediate_field_alg_hom_lem_6 {G : ℕ → ℕ} (hG : AuxNs32.AuxNs263 G) (h_step_2695 : aux_sym_8606 G) (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ aux_sym_9536 m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ aux_sym_9536 m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.aux_sym_42 a o ξ D ∈ L ∧ aux_sym_9536 (G^[2] m) y (S.ω.aux_sym_42 a o ξ D) := by
  obtain ⟨_, h_step_10988, -⟩ := id hS
  choose q hq h_step_12378 using fun l => h_step_10988.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.aux_sym_42 a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, AuxNs3590.aux_sym_42]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_step_12378 l, aeval_of_mvpoly_lem_96]
    rfl
  have h_step_10583 : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := h_step_10988.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_step_2695.2 m)
  have hQb : aux_sym_388 (G m) Q := by
    have h := aux_sym_388.aux_sym_39 Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (mvpoly_lem_226 _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (h_step_2695.aux_sym_117 m).le
  refine ⟨hQ ▸ aeval_mem_of_mvpoly_lem_35 L w h_step_10583 Q, ?_⟩
  refine ((hG.2.1 : AuxNs32.aux_sym_309 G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, aux_sym_413 _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (AuxNs1802.alg_hom_lem_173 S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end AuxNs3019.AuxNs3294.AuxNs3388
