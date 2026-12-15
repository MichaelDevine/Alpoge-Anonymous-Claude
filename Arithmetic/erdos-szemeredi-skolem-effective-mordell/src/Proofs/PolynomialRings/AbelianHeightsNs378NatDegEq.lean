module
public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open Polynomial Corollaries.Curves

variable {K : Type} [Field K]

private lemma nat_deg_eq_lem_50 {a b : K[X][X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natDegree + (Bivariate.swap (a * b)).natDegree =
      (a.natDegree + (Bivariate.swap a).natDegree) +
        (b.natDegree + (Bivariate.swap b).natDegree) := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  rw [map_mul, natDegree_mul ha hb, natDegree_mul ha' hb']
  ring

private lemma nat_deg_le_of_irred_lem_2 {Q : K[X][X]} (hQ : Irreducible Q) :
    1 ≤ Q.natDegree + (Bivariate.swap Q).natDegree := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ : Q.natDegree = 0 ∧ (Bivariate.swap Q).natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h₁, Bivariate.swap_C,
    natDegree_map_eq_of_injective C_injective] at h₂
  rw [eq_C_of_natDegree_eq_zero h₁, eq_C_of_natDegree_eq_zero h₂] at hQ
  have coeff_ne_zero_of_val_lem : (Q.coeff 0).coeff 0 ≠ 0 := by
    rintro h0
    simp [h0] at hQ
  exact hQ.not_isUnit (isUnit_C.2 (isUnit_C.2 coeff_ne_zero_of_val_lem.isUnit))

private lemma polynomial_rings_prop_lem_1172 (hswap : IsCoreArithmeticExistsPred336) {a b : K[X][X]} {n : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : DegreeLe (a * b) n) : DegreeLe a n ∧ DegreeLe b n := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  simp only [(hswap K _).1, map_mul, natDegree_mul ha hb, natDegree_mul ha' hb'] at h ⊢
  omega

private lemma ncard_abs_eq_zero_of_ideal_finrank_lem (hswap : IsCoreArithmeticExistsPred336) (Z : Set (K × K)) (n N : ℕ)
    (hQ : ∀ Q : K[X][X], Irreducible Q → DegreeLe Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N)
    (G : K[X][X]) (hG : G ≠ 0) (h_step_hyp_55716 : DegreeLe G n) :
    {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤
      ((G.natDegree + (Bivariate.swap G).natDegree) * N : ℕ) := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hG
  | unit u hu =>
    have hempty : {p ∈ Z | u.evalEval p.1 p.2 = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      exact (hu.map (evalEvalRingHom p.1 p.2)).ne_zero hp.2
    simp [hempty]
  | mul a i ha hi ih =>
    have matrix_linear_eq_zero_lem_1390 := hi.ne_zero
    obtain ⟨core_arithmetic_prop_lem_2620, han⟩ := polynomial_rings_prop_lem_1172 hswap matrix_linear_eq_zero_lem_1390 ha h_step_hyp_55716
    have hsub : {p ∈ Z | (i * a).evalEval p.1 p.2 = 0} ⊆
        {p ∈ Z | i.evalEval p.1 p.2 = 0} ∪ {p ∈ Z | a.evalEval p.1 p.2 = 0} := by
      rintro p ⟨h_step_hyp_57490, hp⟩
      rw [evalEval_mul, mul_eq_zero] at hp
      exact hp.imp (fun h ↦ ⟨h_step_hyp_57490, h⟩) fun h ↦ ⟨h_step_hyp_57490, h⟩
    have hμ := nat_deg_le_of_irred_lem_2 hi
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (N : ℕ∞) + ((a.natDegree + (Bivariate.swap a).natDegree) * N : ℕ) :=
        add_le_add (hQ i hi core_arithmetic_prop_lem_2620) (ih ha han)
      _ ≤ _ := by
        rw [nat_deg_eq_lem_50 matrix_linear_eq_zero_lem_1390 ha]
        norm_cast
        nlinarith

theorem polynomial_rings_eq_lem_4180 : IsPolynomialRingsEqPred1070 := by
  intro hswap K _ Z n N hQ G hG h_step_hyp_55716
  refine (ncard_abs_eq_zero_of_ideal_finrank_lem hswap Z n N hQ G hG h_step_hyp_55716).trans ?_
  have h := ((hswap K G).1 n).1 h_step_hyp_55716
  norm_cast
  exact Nat.mul_le_mul_right N (by omega)

end Corollaries.AbelianHeightsNs378
