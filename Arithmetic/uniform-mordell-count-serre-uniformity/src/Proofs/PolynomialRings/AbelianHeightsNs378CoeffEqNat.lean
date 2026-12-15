module

public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Polynomial
open Corollaries.Curves Corollaries.WittSubspaceNs402

variable {K : Type} [Field K]

private lemma coeff_eq_of_nat_deg_lem_38 {R : Type*} [CommSemiring R] {p : R[X]}
    (h : p.natDegree ≤ 1) (x : R) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma coeff_eq_lem_276 {Q : K[X][X]} (hQ : DegreeLe Q 1) (x y : K) :
    Q.evalEval x y = (Q.coeff 1).coeff 1 * x * y + (Q.coeff 0).coeff 1 * x +
      (Q.coeff 1).coeff 0 * y + (Q.coeff 0).coeff 0 := by
  rw [evalEval, coeff_eq_of_nat_deg_lem_38 hQ.1, eval_add, eval_mul, eval_C,
    coeff_eq_of_nat_deg_lem_38 (hQ.2 1), coeff_eq_of_nat_deg_lem_38 (hQ.2 0)]
  ring

private lemma coeff_ne_lem_2 {Q : K[X][X]} (hQ : DegreeLe Q 1) (h0 : Q ≠ 0) :
    ((Q.coeff 1).coeff 1, (Q.coeff 0).coeff 1, (Q.coeff 1).coeff 0, (Q.coeff 0).coeff 0) ≠
      (0, 0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h_step_hyp_13094, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_49946⟩ := h
  refine h0 (Polynomial.ext fun i ↦ Polynomial.ext fun j ↦ ?_)
  rw [coeff_zero, coeff_zero]
  rcases lt_or_ge 1 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt hi), coeff_zero]
  rcases lt_or_ge 1 j with hj | hj
  · exact coeff_eq_zero_of_natDegree_lt ((hQ.2 i).trans_lt hj)
  interval_cases i <;> interval_cases j <;> assumption

variable [NumberField K]

private lemma ncard_abs_mem_lem (σ : K ≃ₐ[ℚ] K) (S : Set K) (R : K × K → Prop) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | R p}.encard = {z ∈ S | R (z, σ z)}.encard := by
  have hinj : Function.Injective fun z : K ↦ (z, σ z) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← hinj.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hR⟩
    exact ⟨z, ⟨hz, hR⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hR⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hR⟩

private lemma polynomial_rings_prop_lem_1236 {σ : K ≃ₐ[ℚ] K} {S : Set K} (hS : IsPolynomialRingsExistsPred344 σ S)
    {p q : K × K} (hp : p ∈ (fun z ↦ (z, σ z)) '' S) (hq : q ∈ (fun z ↦ (z, σ z)) '' S) :
    IsSquare ((p.1 - q.1) * (p.2 - q.2)) := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨r, hr⟩ := hS z hz w hw
  exact ⟨r, by rw [← map_sub, hr, sq]⟩

private lemma ncard_abs_eq_zero_of_finrank_irred_lem (hswap : IsCoreArithmeticExistsPred336) {B n N' : ℕ}
    (h_lt_hyp_1852 : IsPolyFinrankIrredEqZeroPred n 2 N') {σ : K ≃ₐ[ℚ] K} {S : Set K} (hK : finrank ℚ K = 2)
    (hS : IsPolynomialRingsExistsPred344 σ S) (hB : IsNcardAbsEqZeroPred4 σ S B) {Q : K[X][X]} (hQ : Irreducible Q)
    (IsPolyCoeffNatDegLePred6 : DegreeLe Q n) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}.encard ≤ (B + N' : ℕ) := by
  set T := {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}
  obtain ⟨hiff, hss, hirr, heval⟩ := hswap K Q
  have hN' : ((N' : ℕ) : ℕ∞) ≤ (B + N' : ℕ) := by exact_mod_cast Nat.le_add_left N' B
  by_cases h2 : 2 ≤ Q.natDegree
  · exact (h_lt_hyp_1852 K Q T hK hQ h2 IsPolyCoeffNatDegLePred6 (fun p hp ↦ hp.2)
      fun p hp q hq ↦ polynomial_rings_prop_lem_1236 hS hp.1 hq.1).trans hN'
  by_cases h2' : 2 ≤ (Bivariate.swap Q).natDegree
  · have h_finrank_le_hyp_42 : DegreeLe (Bivariate.swap Q) n := ((hswap K _).1 n).2
      ⟨((hiff n).1 IsPolyCoeffNatDegLePred6).2, by rw [hss]; exact ((hiff n).1 IsPolyCoeffNatDegLePred6).1⟩
    have hT := h_lt_hyp_1852 K _ (Prod.swap '' T) hK (hirr hQ) h2' h_finrank_le_hyp_42
      (by rintro _ ⟨p, hp, rfl⟩; rw [Prod.fst_swap, Prod.snd_swap, heval]; exact hp.2)
      (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap, mul_comm]
        exact polynomial_rings_prop_lem_1236 hS hp.1 hq.1)
    rw [Prod.swap_injective.encard_image] at hT
    exact hT.trans hN'
  have h_step_hyp_9322 : DegreeLe Q 1 := ((hiff 1).2 ⟨by omega, by omega⟩)
  refine (le_of_eq (ncard_abs_mem_lem σ S _)).trans ?_
  refine le_trans ?_ ((hB _ _ _ _ (coeff_ne_lem_2 h_step_hyp_9322 hQ.ne_zero)).trans
    (by exact_mod_cast Nat.le_add_right B N'))
  refine Set.encard_le_encard fun z hz ↦ ⟨hz.1, ?_⟩
  rw [← hz.2, coeff_eq_lem_276 h_step_hyp_9322]

theorem polynomial_rings_eq_lem_1686 : IsPolynomialRingsEqPred1360 := by
  intro h_step_hyp_10702 hswap h_step_hyp_7706 h_step_hyp_19782 B n N N' h_mem_hyp_2010 h_lt_hyp_1852 K _ _ σ S hK hS hB
  have hle : ((N : ℕ) : ℕ∞) + (2 * n * (B + N') : ℕ) + 1 = (N + 2 * n * (B + N') + 1 : ℕ) := by
    push_cast; rfl
  rcases le_or_gt S.encard N with hN | hN
  · exact hN.trans (by exact_mod_cast (by omega : N ≤ N + 2 * n * (B + N') + 1))
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hPdeg, hoff⟩ := h_mem_hyp_2010 K σ S hK hS hB hN
  obtain ⟨hinj, -, h_step_hyp_3962, h_step_hyp_36576⟩ := h_step_hyp_10702 K σ S a b c hab hac hbc
  set S' := tensorLiouvilleDef_8 a b c '' (S \ {c})
  have hS' : IsPolynomialRingsExistsPred344 σ S' := h_step_hyp_3962 ha hb hc hS
  obtain ⟨G, h_ne_zero_hyp_1506, h_supp_le_hyp_2, h_eq_hyp_2758⟩ := h_step_hyp_7706 K P n hP0 hPdeg
  have hon : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0}.encard ≤ (2 * n * (B + N') : ℕ) := by
    have h := h_step_hyp_19782 K ((fun z ↦ (z, σ z)) '' S') n (B + N')
      (fun Q hQ IsPolyCoeffNatDegLePred6 ↦ ncard_abs_eq_zero_of_finrank_irred_lem hswap h_lt_hyp_1852 hK hS' (h_step_hyp_36576 B hB) hQ IsPolyCoeffNatDegLePred6) G h_ne_zero_hyp_1506 h_supp_le_hyp_2
    rw [ncard_abs_mem_lem] at h
    simpa only [h_eq_hyp_2758] using h
  have hsplit : S' ⊆ {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ∪
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0} := fun z hz ↦
    (em (MvPolynomial.aeval ![z, σ z] P = 0)).elim (fun h ↦ Or.inr ⟨hz, h⟩)
      fun h ↦ Or.inl ⟨hz, h⟩
  calc S.encard = (S \ {c}).encard + 1 := (Set.encard_sdiff_singleton_add_one hc).symm
    _ = S'.encard + 1 := by rw [(hinj.mono fun _ hz ↦ hz.2).encard_image]
    _ ≤ N + (2 * n * (B + N') : ℕ) + 1 := by
      gcongr
      exact (Set.encard_le_encard hsplit).trans
        ((Set.encard_union_le _ _).trans (add_le_add hoff hon))
    _ = (N + 2 * n * (B + N') + 1 : ℕ) := hle

end Corollaries.AbelianHeightsNs378
