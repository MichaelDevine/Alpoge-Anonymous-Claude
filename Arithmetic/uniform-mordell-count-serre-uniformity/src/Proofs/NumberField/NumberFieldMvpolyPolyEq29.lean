module

public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Polynomial
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440

variable {K : Type} [Field K]

private lemma coeff_eval_eq_of_poly_lem_9 {R : Type*} [CommSemiring R] {p : R[X]}
    (h : p.natDegree ≤ 1) (x : R) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma coeff_eq_of_poly_lem_20 {Q : K[X][X]} (hQ : auxDef_682 Q 1) (x y : K) :
    Q.evalEval x y = (Q.coeff 1).coeff 1 * x * y + (Q.coeff 0).coeff 1 * x +
      (Q.coeff 1).coeff 0 * y + (Q.coeff 0).coeff 0 := by
  rw [evalEval, coeff_eval_eq_of_poly_lem_9 hQ.1, eval_add, eval_mul, eval_C,
    coeff_eval_eq_of_poly_lem_9 (hQ.2 1), coeff_eval_eq_of_poly_lem_9 (hQ.2 0)]
  ring

private lemma coeff_ne_of_poly_lem {Q : K[X][X]} (hQ : auxDef_682 Q 1) (h0 : Q ≠ 0) :
    ((Q.coeff 1).coeff 1, (Q.coeff 0).coeff 1, (Q.coeff 1).coeff 0, (Q.coeff 0).coeff 0) ≠
      (0, 0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h_step_11541, aux_sym_3145, h_step_42554, h_step_44196⟩ := h
  refine h0 (Polynomial.ext fun i ↦ Polynomial.ext fun j ↦ ?_)
  rw [coeff_zero, coeff_zero]
  rcases lt_or_ge 1 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt hi), coeff_zero]
  rcases lt_or_ge 1 j with hj | hj
  · exact coeff_eq_zero_of_natDegree_lt ((hQ.2 i).trans_lt hj)
  interval_cases i <;> interval_cases j <;> assumption

variable [NumberField K]

private lemma eq_of_alg_hom_lem_246 (σ : K ≃ₐ[ℚ] K) (S : Set K) (R : K × K → Prop) :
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

private lemma aux_sym_6747 {σ : K ≃ₐ[ℚ] K} {S : Set K} (hS : algHomDef_186 σ S)
    {p q : K × K} (hp : p ∈ (fun z ↦ (z, σ z)) '' S) (hq : q ∈ (fun z ↦ (z, σ z)) '' S) :
    IsSquare ((p.1 - q.1) * (p.2 - q.2)) := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨r, hr⟩ := hS z hz w hw
  exact ⟨r, by rw [← map_sub, hr, sq]⟩

private lemma aux_sym_3193 (hswap : auxDef_9091) {B n N' : ℕ}
    (h_step_44751 : numberFieldPolyFinrankDef_24 n 2 N') {σ : K ≃ₐ[ℚ] K} {S : Set K} (hK : finrank ℚ K = 2)
    (hS : algHomDef_186 σ S) (hB : algHomDef_250 σ S B) {Q : K[X][X]} (hQ : Irreducible Q)
    (aux_sym_8921 : auxDef_682 Q n) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}.encard ≤ (B + N' : ℕ) := by
  set T := {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}
  obtain ⟨hiff, hss, hirr, heval⟩ := hswap K Q
  have hN' : ((N' : ℕ) : ℕ∞) ≤ (B + N' : ℕ) := by exact_mod_cast Nat.le_add_left N' B
  by_cases h2 : 2 ≤ Q.natDegree
  · exact (h_step_44751 K Q T hK hQ h2 aux_sym_8921 (fun p hp ↦ hp.2)
      fun p hp q hq ↦ aux_sym_6747 hS hp.1 hq.1).trans hN'
  by_cases h2' : 2 ≤ (Bivariate.swap Q).natDegree
  · have h_step_13311 : auxDef_682 (Bivariate.swap Q) n := ((hswap K _).1 n).2
      ⟨((hiff n).1 aux_sym_8921).2, by rw [hss]; exact ((hiff n).1 aux_sym_8921).1⟩
    have hT := h_step_44751 K _ (Prod.swap '' T) hK (hirr hQ) h2' h_step_13311
      (by rintro _ ⟨p, hp, rfl⟩; rw [Prod.fst_swap, Prod.snd_swap, heval]; exact hp.2)
      (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap, mul_comm]
        exact aux_sym_6747 hS hp.1 hq.1)
    rw [Prod.swap_injective.encard_image] at hT
    exact hT.trans hN'
  have h_step_8187 : auxDef_682 Q 1 := ((hiff 1).2 ⟨by omega, by omega⟩)
  refine (le_of_eq (eq_of_alg_hom_lem_246 σ S _)).trans ?_
  refine le_trans ?_ ((hB _ _ _ _ (coeff_ne_of_poly_lem h_step_8187 hQ.ne_zero)).trans
    (by exact_mod_cast Nat.le_add_right B N'))
  refine Set.encard_le_encard fun z hz ↦ ⟨hz.1, ?_⟩
  rw [← hz.2, coeff_eq_of_poly_lem_20 h_step_8187]

theorem aux_lem_7854 : auxDef_11505 := by
  intro h_step_9400 hswap h_step_6774 h_step_17512 B n N N' h_step_25907 h_step_44751 K _ _ σ S hK hS hB
  have hle : ((N : ℕ) : ℕ∞) + (2 * n * (B + N') : ℕ) + 1 = (N + 2 * n * (B + N') + 1 : ℕ) := by
    push_cast; rfl
  rcases le_or_gt S.encard N with hN | hN
  · exact hN.trans (by exact_mod_cast (by omega : N ≤ N + 2 * n * (B + N') + 1))
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hPdeg, hoff⟩ := h_step_25907 K σ S hK hS hB hN
  obtain ⟨hinj, -, h_step_3480, h_step_32280⟩ := h_step_9400 K σ S a b c hab hac hbc
  set S' := aux_sym_243 a b c '' (S \ {c})
  have hS' : algHomDef_186 σ S' := h_step_3480 ha hb hc hS
  obtain ⟨G, h_step_41509, h_step_53182, h_step_15831⟩ := h_step_6774 K P n hP0 hPdeg
  have hon : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0}.encard ≤ (2 * n * (B + N') : ℕ) := by
    have h := h_step_17512 K ((fun z ↦ (z, σ z)) '' S') n (B + N')
      (fun Q hQ aux_sym_8921 ↦ aux_sym_3193 hswap h_step_44751 hK hS' (h_step_32280 B hB) hQ aux_sym_8921) G h_step_41509 h_step_53182
    rw [eq_of_alg_hom_lem_246] at h
    simpa only [h_step_15831] using h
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

end AuxNs3019.AuxNs4487
