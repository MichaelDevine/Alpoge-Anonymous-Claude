import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyIdealRingHomEq12
import Proofs.MvPolynomial.MvpolyIdealFinsetNeZero
import Proofs.MvPolynomial.MvpolyIdealFinsetEq5
import Proofs.MvPolynomial.MvpolyIdealAlgHom7

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

variable {L : Type} [Field L]

private lemma mem_of_mvpoly_ideal_lem_28 {P : Ideal (MvPolynomial (Fin 3) L)} {a : L} (ha : a ≠ 0)
    {p : MvPolynomial (Fin 3) L} (h : C a * p ∈ P) : p ∈ P := by
  have := P.mul_mem_left (C a⁻¹) h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul] at this

private lemma mvpoly_ideal_le_lem_6 {P : Ideal (MvPolynomial (Fin 3) L)} (hX : ∀ i, X i ∈ P) :
    (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)) ≤ P := by
  intro p hp
  rw [mem_vanishingIdeal_singleton_iff] at hp
  replace hp : eval 0 p = 0 := by simpa using hp
  have h_step_26873 : p ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial (Fin 3) L)) := by
    rw [mem_ideal_span_X_image]
    intro d hd
    have aux_sym_6653 : d ≠ 0 := by
      rintro rfl
      rw [mem_support_iff, ← constantCoeff_eq, ← eval_zero] at hd
      exact hd hp
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp aux_sym_6653
    exact ⟨i, Set.mem_univ _, hi⟩
  refine (Ideal.span_le.mpr ?_) h_step_26873
  rintro _ ⟨i, -, rfl⟩
  exact hX i

private lemma mem_of_mvpoly_ideal_lem_27 {P : Ideal (MvPolynomial (Fin 3) L)} (hX : ¬ ∀ i, X i ∈ P) :
    {t : L | C (t ^ 2) * X 0 + C t * X 1 + X 2 ∈ P}.Finite := by
  by_contra h_step_50490
  have hinf : Set.Infinite {t : L | C (t ^ 2) * X 0 + C t * X 1 + X 2 ∈ P} := h_step_50490
  obtain ⟨t₁, h₁⟩ := Set.Infinite.nonempty hinf
  obtain ⟨t₂, h₂, h₂₁⟩ := (hinf.sdiff (Set.finite_singleton t₁)).nonempty
  obtain ⟨t₃, h₃, h₃₁₂⟩ := (hinf.sdiff ((Set.finite_singleton t₂).insert t₁)).nonempty
  simp only [Set.mem_singleton_iff] at h₂₁
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h₃₁₂
  simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
  have hu : ∀ s u : L, s ≠ u → C (s ^ 2) * X 0 + C s * X 1 + X 2 ∈ P →
      C (u ^ 2) * X 0 + C u * X 1 + X 2 ∈ P → C (s + u) * X 0 + X 1 ∈ P := by
    intro s u aux_sym_10045 hs hu
    refine mem_of_mvpoly_ideal_lem_28 (sub_ne_zero.mpr aux_sym_10045) ?_
    have := P.sub_mem hs hu
    convert this using 1
    simp only [map_pow, map_add, map_sub]
    ring
  have h12 := hu t₂ t₁ h₂₁ h₂ h₁
  have h13 := hu t₃ t₁ h₃₁₂.1 h₃ h₁
  have h_step_54353 : X 0 ∈ P := by
    refine mem_of_mvpoly_ideal_lem_28 (sub_ne_zero.mpr h₃₁₂.2) ?_
    have := P.sub_mem h13 h12
    convert this using 1
    simp only [map_add, map_sub]
    ring
  have hX1 : X 1 ∈ P := by
    have := P.sub_mem h12 (P.mul_mem_left (C (t₂ + t₁)) h_step_54353)
    simpa using this
  have hX2 : X 2 ∈ P := by
    have := P.sub_mem (P.sub_mem h₁ (P.mul_mem_left (C (t₁ ^ 2)) h_step_54353)) (P.mul_mem_left (C t₁) hX1)
    convert this using 1
    ring
  exact hX fun i => by fin_cases i <;> assumption

private lemma ideal_mem_of_mvpoly_lem_4 [IsAlgClosed L]
    (h3 : 3 ≤ (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)).height)
    (A B : MvPolynomial (Fin 3) L) :
    ∃ t : L, ∀ P ∈ (Ideal.span {A, B}).minimalPrimes, C (t ^ 2) * X 0 + C t * X 1 + X 2 ∉ P := by
  classical
  have hfin : ∀ P ∈ (Ideal.span {A, B}).minimalPrimes,
      {t : L | C (t ^ 2) * X 0 + C t * X 1 + X 2 ∈ P}.Finite := by
    intro P hP
    refine mem_of_mvpoly_ideal_lem_27 fun hX => ?_
    have hle : P.height ≤ 2 := by
      have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := {A, B}) (by simpa using hP)
      exact this.trans (by exact_mod_cast Finset.card_le_two)
    have := (h3.trans (Ideal.height_mono (mvpoly_ideal_le_lem_6 hX))).trans hle
    norm_num at this
  have hS := Set.Finite.biUnion (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _) hfin
  obtain ⟨t, ht⟩ := hS.infinite_compl.nonempty
  refine ⟨t, fun P hP hmem => ht ?_⟩
  exact Set.mem_biUnion hP hmem

private lemma aux_lem_31713 [IsAlgClosed L] (F : Fin 3 → MvPolynomial (Fin 3) L)
    (hF : ∀ x, (∀ i, eval x (F i) = 0) → x = 0) {l : MvPolynomial (Fin 3) L} (hl : eval 0 l = 0) :
    ∃ e : ℕ, l ^ e ∈ Ideal.span (Set.range F) := by
  have hsub : zeroLocus L (Ideal.span (Set.range F)) ⊆ {0} := by
    intro x hx
    rw [zeroLocus_span] at hx
    exact hF x fun i => by simpa [coe_aeval_eq_eval] using hx (F i) ⟨i, rfl⟩
  have hmem : l ∈ vanishingIdeal L (zeroLocus L (Ideal.span (Set.range F))) :=
    vanishingIdeal_anti_mono hsub (by rw [mem_vanishingIdeal_singleton_iff]; simpa using hl)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  exact hmem


theorem aux_lem_10901 : AuxNs2876 := by
  intro L _ _
  have hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0 :=
    fun ha hb hG hH => MvpolyIdealNs15.eval_eq_zero_of_mvpoly_lem_3 ha hb hG hH
  have hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a →
      B.IsHomogeneous b → E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B :=
    fun hA hB hE hc h_step_37854 h => MvpolyIdealNs.of_mvpoly_eval_lem_14 hz hA hB hE hc h_step_37854 h
  refine ⟨fun a b G H ha hb hG hH => hz ha hb hG hH, ?_⟩
  intro m F q hF aux_sym_6647 hq hsum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (hq 0) (Nat.not_lt_zero _)
  have h1 : F 1 ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0, hx2⟩ := hz hm hm (hF 0) (hF 2)
    refine hx (aux_sym_6647 x fun n => ?_)
    match n with
    | 0 => exact hx0
    | 1 => rw [h, map_zero]
    | 2 => exact hx2
  have h2 : F 2 ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0, hx1⟩ := hz hm hm (hF 0) (hF 1)
    refine hx (aux_sym_6647 x fun n => ?_)
    match n with
    | 0 => exact hx0
    | 1 => exact hx1
    | 2 => rw [h, map_zero]
  have hzero' : ∀ x, eval x (F 1) = 0 → eval x (F 2) = 0 → eval x (F 0) = 0 → x = 0 := by
    intro x hx1 hx2 hx0
    refine aux_sym_6647 x fun n => ?_
    match n with
    | 0 => exact hx0
    | 1 => exact hx1
    | 2 => exact hx2
  have hrel : IsRelPrime (F 1) (F 2) := hcop (hF 1) (hF 2) (hF 0) hm h1 hzero'
  obtain ⟨t, ht⟩ := ideal_mem_of_mvpoly_lem_4 MvpolyIdealNs15.mvpoly_ideal_le_lem_10
    (F 1) (F 2)
  have aux_sym_2961 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have hreg : ∀ g, (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {F 1, F 2} →
      g ∈ Ideal.span {F 1, F 2} :=
    fun g hg => MvpolyIdealNs10.ideal_mem_of_mvpoly_eval_lem_2 hz hcop hm (hF 1) (hF 2) t
      (MvpolyIdealNs2.eq_zero_of_mvpoly_ideal_lem_5 (hF 1) (hF 2) aux_sym_2961 h1 hrel ht) hg
  have h_step_9613 : eval 0 (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = 0 := by simp
  obtain ⟨e, he⟩ := aux_lem_31713 F aux_sym_6647 h_step_9613
  rw [Fin.sum_univ_three] at hsum
  have h_step_17656 : q 0 * F 0 ∈ Ideal.span {F 1, F 2} := by
    have : q 0 * F 0 = -(q 1 * F 1 + q 2 * F 2) := by linear_combination hsum
    rw [this]
    exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  have aux_sym_5406 : (C (t ^ 2) * X 0 + C t * X 1 + X 2) ^ e * q 0 ∈ Ideal.span {F 1, F 2} := by
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp he
    rw [← hc, Fin.sum_univ_three]
    have e1 : (c 0 * F 0 + c 1 * F 1 + c 2 * F 2) * q 0 =
        c 0 * (q 0 * F 0) + (c 1 * q 0) * F 1 + (c 2 * q 0) * F 2 := by ring
    rw [e1]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_step_17656)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have key : ∀ n : ℕ, ∀ g, (C (t ^ 2) * X 0 + C t * X 1 + X 2) ^ n * g ∈ Ideal.span {F 1, F 2} →
      g ∈ Ideal.span {F 1, F 2} := by
    intro n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih =>
      intro g hg
      refine hreg _ (ih _ ?_)
      rwa [pow_succ, mul_assoc] at hg
  have aux_sym_2439 : q 0 = 0 := MvpolyIdealNs.eq_zero_of_mvpoly_ideal_lem_10 (hF 1) (hF 2) (key e _ aux_sym_5406) (hq 0)
  rw [aux_sym_2439, zero_mul, zero_add] at hsum
  have hdvd : F 2 ∣ q 1 * F 1 := ⟨-q 2, by linear_combination hsum⟩
  have aux_sym_1386 : q 1 = 0 := by
    obtain ⟨k, hk⟩ := hrel.symm.dvd_of_dvd_mul_right hdvd
    by_contra hne1
    have aux_sym_6142 : k ≠ 0 := by rintro rfl; exact hne1 (by rw [hk, mul_zero])
    have := hq 1
    rw [hk, totalDegree_mul_of_isDomain h2 aux_sym_6142, (hF 2).totalDegree h2] at this
    omega
  rw [aux_sym_1386, zero_mul, zero_add] at hsum
  have aux_sym_5010 : q 2 = 0 := (mul_eq_zero.mp hsum).resolve_right h2
  funext i
  fin_cases i <;> simp [aux_sym_2439, aux_sym_1386, aux_sym_5010]

end aux_sym_5167.aux_sym_7962.AuxNs1513
