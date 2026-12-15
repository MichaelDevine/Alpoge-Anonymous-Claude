import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1940MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs48TotDegNe
import Proofs.PolynomialRings.PolynomialRingsNs350MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs1274ZmodZmod22

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {L : Type} [Field L]

private lemma artin_galois_mem_of_mvpoly_poly_lem_84 {P : Ideal (MvPolynomial (Fin 3) L)} {a : L} (ha : a ≠ 0)
    {p : MvPolynomial (Fin 3) L} (h : C a * p ∈ P) : p ∈ P := by
  have := P.mul_mem_left (C a⁻¹) h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul] at this

private lemma mvpoly_poly_ideal_le_lem_14 {P : Ideal (MvPolynomial (Fin 3) L)} (hX : ∀ i, X i ∈ P) :
    (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)) ≤ P := by
  intro p hp
  rw [mem_vanishingIdeal_singleton_iff] at hp
  replace hp : eval 0 p = 0 := by simpa using hp
  have h_mem_hyp_2074 : p ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial (Fin 3) L)) := by
    rw [mem_ideal_span_X_image]
    intro d hd
    have core_arithmetic_exists_lem_828 : d ≠ 0 := by
      rintro rfl
      rw [mem_support_iff, ← constantCoeff_eq, ← eval_zero] at hd
      exact hd hp
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp core_arithmetic_exists_lem_828
    exact ⟨i, Set.mem_univ _, hi⟩
  refine (Ideal.span_le.mpr ?_) h_mem_hyp_2074
  rintro _ ⟨i, -, rfl⟩
  exact hX i

private lemma abs_mem_of_mvpoly_poly_lem {P : Ideal (MvPolynomial (Fin 3) L)} (hX : ¬ ∀ i, X i ∈ P) :
    {t : L | C (t ^ 2) * X 0 + C t * X 1 + X 2 ∈ P}.Finite := by
  by_contra h_step_hyp_57044
  have hinf : Set.Infinite {t : L | C (t ^ 2) * X 0 + C t * X 1 + X 2 ∈ P} := h_step_hyp_57044
  obtain ⟨t₁, h₁⟩ := Set.Infinite.nonempty hinf
  obtain ⟨t₂, h₂, h₂₁⟩ := (hinf.sdiff (Set.finite_singleton t₁)).nonempty
  obtain ⟨t₃, h₃, h₃₁₂⟩ := (hinf.sdiff ((Set.finite_singleton t₂).insert t₁)).nonempty
  simp only [Set.mem_singleton_iff] at h₂₁
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h₃₁₂
  simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
  have hu : ∀ s u : L, s ≠ u → C (s ^ 2) * X 0 + C s * X 1 + X 2 ∈ P →
      C (u ^ 2) * X 0 + C u * X 1 + X 2 ∈ P → C (s + u) * X 0 + X 1 ∈ P := by
    intro s u artin_galois_eq_lem_9628 hs hu
    refine artin_galois_mem_of_mvpoly_poly_lem_84 (sub_ne_zero.mpr artin_galois_eq_lem_9628) ?_
    have := P.sub_mem hs hu
    convert this using 1
    simp only [map_pow, map_add, map_sub]
    ring
  have h12 := hu t₂ t₁ h₂₁ h₂ h₁
  have h13 := hu t₃ t₁ h₃₁₂.1 h₃ h₁
  have h_step_hyp_61424 : X 0 ∈ P := by
    refine artin_galois_mem_of_mvpoly_poly_lem_84 (sub_ne_zero.mpr h₃₁₂.2) ?_
    have := P.sub_mem h13 h12
    convert this using 1
    simp only [map_add, map_sub]
    ring
  have hX1 : X 1 ∈ P := by
    have := P.sub_mem h12 (P.mul_mem_left (C (t₂ + t₁)) h_step_hyp_61424)
    simpa using this
  have hX2 : X 2 ∈ P := by
    have := P.sub_mem (P.sub_mem h₁ (P.mul_mem_left (C (t₁ ^ 2)) h_step_hyp_61424)) (P.mul_mem_left (C t₁) hX1)
    convert this using 1
    ring
  exact hX fun i => by fin_cases i <;> assumption

private lemma ideal_prime_mem_of_mvpoly_poly_lem [IsAlgClosed L]
    (h3 : 3 ≤ (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)).height)
    (A B : MvPolynomial (Fin 3) L) :
    ∃ t : L, ∀ P ∈ (Ideal.span {A, B}).minimalPrimes, C (t ^ 2) * X 0 + C t * X 1 + X 2 ∉ P := by
  classical
  have hfin : ∀ P ∈ (Ideal.span {A, B}).minimalPrimes,
      {t : L | C (t ^ 2) * X 0 + C t * X 1 + X 2 ∈ P}.Finite := by
    intro P hP
    refine abs_mem_of_mvpoly_poly_lem fun hX => ?_
    have hle : P.height ≤ 2 := by
      have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := {A, B}) (by simpa using hP)
      exact this.trans (by exact_mod_cast Finset.card_le_two)
    have := (h3.trans (Ideal.height_mono (mvpoly_poly_ideal_le_lem_14 hX))).trans hle
    norm_num at this
  have hS := Set.Finite.biUnion (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _) hfin
  obtain ⟨t, ht⟩ := hS.infinite_compl.nonempty
  refine ⟨t, fun P hP hmem => ht ?_⟩
  exact Set.mem_biUnion hP hmem

private lemma submodule_abs_prod_exists_lem_4 [IsAlgClosed L] (F : Fin 3 → MvPolynomial (Fin 3) L)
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


theorem mvpoly_poly_exists_lem_106 : ArtinGaloisNs1256 := by
  intro L _ _
  have hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0 :=
    fun ha hb hG hH => PolynomialRingsNs1940.polynomial_rings_exists_of_mvpoly_poly_lem_40 ha hb hG hH
  have hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a →
      B.IsHomogeneous b → E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B :=
    fun hA hB hE hc h_ne_zero_hyp_1368 h => PolynomialRingsNs48.prime_prop_of_mvpoly_poly_lem_18 hz hA hB hE hc h_ne_zero_hyp_1368 h
  refine ⟨fun a b G H ha hb hG hH => hz ha hb hG hH, ?_⟩
  intro m F q hF witt_subspace_eq_zero_lem_174 hq hsum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (hq 0) (Nat.not_lt_zero _)
  have h1 : F 1 ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0, hx2⟩ := hz hm hm (hF 0) (hF 2)
    refine hx (witt_subspace_eq_zero_lem_174 x fun n => ?_)
    match n with
    | 0 => exact hx0
    | 1 => rw [h, map_zero]
    | 2 => exact hx2
  have h2 : F 2 ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0, hx1⟩ := hz hm hm (hF 0) (hF 1)
    refine hx (witt_subspace_eq_zero_lem_174 x fun n => ?_)
    match n with
    | 0 => exact hx0
    | 1 => exact hx1
    | 2 => rw [h, map_zero]
  have hzero' : ∀ x, eval x (F 1) = 0 → eval x (F 2) = 0 → eval x (F 0) = 0 → x = 0 := by
    intro x hx1 hx2 hx0
    refine witt_subspace_eq_zero_lem_174 x fun n => ?_
    match n with
    | 0 => exact hx0
    | 1 => exact hx1
    | 2 => exact hx2
  have hrel : IsRelPrime (F 1) (F 2) := hcop (hF 1) (hF 2) (hF 0) hm h1 hzero'
  obtain ⟨t, ht⟩ := ideal_prime_mem_of_mvpoly_poly_lem PolynomialRingsNs1940.mvpoly_poly_ideal_le_lem_26
    (F 1) (F 2)
  have val_fld_1682 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have hreg : ∀ g, (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {F 1, F 2} →
      g ∈ Ideal.span {F 1, F 2} :=
    fun g hg => PolynomialRingsNs1274.polynomial_rings_prop_of_mvpoly_poly_lem_1050 hz hcop hm (hF 1) (hF 2) t
      (PolynomialRingsNs350.polynomial_rings_eq_zero_of_mvpoly_poly_lem_28 (hF 1) (hF 2) val_fld_1682 h1 hrel ht) hg
  have h_step_hyp_10946 : eval 0 (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = 0 := by simp
  obtain ⟨e, he⟩ := submodule_abs_prod_exists_lem_4 F witt_subspace_eq_zero_lem_174 h_step_hyp_10946
  rw [Fin.sum_univ_three] at hsum
  have h_ideal_mem_hyp_28 : q 0 * F 0 ∈ Ideal.span {F 1, F 2} := by
    have : q 0 * F 0 = -(q 1 * F 1 + q 2 * F 2) := by linear_combination hsum
    rw [this]
    exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  have deriv_coeff_nat_deg_le_lem_6 : (C (t ^ 2) * X 0 + C t * X 1 + X 2) ^ e * q 0 ∈ Ideal.span {F 1, F 2} := by
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp he
    rw [← hc, Fin.sum_univ_three]
    have e1 : (c 0 * F 0 + c 1 * F 1 + c 2 * F 2) * q 0 =
        c 0 * (q 0 * F 0) + (c 1 * q 0) * F 1 + (c 2 * q 0) * F 2 := by ring
    rw [e1]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_ideal_mem_hyp_28)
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
  have polynomial_rings_eq_lem_1442 : q 0 = 0 := PolynomialRingsNs48.polynomial_rings_eq_zero_of_mvpoly_poly_lem_202 (hF 1) (hF 2) (key e _ deriv_coeff_nat_deg_le_lem_6) (hq 0)
  rw [polynomial_rings_eq_lem_1442, zero_mul, zero_add] at hsum
  have hdvd : F 2 ∣ q 1 * F 1 := ⟨-q 2, by linear_combination hsum⟩
  have polynomial_rings_eq_lem_774 : q 1 = 0 := by
    obtain ⟨k, hk⟩ := hrel.symm.dvd_of_dvd_mul_right hdvd
    by_contra hne1
    have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; exact hne1 (by rw [hk, mul_zero])
    have := hq 1
    rw [hk, totalDegree_mul_of_isDomain h2 core_arithmetic_exists_lem_758, (hF 2).totalDegree h2] at this
    omega
  rw [polynomial_rings_eq_lem_774, zero_mul, zero_add] at hsum
  have norm_le_lem_540 : q 2 = 0 := (mul_eq_zero.mp hsum).resolve_right h2
  funext i
  fin_cases i <;> simp [polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774, norm_le_lem_540]

end Arithmetic2.MilnorWood.PolynomialRingsNs482
