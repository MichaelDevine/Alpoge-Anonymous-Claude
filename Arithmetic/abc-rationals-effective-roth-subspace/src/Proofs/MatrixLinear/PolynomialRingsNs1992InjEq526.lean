import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart3
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem inj_eq_lem_526 {d n : ℕ} (l : Fin d) : Function.Injective (polynomialRingsDef_672 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have h_step_hyp_38906 : j = j' := congrArg (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.2) h
  subst h_step_hyp_38906
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem matrix_linear_eq_lem_8226 {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : CombinatoricsGraphNs4 (primeDef_54 1 n)) :
    absDef_436 p (mapDomain (polynomialRingsDef_672 l) J) l' = if l' = l then absDef_436 p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add J J' matrix_eq_zero_lem_168 hJ' =>
    rw [mapDomain_add]
    simp only [absDef_436, map_add] at matrix_eq_zero_lem_168 hJ' ⊢
    rw [matrix_eq_zero_lem_168, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, absDef_436, absDef_436, Finsupp.weight_single, Finsupp.weight_single]
    have core_arithmetic_eq_lem_15176 : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [polynomialRingsDef_672, h, core_arithmetic_eq_lem_15176]
    · simp [polynomialRingsDef_672, h, Ne.symm h]

private theorem witt_subspace_eq_zero_of_supp_lem_14 {d n : ℕ} (p : ℕ) (l : Fin d) (b : CombinatoricsGraphNs4 (primeDef_54 d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : absDef_436 p b l = 0 := by
  rw [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by simp [hb v core_arithmetic_eq_lem_15176]

private theorem sum_eq_of_prime_lem_10 {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : CombinatoricsGraphNs4 (primeDef_54 d n)) :
    deg_ne_lem p 1 a = ∑ l, (absDef_436 p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [sum_eq_lem_1924]
  simp

theorem supp_le_lem_26 : IsPolynomialRingsEqPred456 := by
  intro prod_eq_of_matrix_sum_lem g₁ d n M p _ hB K _ _ _ θ Q hθ hQ h_step_hyp_31558
  by_contra h_ne_zero_hyp_604
  have IsPolyCoeffNatDegLePred6 : ∀ (z : Fin d → ℤ) a, a ∈ (mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K z) Q).support → deg_ne_lem p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := supp_exists_lem_38 ha
    refine le_trans ?_ (supp_iff_lem_50.1 hQ q hq)
    rw [sum_eq_of_prime_lem_10, sum_eq_of_prime_lem_10]
    gcongr with l
    exact_mod_cast hle l
  have h_step_hyp_53716 : ∀ (x y : CombinatoricsGraphNs4 (primeDef_54 d n)) l, absDef_436 p (x + y) l = absDef_436 p x l + absDef_436 p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ abelianHeightsDef_770 d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K z) Q).support,
        ∀ l ∈ S, (absDef_436 p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : wittDef_82 p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [wittDef_82]
      rw [h0, matrix_linear_eq_zero_lem_934, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 h_ne_zero_hyp_604
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, h_step_hyp_35344, h_step_hyp_21172, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K z) Q with hP
      set b : CombinatoricsGraphNs4 (primeDef_54 d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : CombinatoricsGraphNs4 (primeDef_54 1 n) := a.comapDomain (polynomialRingsDef_672 l) (inj_eq_lem_526 l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v core_arithmetic_eq_lem_15176 => by
        rw [hb, Finsupp.support_filter] at core_arithmetic_eq_lem_15176
        exact (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
      have hab : a = b + mapDomain (polynomialRingsDef_672 l) I := by
        ext v
        by_cases core_arithmetic_eq_lem_15176 : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (polynomialRingsDef_672 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext core_arithmetic_eq_lem_15176.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.1 ≠ l) a (not_not.2 core_arithmetic_eq_lem_15176),
            zero_add, mapDomain_apply_of_injective (inj_eq_lem_526 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.1 ≠ l) a core_arithmetic_eq_lem_15176,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact core_arithmetic_eq_lem_15176 (congrArg (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.1) hw).symm
      obtain ⟨c, hc, matrix_linear_mem_lem_1702⟩ := prod_eq_of_matrix_sum_lem p K d n l b hbl
      have h_eq_hyp_502 : ∀ J : CombinatoricsGraphNs4 (primeDef_54 1 n), absDef_436 p (mapDomain (polynomialRingsDef_672 l) J) l = absDef_436 p J 0 := fun J => by
        rw [matrix_linear_eq_lem_8226]
        simp
      have h_step_hyp_126 : ∀ (J : CombinatoricsGraphNs4 (primeDef_54 1 n)) (l' : Fin d), l' ≠ l → absDef_436 p (mapDomain (polynomialRingsDef_672 l) J) l' = 0 :=
        fun J l' h => by
          rw [matrix_linear_eq_lem_8226]
          simp [h]
      have h_step_hyp_54798 : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ IsSubmoduleAbsLePred p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine supp_iff_lem_50.2 fun J matrix_eq_zero_lem_168 => ?_
        have hJ' : b + mapDomain (polynomialRingsDef_672 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 matrix_eq_zero_lem_168
        have h1 := IsPolyCoeffNatDegLePred6 z _ hJ'
        rw [sum_eq_of_prime_lem_10] at h1
        rw [sum_eq_of_prime_lem_10, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (absDef_436 p (b + mapDomain (polynomialRingsDef_672 l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [h_step_hyp_53716, witt_subspace_eq_zero_of_supp_lem_14 p l b hbl, h_eq_hyp_502, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : abelianHeightsDef_770 1 n (d * M) = abelianHeightsDef_770 d n M := by
        simp only [abelianHeightsDef_770]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ abelianHeightsDef_770 1 n (d * M)) ∧
          c P ∉ submoduleDef_36 _ K (wittDef_82 p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact h_step_hyp_54798 (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have h_step_hyp_2520 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h_step_hyp_2520, submoduleDef_36, Submodule.mem_comap, AlgHom.toLinearMap_apply, supp_iff_lem_16, ← matrix_linear_mem_lem_1702] at hnot
      push Not at hnot
      obtain ⟨J, matrix_eq_zero_lem_168, h_step_hyp_45146⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (polynomialRingsDef_672 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases artin_galois_eq_lem_4524 : i = l
        · rw [artin_galois_eq_lem_4524, Pi.add_apply, Pi.single_eq_same, h_step_hyp_21172 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne artin_galois_eq_lem_4524, add_zero]
          exact h_step_hyp_35344 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, h_step_hyp_21172 i hi.2]
      · have e : wittDef_82 p K (z + Pi.single l (ω 0)) = wittDef_82 p K (Pi.single l (ω 0)) + wittDef_82 p K z := by
          funext i
          simp [wittDef_82, add_comm]
        rw [e, artin_galois_eq_zero_lem_142, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 matrix_eq_zero_lem_168
      · rw [h_step_hyp_53716]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, witt_subspace_eq_zero_of_supp_lem_14 p l b hbl, zero_add, h_eq_hyp_502]
          rw [sum_eq_of_prime_lem_10, Fin.sum_univ_one] at h_step_hyp_45146
          exact h_step_hyp_45146
        · have coeff_ne_zero_of_val_lem : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => absDef_436 p x l') hab
          simp only [h_step_hyp_53716, h_step_hyp_126 _ l' coeff_ne_zero_of_val_lem, add_zero] at e
          rw [h_step_hyp_126 _ l' coeff_ne_zero_of_val_lem, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, h_step_hyp_35344, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < deg_ne_lem p 1 a := supp_iff_lem_16.1 (h_step_hyp_31558 z h_step_hyp_35344) a ha
  rw [sum_eq_of_prime_lem_10] at h2
  have h3 : ∑ l, (absDef_436 p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end Arithmetic2.PolynomialRingsNs1992
