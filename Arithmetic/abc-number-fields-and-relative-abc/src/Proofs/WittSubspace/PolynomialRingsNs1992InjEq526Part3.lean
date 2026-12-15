import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart4
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74
import Proofs.WittSubspace.CombinatoricsGraphNs812CoreArithmetic452

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem inj_eq_lem_526 {d n : ℕ} (l : Fin d) :
    Function.Injective (polynomialRingsDef_672 (n := n) l) := by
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
  have h_step_hyp_53716 : ∀ (x y : CombinatoricsGraphNs4 (primeDef_54 d n)) l, absDef_436 p (x + y) l = absDef_436 p x l + absDef_436 p y l :=
      fun _ _ _ => map_add _ _ _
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
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.1 ≠ l) a (not_not.2 core_arithmetic_eq_lem_15176),
            zero_add, mapDomain_apply_of_injective (inj_eq_lem_526 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.1 ≠ l) a core_arithmetic_eq_lem_15176,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact core_arithmetic_eq_lem_15176 (congrArg (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.1) hw).symm
      obtain ⟨c, hc, matrix_linear_mem_lem_1702⟩ := prod_eq_of_matrix_sum_lem p K d n l b hbl
      have h_eq_hyp_502 : ∀ J : CombinatoricsGraphNs4 (primeDef_54 1 n), absDef_436 p (mapDomain (polynomialRingsDef_672 l) J) l = absDef_436 p J 0 := fun J => by
        rw [matrix_linear_eq_lem_8226]
        simp
      have h_step_hyp_126 : ∀ (J : CombinatoricsGraphNs4 (primeDef_54 1 n)) (l' : Fin d), l' ≠ l →
          absDef_436 p (mapDomain (polynomialRingsDef_672 l) J) l' = 0 :=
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

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem artin_galois_eq_lem_9884 : IsPolynomialRingsEqPred952 := by
  intro h_step_hyp_31558 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z
  refine witt_subspace_eq_zero_lem_66.2 fun I hI => ?_
  have IsPolyCoeffNatDegLePred6 : D p K I Q ∈ IsSubmoduleAbsLePred p dep K 1 N := supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha).trans (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ abelianHeightsDef_770 d n M) →
      D p K I Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => supp_iff_lem_16.2 fun a ha => by
    have h1 := supp_iff_lem_16.1 (witt_subspace_mem_lem_36 I (hω ω h)) a ha
    have h2 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a :=
        sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (WittSubspaceNs738.IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) (D p K I Q) ∈ IsSubmoduleAbsLePred p (primeDef_54 d n) K 1 (M * θ) :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (WittSubspaceNs738.witt_subspace_mem_of_tot_deg_lem_2 hn h_step_hyp_60028 IsPolyCoeffNatDegLePred6) a ha).trans hN
  have h0 := h_step_hyp_31558 d n M p hp K θ _ hθ hsub fun ω h => WittSubspaceNs738.witt_subspace_mem_lem_210 hn ω (hind ω h)
  rw [← WittSubspaceNs738.witt_subspace_eq_lem_308 hn z, h0, map_zero]

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem card_eq_lem_504 (r n : ℕ) : Fintype.card (ConvexMeasureNs106 (primeDef_54 r n)) = r * n := by
  let e : ConvexMeasureNs106 (primeDef_54 r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem matrix_linear_eq_of_prime_lem_70 (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : CombinatoricsGraphNs4 (primeDef_54 r (m + 1))) :
    (weight (fun v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) => p ^ v.1.2) a : ℝ) = deg_ne_lem p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, val_iff_lem_160, Pi.one_apply, one_mul, primeDef_54]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem matrix_linear_lt_lem_20 : IsPolynomialRingsEqPred1534 := by
  intro polynomial_rings_eq_lem_776 core_arithmetic_eq_lem_482 low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_le_hyp_838
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_eq_hyp_322 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold polynomialRingsDef_1092
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h_mem_hyp_1032 : Q ∈ IsSubmoduleAbsLePred p _ K 1 (N : ℕ) := supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hγ a ha).le.trans h_le_hyp_838
  obtain ⟨ρ, R, hρ, h_step_hyp_14068, hRs, h_eq_hyp_7892, h_step_hyp_35234⟩ :=
    polynomial_rings_eq_lem_776 p K r m Q N 1 (N + 1) hQ h_mem_hyp_1032 Nat.one_pos hN (by rw [mul_one]) h_eq_hyp_322
  set w : ConvexMeasureNs106 (primeDef_54 r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_weighted_homog_hyp_12 : PolynomialRingsNs1378 w R (c * ρ) := by
    intro a ha
    have h1 := supp_iff_lem_50.1 h_step_hyp_35234 a ha
    have h2 := matrix_linear_eq_of_prime_lem_70 p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, h_ne_zero_hyp_1506, h_le_hyp_6126, h_step_hyp_54284, h_eq_hyp_838⟩ := core_arithmetic_eq_lem_482 p (ConvexMeasureNs106 (primeDef_54 r (m + 1))) K w _ _ R ρ c hρ h_step_hyp_14068 hRs h_eq_hyp_7892 h_weighted_homog_hyp_12
  have h_supp_le_hyp_2 : ∀ a ∈ G.support, deg_ne_lem p 1 a ≤ polynomialRingsDef_1092 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (ConvexMeasureNs106 (primeDef_54 r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_eq_hyp_838 a ha)
    rw [matrix_linear_eq_of_prime_lem_70 p a, card_eq_lem_504, hc] at h1
    unfold polynomialRingsDef_1092
    push_cast at h1 ⊢
    have h2 : deg_ne_lem p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 h_ne_zero_hyp_1506
  set G' := PolynomialRingsNs1992.comp p _ K (deg_ne_lem p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', PolynomialRingsNs1992.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_ne_zero_hyp_712 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_mem_hyp_650 : G' ∈ submoduleAbsDef_16 p _ K 1 (deg_ne_lem p 1 a₀) := by
    refine supp_iff_lem_32.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_supp_mem_hyp_26 : G' ∈ supported K {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_le_hyp_6126 ⊢
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨d, hd, h_eq_hyp_6104⟩ := (mem_vars_iff_mem_support v).1 core_arithmetic_eq_lem_15176
    exact h_le_hyp_6126 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_eq_hyp_6104⟩)
  have h_mem_hyp_1672 : G' ∈ IsIdealSuppAbsExistsPred p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := PolynomialRingsNs1992.submodule_abs_exists_lem_50 (δ := deg_ne_lem p 1 a₀) hγ h_step_hyp_54284 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (IsIdealSuppAbsExistsPred p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (PolynomialRingsNs1992.ideal_prime_eq_zero_lem_2 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h_step_hyp_40868⟩ := low p K r m G' (deg_ne_lem p 1 a₀) h_ne_zero_hyp_712 h_supp_mem_hyp_26 h_mem_hyp_650
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h_supp_le_hyp_2 a₀ ha₀)
  · rw [h_step_hyp_40868]
    refine PolynomialRingsNs1992.ideal_le_lem_74 ?_ Q (PolynomialRingsNs1992.witt_subspace_mem_lem_572 h_mem_hyp_1672 I)
    push_cast
    linarith

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section mvpolyPolyMvpolyDef_44
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def mvpolyPolyMvpolyDef_44 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_eq_of_mvpoly_poly_lem_316 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (mvpolyPolyMvpolyDef_44 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvpolyPolyMvpolyDef_44, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_70 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    mvpolyPolyMvpolyDef_44 ℓ (F + G) = mvpolyPolyMvpolyDef_44 ℓ F + mvpolyPolyMvpolyDef_44 ℓ G := by
  ext b
  simp [coeff_eq_of_mvpoly_poly_lem_316]

private theorem witt_subspace_eq_lem_2470 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    mvpolyPolyMvpolyDef_44 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_eq_of_mvpoly_poly_lem_316, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem witt_subspace_eq_of_mvpoly_poly_lem_178 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    mvpolyPolyMvpolyDef_44 ℓ (map (algebraMap K L) F * G) = F * mvpolyPolyMvpolyDef_44 ℓ G := by
  classical
  ext b
  rw [coeff_eq_of_mvpoly_poly_lem_316, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_eq_of_mvpoly_poly_lem_316, ← Algebra.smul_def, map_smul, smul_eq_mul]

end mvpolyPolyMvpolyDef_44

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem prime_coeff_eq_lem_2 (R : Type) [Field R] (c : R) : IsPolynomialRingsExistsPred102 p dep R (C c) = C c := by
  rw [IsPolynomialRingsExistsPred102, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_534 (l : ι) :
    map (algebraMap K L) ((threeSiteGhzOrWittVar p dep K l).coeff 0) = (threeSiteGhzOrWittVar p dep L l).coeff 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_36 (g : MvPolynomial ι K) :
    map (algebraMap K L) (IsPolynomialRingsExistsPred102 p dep K g) = IsPolynomialRingsExistsPred102 p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [IsPolynomialRingsExistsPred102, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [IsPolynomialRingsExistsPred102, aeval_X, map_pow, coeff_eq_lem_534]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_316 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    mvpolyPolyMvpolyDef_44 ℓ (IsPolynomialRingsExistsPred102 p dep L h) = IsPolynomialRingsExistsPred102 p dep K (mvpolyPolyMvpolyDef_44 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [witt_subspace_eq_lem_2470, e L c, e K (ℓ c), map_mul, map_mul, prime_coeff_eq_lem_2, prime_coeff_eq_lem_2]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← witt_subspace_eq_of_mvpoly_poly_lem_36, mul_comm, witt_subspace_eq_of_mvpoly_poly_lem_178, ← monomial_zero', witt_subspace_eq_lem_2470,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, witt_subspace_eq_of_mvpoly_poly_lem_70, hf, hg, witt_subspace_eq_of_mvpoly_poly_lem_70, map_add]

private theorem witt_subspace_mem_lem_578 (ℓ : L →ₗ[K] K) {c : ℝ} {Q : CoreArithmeticNs16 K dep} {x : CoreArithmeticNs16 L dep}
    (hx : x ∈ IsIdealSuppAbsExistsPred p c (map (algebraMap K L) Q)) : mvpolyPolyMvpolyDef_44 ℓ x ∈ IsIdealSuppAbsExistsPred p c Q := by
  suffices h : ∀ G : CoreArithmeticNs16 L dep, mvpolyPolyMvpolyDef_44 ℓ (G * x) ∈ IsIdealSuppAbsExistsPred p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvpoly_poly_eq_lem_860, mul_comm, witt_subspace_eq_of_mvpoly_poly_lem_178]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvpolyPolyMvpolyDef_44 ℓ (0 : CoreArithmeticNs16 L dep) = 0 by ext b; simp [coeff_eq_of_mvpoly_poly_lem_316]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, witt_subspace_eq_of_mvpoly_poly_lem_70]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem witt_subspace_eq_lem_3472 : IsPolynomialRingsEqPred1396 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_le_hyp_838
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleAbsDef_16 p _ L 1 γ := by
    rw [submoduleAbsDef_16, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_le_hyp_838
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvpolyPolyMvpolyDef_44 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_eq_of_mvpoly_poly_lem_316, e]
    rfl
  · rw [coeff_eq_of_mvpoly_poly_lem_316, e, map_zero]
  · rw [← witt_subspace_eq_of_mvpoly_poly_lem_316]
    exact witt_subspace_mem_lem_578 ℓ hmem

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

theorem matrix_linear_eq_lem_2428 : IsPolynomialRingsEqPred1568 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := witt_subspace_exists_lem_40 hP hP0
  have h_le_hyp_838 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := supp_iff_lem_50.1 (witt_subspace_le_lem_594 h1) a ha
    rw [supp_iff_lem_32.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_le_hyp_838
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hγ (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := witt_subspace_mem_lem_202 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

theorem polynomial_rings_eq_lem_5310 : IsDetEqPred := by
  intro hc l
  have hpc : E.CoreArithmeticNs156.IsPrimeExistsPred46 (E.CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (E.CoreArithmeticNs156.coreArithmeticDef_260 l) l :=
    E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_2812 _ _ _ (E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_608 2 3 _ _ _ (E.CoreArithmeticNs156.CombinatoricsGraphNs812.coreArithmeticDef_452 2 4 E.CoreArithmeticNs156.coreArithmeticDef_2754 E.CoreArithmeticNs156.mvpoly_poly_coeff_le_lem_92
      (by norm_num [E.CoreArithmeticNs156.coreArithmeticDef_2754]) (by norm_num [E.CoreArithmeticNs156.coreArithmeticDef_2754, E.CoreArithmeticNs156.mvpoly_poly_coeff_le_lem_92]) l))
  refine hc (E.CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (E.CoreArithmeticNs156.coreArithmeticDef_260 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end Arithmetic2.PolynomialRingsNs1992

end

end
