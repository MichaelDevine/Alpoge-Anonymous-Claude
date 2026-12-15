import Proofs.WittSubspace.RothTheoremWittSubspace418
import Proofs.WittSubspace.RothTheoremGradingWittSubspace664

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem finrank_ncard_eq_lem {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def injDef_142 (n : ℕ) (u : ConvexMeasureNs106 (fun _ : Unit => n)) : ConvexMeasureNs106 (wittPrimeDef_20 n) := ⟨(0, u.1.2), u.2⟩

theorem inj_eq_lem_516 (n : ℕ) : Function.Injective (injDef_142 n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.2) h
  subst this
  rfl

theorem coeff_eq_of_prime_lem_34 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : ConvexMeasureNs106 (fun _ : Unit => n)) :
    (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) K 0).coeff u.1.2 = X (injDef_142 n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : CoreArithmeticNs16 K (wittPrimeDef_20 n)) else 0) = _
  exact dif_pos u.2

theorem witt_subspace_mem_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) (ha : t ≤ deg_ne_lem p wittSubspaceDef_418 a) :
    monomial a (1 : K) ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) K 0) t := by
  classical
  set b : CombinatoricsGraphNs4 (fun _ : Unit => n) :=
    Finsupp.comapDomain (injDef_142 n) a (fun _ _ _ _ h => inj_eq_lem_516 n h) with h_step_hyp_54758
  set m : CombinatoricsGraphNs4 (wittPrimeDef_20 n) := Finsupp.mapDomain (injDef_142 n) b with h_step_hyp_22828
  have hm : ∀ u, m (injDef_142 n u) = a (injDef_142 n u) := fun u => by
    rw [h_step_hyp_22828]
    have h1 : Finsupp.mapDomain (injDef_142 n) b (injDef_142 n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (inj_eq_lem_516 n) b u
    rw [h1, h_step_hyp_54758]
    rfl
  have hrange : ∀ v : ConvexMeasureNs106 (wittPrimeDef_20 n), v.1.1 = 0 → ∃ u, injDef_142 n u = v := fun v core_arithmetic_eq_lem_15176 =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext core_arithmetic_eq_lem_15176.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v core_arithmetic_eq_lem_15176
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (injDef_142 n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact core_arithmetic_eq_lem_15176 rfl)
      rw [h_step_hyp_22828, h0]
      exact Nat.zero_le _
  have h_step_hyp_62440 : deg_ne_lem p wittSubspaceDef_418 m = deg_ne_lem p 1 b := by
    rw [h_step_hyp_22828]
    simp only [deg_ne_lem, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : ConvexMeasureNs106 (wittPrimeDef_20 n)) (c : ℕ) => c • (wittSubspaceDef_418 i.1.1 * val_iff_lem_160 p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [wittSubspaceDef_418, injDef_142, val_iff_lem_160, wittPrimeDef_20])
  have h_step_hyp_14012 : deg_ne_lem p wittSubspaceDef_418 (a - m) = 0 := by
    simp only [deg_ne_lem, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases core_arithmetic_eq_lem_15176 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v core_arithmetic_eq_lem_15176
      simp [hm u]
    · simp [wittSubspaceDef_418, core_arithmetic_eq_lem_15176]
  have hb : t ≤ deg_ne_lem p 1 b := by
    have matrix_linear_le_lem_250 : deg_ne_lem p wittSubspaceDef_418 ((a - m) + m) = deg_ne_lem p wittSubspaceDef_418 (a - m) + deg_ne_lem p wittSubspaceDef_418 m := by
      simp only [deg_ne_lem, map_add]
    rw [tsub_add_cancel_of_le hle] at matrix_linear_le_lem_250
    linarith
  have hgen : monomial m (1 : K) ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, h_step_hyp_22828, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (coeff_eq_of_prime_lem_34 u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem witt_subspace_mem_of_prime_supp_lem_4 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : CoreArithmeticNs16 K (wittPrimeDef_20 n)) (hQ : ∀ a ∈ Q.support, t ≤ deg_ne_lem p wittSubspaceDef_418 a) :
    Q ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (witt_subspace_mem_of_prime_lem_28 (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem witt_subspace_prop_of_witt_prime_lem_36 {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → CoreArithmeticNs16 K (wittPrimeDef_20 n) →ₐ[K] CoreArithmeticNs16 K (wittPrimeDef_20 n)) (l : Fin d → WittVector p (CoreArithmeticNs16 K (wittPrimeDef_20 n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (IsPolyCoeffNatDegLePred6 : ∀ i (Q : CoreArithmeticNs16 K (wittPrimeDef_20 n)), Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e → σ i Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e)
    (deriv_coeff_nat_deg_le_lem_6 : ∀ i (Q : CoreArithmeticNs16 K (wittPrimeDef_20 n)), Q ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) K 0) ν →
      σ i Q ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n (l i) ν)
    (h : d * (IsAbsLtPred22 p n e ν).ncard < (absDef_498 p n e).ncard) :
    ∃ Q : CoreArithmeticNs16 K (wittPrimeDef_20 n), Q ≠ 0 ∧ Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ∧ ∀ i, Q ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n
        (l i) ν := by
  classical
  have hfin : (absDef_498 p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(absDef_498 p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (absDef_498 p n e))
  have hWr : Module.finrank K ↥(submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e) = (absDef_498 p n e).ncard :=
    finrank_ncard_eq_lem (absDef_498 p n e)
  have hcard : (absDef_498 p n e \ IsAbsLtPred22 p n e ν).ncard + (IsAbsLtPred22 p n e ν).ncard =
      (absDef_498 p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have h_step_hyp_14360 : restrictSupport K (absDef_498 p n e \ IsAbsLtPred22 p n e ν) ≤ submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (CombinatoricsGraphNs4 (wittPrimeDef_20 n))) ⊆ absDef_498 p n e \ IsAbsLtPred22 p n e ν := hQ
    exact (show (↑Q.support : Set (CombinatoricsGraphNs4 (wittPrimeDef_20 n))) ⊆ absDef_498 p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (CoreArithmeticNs16 K (wittPrimeDef_20 n)) := fun i =>
    (restrictSupport K (absDef_498 p n e \ IsAbsLtPred22 p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact IsPolyCoeffNatDegLePred6 i Q (h_step_hyp_14360 hQ)
  have h_le_hyp_1910 : ∀ i, Module.finrank K ↥(U i) = (absDef_498 p n e \ IsAbsLtPred22 p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_ncard_eq_lem _)
  have h_mem_hyp_2374 : ∀ i, ∀ Q ∈ U i, Q ∈ idealWittPrimeDef p K (wittPrimeDef_20 n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine deriv_coeff_nat_deg_le_lem_6 i Q (witt_subspace_mem_of_prime_supp_lem_4 Q fun a ha => ?_)
    have hs : (↑Q.support : Set (CombinatoricsGraphNs4 (wittPrimeDef_20 n))) ⊆ absDef_498 p n e \ IsAbsLtPred22 p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e) ≤
      Module.finrank K ↥(submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (IsAbsLtPred22 p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := h_le_hyp_1910 i
    generalize s.card * (IsAbsLtPred22 p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have coeff_ne_zero_of_val_lem : (submoduleAbsDef_16 p (wittPrimeDef_20 n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (IsAbsLtPred22 p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, h_ne_zero_hyp_604⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, h_ne_zero_hyp_604, hQ.1, fun i => h_mem_hyp_2374 i Q (hQ.2 i)⟩

theorem witt_subspace_prop_of_prime_ncard_lem_2 (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (IsAbsLtPred22 p n e ν).ncard < (absDef_498 p n e).ncard) :
        IsWittPrimeCoeffExistsPred n d e ν := by
  intro p _ α β hprim
  choose σ hinj IsPolyCoeffNatDegLePred6 deriv_coeff_nat_deg_le_lem_6 using fun i => witt_matrix_det_exists_lem p n (α i) (β i) (hprim i)
  exact witt_subspace_prop_of_witt_prime_lem_36 σ (fun i => wittWittPrimeDef p n (α i) (β i)) hinj
      (fun i Q hQ => IsPolyCoeffNatDegLePred6 i e Q hQ)
    (fun i Q hQ => deriv_coeff_nat_deg_le_lem_6 i ν Q hQ) (h p)

end ExplicitBounds.RothTheorem
