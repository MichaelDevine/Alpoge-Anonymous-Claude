import Proofs.WittVector.WittMvpolyAlgHom10
import Proofs.WittVector.WittMvpolyMatrix56

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem finrank_eq_lem_13 {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def auxDef_14022 (n : ℕ) (u : aux_sym_384 (fun _ : Unit => n)) : aux_sym_384 (auxDef_9200 n) := ⟨(0, u.1.2), u.2⟩

theorem aux_injective_lem_369 (n : ℕ) : Function.Injective (auxDef_14022 n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.2) h
  subst this
  rfl

theorem coeff_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : aux_sym_384 (fun _ : Unit => n)) :
    (aux_sym_3790 p (auxDef_9200 n) K 0).coeff u.1.2 = X (auxDef_14022 n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : AuxStruct4 K (auxDef_9200 n)) else 0) = _
  exact dif_pos u.2

theorem mem_of_prime_lem_63 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : aux_sym_87 (auxDef_9200 n)) (ha : t ≤ aux_sym_377 p auxDef_4983 a) :
    monomial a (1 : K) ∈ wittIdealPrimeDef p K (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) K 0) t := by
  classical
  set b : aux_sym_87 (fun _ : Unit => n) :=
    Finsupp.comapDomain (auxDef_14022 n) a (fun _ _ _ _ h => aux_injective_lem_369 n h) with h_step_48490
  set m : aux_sym_87 (auxDef_9200 n) := Finsupp.mapDomain (auxDef_14022 n) b with h_step_20199
  have hm : ∀ u, m (auxDef_14022 n u) = a (auxDef_14022 n u) := fun u => by
    rw [h_step_20199]
    have h1 : Finsupp.mapDomain (auxDef_14022 n) b (auxDef_14022 n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (aux_injective_lem_369 n) b u
    rw [h1, h_step_48490]
    rfl
  have hrange : ∀ v : aux_sym_384 (auxDef_9200 n), v.1.1 = 0 → ∃ u, auxDef_14022 n u = v := fun v aux_sym_6589 =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext aux_sym_6589.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases aux_sym_6589 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v aux_sym_6589
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (auxDef_14022 n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact aux_sym_6589 rfl)
      rw [h_step_20199, h0]
      exact Nat.zero_le _
  have h_step_55285 : aux_sym_377 p auxDef_4983 m = aux_sym_377 p 1 b := by
    rw [h_step_20199]
    simp only [aux_sym_377, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : aux_sym_384 (auxDef_9200 n)) (c : ℕ) => c • (auxDef_4983 i.1.1 * aux_sym_3308 p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [auxDef_4983, auxDef_14022, aux_sym_3308, auxDef_9200])
  have h_step_12362 : aux_sym_377 p auxDef_4983 (a - m) = 0 := by
    simp only [aux_sym_377, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases aux_sym_6589 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v aux_sym_6589
      simp [hm u]
    · simp [auxDef_4983, aux_sym_6589]
  have hb : t ≤ aux_sym_377 p 1 b := by
    have aux_sym_1264 : aux_sym_377 p auxDef_4983 ((a - m) + m) = aux_sym_377 p auxDef_4983 (a - m) + aux_sym_377 p auxDef_4983 m := by
      simp only [aux_sym_377, map_add]
    rw [tsub_add_cancel_of_le hle] at aux_sym_1264
    linarith
  have hgen : monomial m (1 : K) ∈ wittIdealPrimeDef p K (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [submoduleDef_52, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, h_step_20199, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (coeff_eq_of_prime_lem_12 u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem mem_of_prime_lem_26 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : AuxStruct4 K (auxDef_9200 n)) (hQ : ∀ a ∈ Q.support, t ≤ aux_sym_377 p auxDef_4983 a) :
    Q ∈ wittIdealPrimeDef p K (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (mem_of_prime_lem_63 (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem ne_zero_of_witt_alg_hom_lem {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → AuxStruct4 K (auxDef_9200 n) →ₐ[K] AuxStruct4 K (auxDef_9200 n)) (l : Fin d → WittVector p (AuxStruct4 K (auxDef_9200 n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (aux_sym_8921 : ∀ i (Q : AuxStruct4 K (auxDef_9200 n)), Q ∈ submoduleDef_85 p (auxDef_9200 n) K 1 e → σ i Q ∈ submoduleDef_85 p (auxDef_9200 n) K 1 e)
    (aux_sym_5406 : ∀ i (Q : AuxStruct4 K (auxDef_9200 n)), Q ∈ wittIdealPrimeDef p K (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) K 0) ν →
      σ i Q ∈ wittIdealPrimeDef p K (auxDef_9200 n) n (l i) ν)
    (h : d * (auxDef_8923 p n e ν).ncard < (auxDef_12283 p n e).ncard) :
    ∃ Q : AuxStruct4 K (auxDef_9200 n), Q ≠ 0 ∧ Q ∈ submoduleDef_85 p (auxDef_9200 n) K 1 e ∧ ∀ i, Q ∈ wittIdealPrimeDef p K (auxDef_9200 n) n
        (l i) ν := by
  classical
  have hfin : (auxDef_12283 p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(auxDef_12283 p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(submoduleDef_85 p (auxDef_9200 n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (auxDef_12283 p n e))
  have hWr : Module.finrank K ↥(submoduleDef_85 p (auxDef_9200 n) K 1 e) = (auxDef_12283 p n e).ncard :=
    finrank_eq_lem_13 (auxDef_12283 p n e)
  have hcard : (auxDef_12283 p n e \ auxDef_8923 p n e ν).ncard + (auxDef_8923 p n e ν).ncard =
      (auxDef_12283 p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have h_step_12658 : restrictSupport K (auxDef_12283 p n e \ auxDef_8923 p n e ν) ≤ submoduleDef_85 p (auxDef_9200 n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (aux_sym_87 (auxDef_9200 n))) ⊆ auxDef_12283 p n e \ auxDef_8923 p n e ν := hQ
    exact (show (↑Q.support : Set (aux_sym_87 (auxDef_9200 n))) ⊆ auxDef_12283 p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (AuxStruct4 K (auxDef_9200 n)) := fun i =>
    (restrictSupport K (auxDef_12283 p n e \ auxDef_8923 p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ submoduleDef_85 p (auxDef_9200 n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact aux_sym_8921 i Q (h_step_12658 hQ)
  have h_step_7080 : ∀ i, Module.finrank K ↥(U i) = (auxDef_12283 p n e \ auxDef_8923 p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_eq_lem_13 _)
  have h_step_30726 : ∀ i, ∀ Q ∈ U i, Q ∈ wittIdealPrimeDef p K (auxDef_9200 n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine aux_sym_5406 i Q (mem_of_prime_lem_26 Q fun a ha => ?_)
    have hs : (↑Q.support : Set (aux_sym_87 (auxDef_9200 n))) ⊆ auxDef_12283 p n e \ auxDef_8923 p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(submoduleDef_85 p (auxDef_9200 n) K 1 e) ≤
      Module.finrank K ↥(submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (auxDef_8923 p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = submoduleDef_85 p (auxDef_9200 n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(submoduleDef_85 p (auxDef_9200 n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := h_step_7080 i
    generalize s.card * (auxDef_8923 p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have aux_sym_8036 : (submoduleDef_85 p (auxDef_9200 n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (auxDef_8923 p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, h_step_17208⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, h_step_17208, hQ.1, fun i => h_step_30726 i Q (hQ.2 i)⟩

theorem of_prime_lem_137 (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (auxDef_8923 p n e ν).ncard < (auxDef_12283 p n e).ncard) :
        wittPrimeCoeffDef_2 n d e ν := by
  intro p _ α β hprim
  choose σ hinj aux_sym_8921 aux_sym_5406 using fun i => aux_lem_11538 p n (α i) (β i) (hprim i)
  exact ne_zero_of_witt_alg_hom_lem σ (fun i => wittAlgHomPrimeDef_5 p n (α i) (β i)) hinj
      (fun i Q hQ => aux_sym_8921 i e Q hQ)
    (fun i Q hQ => aux_sym_5406 i ν Q hQ) (h p)

end aux_sym_4781.AuxNs6450
