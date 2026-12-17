module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279
open MvPolynomial

def aux_sym_4519 {s : ℕ} (e : Fin s → ℕ) (P : mvpolyDef_89 (s + 1)) : Polynomial (mvpolyDef_89 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → mvpolyDef_89 (s + 1)) P)

def auxDef_6973 {s : ℕ} (e : Fin s → ℕ) : mvpolyDef_89 (s + 1) →+* Polynomial (mvpolyDef_89 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → mvpolyDef_89 (s + 1))).toRingHom

theorem aux_eq_lem_4101 {s : ℕ} (e : Fin s → ℕ) (P : mvpolyDef_89 (s + 1)) : auxDef_6973 e P = aux_sym_4519 e P := rfl

theorem poly_eq_lem_92 {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (mvpolyDef_89 s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* mvpolyDef_89 s))))

theorem aux_eq_lem_11518 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : aux_sym_4519 e (C c) = Polynomial.C (C c) := by
  rw [aux_sym_4519, aeval_C, MvPolynomial.algebraMap_eq, poly_eq_lem_92]

theorem aux_eq_lem_3212 {s : ℕ} (e : Fin s → ℕ) : aux_sym_4519 e (X 0) = Polynomial.X := by
  rw [aux_sym_4519, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]

theorem poly_eq_lem_24 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    aux_sym_4519 e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [aux_sym_4519, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, poly_eq_lem_92]

theorem poly_le_lem_69 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (aux_sym_4519 e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [aux_eq_lem_3212]
    exact Polynomial.natDegree_X_le
  · rw [poly_eq_lem_24, add_comm]
    exact Polynomial.natDegree_linear_le

theorem coeff_eq_lem_147 {s : ℕ} (e : Fin s → ℕ) : (aux_sym_4519 e (X 0)).coeff 1 = 1 := by
  rw [aux_eq_lem_3212, Polynomial.coeff_X_one]

theorem coeff_eq_lem_40 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (aux_sym_4519 e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [poly_eq_lem_24, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp

theorem coeff_sum_eq_lem_17 {s : ℕ} (e : Fin s → ℕ) (H : mvpolyDef_89 (s + 1)) :
    aux_sym_4519 e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, aux_sym_4519 e (X j) ^ a j := by
  rw [← aux_eq_lem_4101]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, aux_eq_lem_4101, aux_eq_lem_11518]

theorem poly_coeff_le_of_finset_lem_10 {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)

theorem coeff_prod_eq_lem_9 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (aux_sym_4519 e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, coeff_eq_lem_147, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [coeff_eq_lem_40, map_pow]

theorem finsupp_sum_eq_lem_3 {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]

def mvpolyCoeffFinsuppDef_10 {s : ℕ} (H : mvpolyDef_89 (s + 1)) : mvpolyDef_89 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)

theorem finsupp_eval_eq_lem {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]

theorem mvpoly_poly_le_lem_20 {s : ℕ} (e : Fin s → ℕ) (H : mvpolyDef_89 (s + 1)) :
    (aux_sym_4519 e H).natDegree ≤ H.totalDegree ∧
      (aux_sym_4519 e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (mvpolyCoeffFinsuppDef_10 H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, aux_sym_4519 e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, aux_sym_4519 e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := poly_coeff_le_of_finset_lem_10 Finset.univ (fun j => aux_sym_4519 e (X j)) a
      (poly_le_lem_69 e)
    exact ⟨h1, h2.trans (coeff_prod_eq_lem_9 e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [coeff_sum_eq_lem_17]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finset_sum_coeff, mvpolyCoeffFinsuppDef_10]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, finsupp_eval_eq_lem, map_mul]
  · have hlt : (∏ j, aux_sym_4519 e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

theorem mvpoly_le_lem_299 {s : ℕ} (H : mvpolyDef_89 (s + 1)) :
    (mvpolyCoeffFinsuppDef_10 H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (mvpoly_sum_le_lem_13 _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := finsupp_sum_eq_lem_3 a
  omega

theorem aux_ne_zero_lem_406 {s : ℕ} (H : mvpolyDef_89 (s + 1)) (hH : H ≠ 0) : mvpolyCoeffFinsuppDef_10 H ≠ 0 := by
  classical
  have aux_sym_8036 : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support aux_sym_8036 fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (mvpolyCoeffFinsuppDef_10 H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [mvpolyCoeffFinsuppDef_10, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := finsupp_sum_eq_lem_3 b
      have h2 := finsupp_sum_eq_lem_3 a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem mvpoly_ne_zero_lem_26 {s : ℕ} (H : mvpolyDef_89 (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (aux_sym_4519 e H).leadingCoeff = C h₀ := by
  classical
  have hE := aux_ne_zero_lem_406 H hH
  have aux_sym_8921 : ∀ i, (mvpolyCoeffFinsuppDef_10 H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (mvpoly_le_lem_299 H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (mvpolyCoeffFinsuppDef_10 H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (aux_sym_8921 i)) hcon)
  obtain ⟨x, hxS, aux_sym_8036⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at aux_sym_8036
  refine ⟨k, eval (fun i => (k i : ℤ)) (mvpolyCoeffFinsuppDef_10 H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), aux_sym_8036, ?_⟩
  obtain ⟨h1, h2⟩ := mvpoly_poly_le_lem_20 k H
  have hc : (aux_sym_4519 k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact aux_sym_8036 (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (aux_sym_4519 k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]

theorem aeval_eval_eq_lem_8 {s : ℕ} (e : Fin s → ℕ) (P : mvpolyDef_89 (s + 1)) (t : Fin (s + 1) → ℚ) :
    (aux_sym_4519 e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (auxDef_6973 e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [aux_eq_lem_4101, aux_eq_lem_11518]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [aux_eq_lem_4101, aux_eq_lem_3212]
      · simp [aux_eq_lem_4101, poly_eq_lem_24]
  exact RingHom.congr_fun h P

theorem mvpoly_aeval_le_lem_2 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem coeff_lem_65 {X b s : ℕ} {f : mvpolyDef_89 (s + 1)} (hf : aux_sym_270 X b f) (k : ℕ) :
    aux_sym_270 X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold mvpolyCoeffSumDef_18
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem mvpoly_eq_lem_168 {σ : Type} (i : σ) : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, aux_lem_10125]
  rfl

theorem mvpoly_le_lem_181 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : mvpolyDef_89 (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (mvpoly_sum_le_lem_13 _ _).trans (by simp)

theorem mvpoly_lem_211 {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    aux_sym_270 X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      mvpolyDef_89 (s + 1)) := by
  refine ⟨(mvpoly_le_lem_181 e j).trans (by omega), ?_⟩
  have aux_sym_5406 := aux_le_lem_5716 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [mvpoly_eq_lem_168]
    omega
  · simp only [Fin.cases_succ]
    refine (le_of_mvpoly_lem_32 _ _).trans ?_
    rw [mvpoly_eq_lem_168, C_mul_X_eq_monomial, aux_lem_10125, Int.natAbs_natCast]
    have := he i
    omega

theorem poly_le_lem_97 (hSC : mvpolyAevalDef_75) {X b s : ℕ} (e : Fin s → ℕ) (P : mvpolyDef_89 (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : aux_sym_270 X b P) :
    AuxNs6277 X (b + b * (b + 1)) (aux_sym_4519 e P) ∧ (aux_sym_4519 e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (mvpoly_lem_211 e hX he)
  have aux_sym_8921 : (aux_sym_4519 e P).natDegree ≤ b := by
    rw [aux_sym_4519, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((mvpoly_aeval_le_lem_2 _ (mvpoly_le_lem_181 e) P).trans hP.1)
  exact ⟨⟨aux_sym_8921.trans (Nat.le_add_right _ _), fun k => coeff_lem_65 hsub k⟩, aux_sym_8921⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279
