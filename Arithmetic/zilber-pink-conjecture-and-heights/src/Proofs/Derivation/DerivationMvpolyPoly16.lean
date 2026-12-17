module
public import Proofs.NumberField.NumberFieldPlaceMvpoly12
import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section Norm

variable {σ : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_3 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 support_monomial_subset, Finset.sum_singleton]
  simp

private theorem aux_le_lem_438 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem finsupp_sum_eq_lem_22 {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem mvpoly_le_lem_164 (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      mvpolyCoeffSumDef_22 (pderiv i P) ≤ mvpolyCoeffSumDef_22 P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := finsupp_sum_eq_lem_22 hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyCoeffSumDef_22 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [aux_lem_17249, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((aux_le_lem_438 m i).trans (le_totalDegree hm))
      _ = mvpolyCoeffSumDef_22 P * P.totalDegree := by rw [mvpolyCoeffSumDef_22, Finset.sum_mul]

private theorem mvpoly_le_lem_144 (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      mvpolyCoeffSumDef_22 ((pderiv i)^[j] P) ≤ mvpolyCoeffSumDef_22 P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := mvpoly_le_lem_164 i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def mvpolyPolyAlgHomDef_16 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem mvpoly_poly_eq_of_option_lem_7 (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (mvpolyPolyAlgHomDef_16 y P) = mvpolyPolyAlgHomDef_16 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyAlgHomDef_16]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [mvpolyPolyAlgHomDef_16, Derivation.leibniz, hp] at * <;> ring

private theorem option_aeval_eq_of_mvpoly_lem_2 (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (mvpolyPolyAlgHomDef_16 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyAlgHomDef_16]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [mvpolyPolyAlgHomDef_16, hp] at *

private theorem aux_injective_lem_211 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (mvpolyPolyAlgHomDef_16 y) := by
  have h : mvpolyPolyAlgHomDef_16 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [mvpolyPolyAlgHomDef_16, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem mvpoly_poly_eq_of_option_lem_9 (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (mvpolyPolyAlgHomDef_16 y P) = mvpolyPolyAlgHomDef_16 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      mvpoly_poly_eq_of_option_lem_7]

private theorem mvpoly_option_ne_zero_lem_5 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : aux_sym_9536 g y x) :
    ∃ R : MvPolynomial (Option τ) ℤ, aux_sym_388 ((g + 1) ^ 2) R ∧
      aeval (fun o : Option τ => o.elim x y) R = 0 ∧
      aeval (fun o : Option τ => o.elim x y) (pderiv none R) ≠ 0 := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  set q := mvpolyPolyAlgHomDef_16 y H
  have hq : q ≠ 0 := fun h => h_step_8519 (aux_injective_lem_211 hy (h.trans (map_zero _).symm))
  have h_step_25556 : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[j] H) := fun j => by
    rw [mvpoly_poly_eq_of_option_lem_9, option_aeval_eq_of_mvpoly_lem_2]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, option_aeval_eq_of_mvpoly_lem_2]; exact h_step_39941)
  have h_step_32982 : aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← h_step_25556, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨aux_sym_8921, hnorm⟩ := mvpoly_le_lem_144 none H (m - 1)
  have aux_sym_6613 : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := h_step_53716.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at h_step_32982
    exact h_step_32982 rfl
  have hsize : g + g * g ≤ (g + 1) ^ 2 := by nlinarith
  have hg2 : g ≤ (g + 1) ^ 2 := by nlinarith
  refine ⟨(pderiv none)^[m - 1] H, ⟨aux_sym_8921.trans ((Nat.sub_le _ _).trans (h_step_53716.1.trans hg2)), ?_⟩, ?_,
    by rwa [← hsucc]⟩
  · change mvpolyCoeffSumDef_22 _ ≤ _
    calc mvpolyCoeffSumDef_22 ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul h_step_53716.2 ?_)
          exact (Nat.pow_le_pow_left h_step_53716.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((g + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hsize
  · rw [← h_step_25556]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end Root

section Laws

variable {σ : Type}

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, hC, -⟩ := aux_lem_31905 σ σ g g 0 0
  simpa using hC 1 (by simp [Nat.one_le_two_pow])

private theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := aux_lem_31905 σ σ g g P P
  exact hneg hP

private theorem aux_lem_33424 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) := by
  obtain ⟨-, -, -, -, -, aux_sym_1264, -⟩ := aux_lem_31905 σ σ g g P Q
  exact aux_sym_1264 hP hQ

private theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := aux_lem_31905 σ σ g g' P Q
  exact hmul hP hQ

private theorem mvpoly_lem_307 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := aux_lem_31905 σ σ g g P P
  exact hpd hP i

private theorem aux_sym_10023 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (f : σ → τ) : aux_sym_388 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 σ τ g g P P
  exact h_step_55918 hP f

private theorem sum_prod_mem_of_mvpoly_lem_6 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, aux_sym_2720, -⟩ := aux_lem_31905 σ ι g g 0 0
  exact aux_sym_2720 s f hf

private theorem det_of_mvpoly_matrix_lem_9 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_6395, -⟩ := aux_lem_31905 σ ι g g 0 0
  exact aux_sym_6395 M hM

end Laws

section Chain

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

omit [DecidableEq ι] in
private theorem aeval_eq_of_derivation_lem_3 (D : Derivation ℚ K K) (v : ι → K) (P : MvPolynomial ι ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have h_step_13455 : ∑ j, aeval v p * aeval v ((Pi.single j 1 : ι → MvPolynomial ι ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ n) h)]
      simp
    rw [h_step_13455, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

private def mvpolyFinsetSumDef_3 (den num : ι → MvPolynomial ι ℤ) (A : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ b, pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b'

private theorem aeval_prod_eq_of_derivation_lem (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) (A : MvPolynomial ι ℤ) :
    aeval x (∏ b, den b) * D (aeval x A) = aeval x (mvpolyFinsetSumDef_3 den num A) := by
  rw [aeval_eq_of_derivation_lem_3, Finset.mul_sum, mvpolyFinsetSumDef_3, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hΔ : aeval x (∏ b, den b) =
      aeval x (den b) * ∏ b' ∈ Finset.univ.erase b, aeval x (den b') := by
    rw [map_prod]
    exact (Finset.mul_prod_erase _ (fun b => aeval x (den b)) (Finset.mem_univ b)).symm
  rw [hΔ, map_mul, map_mul, map_prod, ← hden b]
  ring

private theorem aeval_prod_of_derivation_lem (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) {A B : MvPolynomial ι ℤ} {u : K}
    (hu : aeval x B * u = aeval x A) :
    aeval x (B * B * ∏ b, den b) * D u =
      aeval x (B * mvpolyFinsetSumDef_3 den num A - A * mvpolyFinsetSumDef_3 den num B) := by
  have h1 := aeval_prod_eq_of_derivation_lem x D den num hden A
  have h2 := aeval_prod_eq_of_derivation_lem x D den num hden B
  have hl : D (aeval x A) = aeval x B * D u + u * D (aeval x B) := by
    rw [← hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  linear_combination aeval x B * h1 - aeval x A * h2 -
    aeval x B * aeval x (∏ b, den b) * hl - aeval x (∏ b, den b) * D (aeval x B) * hu

private theorem of_mvpoly_card_lem_10 {den num : ι → MvPolynomial ι ℤ} {A : MvPolynomial ι ℤ}
    {h s c : ℕ} (hc : Fintype.card ι ≤ c) (hden : ∀ b, aux_sym_388 s (den b))
    (hnum : ∀ b, aux_sym_388 s (num b)) (hA : aux_sym_388 h A) :
    aux_sym_388 (2 * h + s + c * s + c) (mvpolyFinsetSumDef_3 den num A) := by
  have h_step_12338 : ∀ b ∈ (Finset.univ : Finset ι),
      aux_sym_388 (2 * h + s + c * s) (pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b') := by
    intro b _
    have hp := (sum_prod_mem_of_mvpoly_lem_6 (Finset.univ.erase b) den fun b' _ => hden b').2
    have hcard : (Finset.univ.erase b).card ≤ c := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
    refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 (mvpoly_lem_307 hA b) (hnum b)) hp)
    have := Nat.mul_le_mul_right s hcard
    omega
  have hsum := (sum_prod_mem_of_mvpoly_lem_6 _ _ h_step_12338).1
  refine aux_sym_6714 ?_ hsum
  rw [Finset.card_univ]
  omega

end Chain

private theorem aux_le_lem_7779 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (g : ℕ) :
    (g + 2) ^ 100 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, aux_sym_6565⟩ := hS
  have aux_sym_5024 : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold aux_sym_6031
      calc b ≤ a + b + 2 := by omega
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _) (hG b)
  have aux_sym_6294 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact aux_sym_5024 _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (aux_sym_6565 g)
    rw [Function.iterate_succ_apply]
    exact aux_sym_6294 8 (G g)
  have h2 : (g + 2) ^ 100 ≤ aux_sym_6031 a g := by
    unfold aux_sym_6031
    calc (g + 2) ^ 100 ≤ (g + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            ((show 100 = 10 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact h2.trans ((hG g).trans h1)

private theorem aux_sym_2227 (g c : ℕ) (hc : c ≤ g + 1) :
    let W := 4 * g + 2 + 2 * (g + 1) ^ 2 + c * (2 * (g + 1) ^ 2) + c
    W + c * (W + c) ≤ (g + 2) ^ 100 := by
  intro W
  have hs : c * (2 * (g + 1) ^ 2) ≤ 2 * (g + 2) ^ 3 := by
    calc c * (2 * (g + 1) ^ 2) ≤ (g + 2) * (2 * (g + 2) ^ 2) := by
          apply Nat.mul_le_mul (by omega)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 * (g + 2) ^ 3 := by ring
  have aux_sym_4074 : 2 * (g + 1) ^ 2 ≤ 2 * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hN : 2 ≤ g + 2 := by omega
  have hN2 : (g + 2) * 2 ≤ (g + 2) ^ 2 := by nlinarith
  have aux_sym_4271 : (g + 2) ^ 2 * 2 ≤ (g + 2) ^ 3 := by nlinarith
  have hW : W ≤ 7 * (g + 2) ^ 3 := by
    simp only [W]; nlinarith
  have h_step_37944 : c * (W + c) ≤ (g + 2) * (8 * (g + 2) ^ 3) := by
    apply Nat.mul_le_mul (by omega); nlinarith
  have h4 : (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 8 := by
    have : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left hN _
    calc (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_left _ this
      _ = (g + 2) ^ 8 := by ring
  have h_step_21241 : (g + 2) ^ 8 ≤ (g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : W + c * (W + c) ≤ (g + 2) ^ 4 * 16 := by
    have e1 : (g + 2) * (8 * (g + 2) ^ 3) = 8 * (g + 2) ^ 4 := by ring
    have e2 : 7 * (g + 2) ^ 3 ≤ 7 * (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  omega

theorem aux_lem_33321 : AuxNs3273 mvpolyOptionAevalDef_15 := by
  intro a G G' hS g P T hP
  have h_step_34892 := aux_le_lem_7779 hS g
  obtain ⟨hMr, hind, halg, -⟩ := hP
  have hR : ∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, aux_sym_388 ((g + 1) ^ 2) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0 :=
    fun b => mvpoly_option_ne_zero_lem_5 hind (halg b)
  refine ⟨hR, fun hD => ?_⟩
  choose R hRb h_step_12408 hR1 using hR
  have aux_sym_1515 : ∀ b (Q : MvPolynomial (Option (Fin P.n)) ℤ),
      aeval P.x (rename (fun o : Option (Fin P.n) => o.elim b T) Q) =
        aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) Q := by
    intro b Q
    have hcomp : P.x ∘ (fun o : Option (Fin P.n) => o.elim b T) =
        fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, hcomp]
  set den : Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun b => rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv none (R b)) with h_step_37460
  set num : Fin P.n → Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun j b => -rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv (some j) (R b))
    with h_step_33357
  have h_step_31994 : ∀ b, aeval P.x (den b) ≠ 0 := fun b => by
    simp only [h_step_37460]
    rw [aux_sym_1515]
    exact hR1 b
  have h_step_36501 : aeval P.x (∏ b, den b) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => h_step_31994 b
  have hdx : ∀ j b, aeval P.x (den b) * P.aux_sym_1508 j (P.x b) = aeval P.x (num j b) := by
    intro j b
    simp only [h_step_37460, h_step_33357, map_neg, aux_sym_1515]
    have h := aeval_eq_of_derivation_lem_3 (P.aux_sym_1508 j)
      (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (R b)
    have hD' : ∀ i, P.aux_sym_1508 j (P.x (T i)) = if i = j then 1 else 0 := fun i => hD i j
    rw [h_step_12408 b, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, hD', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination -h
  have hs : ∀ j b, aux_sym_388 (2 * (g + 1) ^ 2) (den b) ∧ aux_sym_388 (2 * (g + 1) ^ 2) (num j b) :=
    fun j b => ⟨aux_sym_10023 (mvpoly_lem_307 (hRb b) _) _,
      aux_lem_16499 (aux_sym_10023 (mvpoly_lem_307 (hRb b) _) _)⟩
  have hn : P.n ≤ P.M + 1 := by
    have hinj : Function.Injective T := fun i i' h => hind.injective (by simp [h])
    simpa using Fintype.card_le_of_injective T hinj
  have aux_sym_2965 := aux_sym_2227 g (P.M + 1) (by omega)
  simp only at aux_sym_2965
  have hderiv : ∀ (u : P.K) (j : Fin P.n) (A B : MvPolynomial (Fin (P.M + 1)) ℤ),
      aux_sym_388 g A → aux_sym_388 g B → aeval P.x B * u = aeval P.x A →
      aux_sym_388 (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * mvpolyFinsetSumDef_3 den (num j) A - A * mvpolyFinsetSumDef_3 den (num j) B) ∧
      aux_sym_388 (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * B * ∏ b, den b) ∧
      aeval P.x (B * B * ∏ b, den b) * P.aux_sym_1508 j u =
        aeval P.x (B * mvpolyFinsetSumDef_3 den (num j) A - A * mvpolyFinsetSumDef_3 den (num j) B) := by
    intro u j A B hA hB hu
    have h_step_54585 := of_mvpoly_card_lem_10 (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hA
    have h_step_30259 := of_mvpoly_card_lem_10 (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hB
    have hΔ := (sum_prod_mem_of_mvpoly_lem_6 Finset.univ den fun b _ => (hs j b).1).2
    rw [Finset.card_univ, Fintype.card_fin] at hΔ
    have hsub := aux_lem_33424 (aux_lem_8754 hB h_step_54585) (aux_lem_16499 (aux_lem_8754 hA h_step_30259))
    rw [← sub_eq_add_neg] at hsub
    refine ⟨aux_sym_6714 ?_ hsub, aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 hB hB) hΔ),
      aeval_prod_of_derivation_lem P.x (P.aux_sym_1508 j) den (num j) (hdx j) hu⟩
    · omega
    · omega
  refine ⟨fun u j hu => ?_, fun u hu => ?_⟩
  · obtain ⟨A, B, hA, hB, hB0, h_step_53770⟩ := hu
    obtain ⟨hN, h_step_30864, heq⟩ := hderiv u j A B hA hB h_step_53770
    refine ⟨_, _, aux_sym_6714 ?_ hN, aux_sym_6714 ?_ h_step_30864, ?_, heq⟩
    · omega
    · omega
    · simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero hB0 hB0) h_step_36501
  · choose A B hA hB hB0 h_step_53770 using hu
    by_cases hz : ∃ i, aeval P.x (A i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hu0 : u i = 0 := by
        have := h_step_53770 i
        rw [hi] at this
        exact (mul_eq_zero.mp this).resolve_left (hB0 i)
      have hL : P.aux_sym_10671 u = 0 := by
        unfold Pair.aux_sym_10671
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hu0]
      rw [hL]
      exact ⟨0, 1, mvpoly_lem_83 _, aux_sym_413 _, by simp, by simp⟩
    · push Not at hz
      set N : Matrix (Fin P.n) (Fin P.n) (MvPolynomial (Fin (P.M + 1)) ℤ) :=
        Matrix.of fun i j => B i * mvpolyFinsetSumDef_3 den (num j) (A i) - A i * mvpolyFinsetSumDef_3 den (num j) (B i)
        with h_step_11421
      set q : Fin P.n → MvPolynomial (Fin (P.M + 1)) ℤ := fun i => B i * (∏ b, den b) * A i
        with h_step_34025
      have aux_sym_2439 : ∀ i, aeval P.x (q i) ≠ 0 := fun i => by
        simp only [h_step_34025, map_mul]
        exact mul_ne_zero (mul_ne_zero (hB0 i) h_step_36501) (hz i)
      have hentry : ∀ i j, P.aux_sym_1508 j (u i) / u i = (aeval P.x (q i))⁻¹ * aeval P.x (N i j) := by
        intro i j
        obtain ⟨-, -, h1⟩ := hderiv (u i) j (A i) (B i) (hA i) (hB i) (h_step_53770 i)
        have hui : u i ≠ 0 := by
          intro h0
          apply hz i
          rw [← h_step_53770 i, h0, mul_zero]
        have h_step_51209 := h_step_53770 i
        have hBi := hB0 i
        simp only [h_step_11421, h_step_34025, Matrix.of_apply, map_mul] at h1 ⊢
        rw [← h1, ← h_step_51209]
        field_simp
      have hL : P.aux_sym_10671 u =
          (∏ i, (aeval P.x (q i))⁻¹) * (N.map (aeval P.x)).det := by
        rw [← Matrix.det_mul_column]
        unfold Pair.aux_sym_10671
        congr 1
        ext i j
        simp [hentry]
      refine ⟨N.det, ∏ i, q i, ?_, ?_, ?_, ?_⟩
      · have h_step_16038 : ∀ i j, aux_sym_388
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (N i j) :=
          fun i j => (hderiv (u i) j (A i) (B i) (hA i) (hB i) (h_step_53770 i)).1
        refine aux_sym_6714 ?_ (det_of_mvpoly_matrix_lem_9 N h_step_16038)
        rw [Fintype.card_fin]
        have := Nat.mul_le_mul hn (Nat.add_le_add_left hn
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)))
        omega
      · have hqb : ∀ i ∈ (Finset.univ : Finset (Fin P.n)), aux_sym_388
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (q i) := by
          intro i _
          have hΔ := (sum_prod_mem_of_mvpoly_lem_6 Finset.univ den fun b _ =>
            (aux_sym_10023 (mvpoly_lem_307 (hRb b) none) _ :
              aux_sym_388 (2 * (g + 1) ^ 2) (den b))).2
          rw [Finset.card_univ, Fintype.card_fin] at hΔ
          refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 (hB i) hΔ) (hA i))
          omega
        refine aux_sym_6714 ?_ (sum_prod_mem_of_mvpoly_lem_6 _ _ hqb).2
        rw [Finset.card_univ, Fintype.card_fin]
        have := Nat.mul_le_mul_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) hn
        have := Nat.mul_le_mul_left (P.M + 1) (Nat.le_add_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (P.M + 1))
        omega
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_2439 i
      · rw [hL, map_prod, AlgHom.map_det, ← mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (aux_sym_2439 i)), one_mul]
        rfl

end aux_sym_5167.V.AuxNs391
