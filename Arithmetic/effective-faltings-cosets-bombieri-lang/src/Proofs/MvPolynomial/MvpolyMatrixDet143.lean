module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.MvPolynomial.MvpolyFinsetCoeffNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open MvPolynomial

section Norm
variable {σ : Type}

def mvpolyCoeffSumDef_18 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_mvpoly_lem_24 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    mvpolyCoeffSumDef_18 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_24 (s := P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_24 (P := P) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_24 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem eq_of_mvpoly_lem_133 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (-P) = mvpolyCoeffSumDef_18 P := by
  simp [mvpolyCoeffSumDef_18, support_neg, Int.natAbs_neg]

theorem sum_le_of_mvpoly_finset_lem_16 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_18]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_lem_10125 (d : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_18 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [mvpolyCoeffSumDef_18, hc]
  · simp [mvpolyCoeffSumDef_18, support_monomial, hc]

theorem le_of_mvpoly_lem_110 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (monomial a c * Q) ≤ c.natAbs * mvpolyCoeffSumDef_18 Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with ham
    · refine Finset.mem_image.2 ⟨m - a, ?_, add_tsub_cancel_of_le ham⟩
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    · exact absurd rfl hm
  rw [coeff_sum_eq_of_mvpoly_lem_24 hs, Finset.sum_image fun x _ y _ h => add_left_cancel h, mvpolyCoeffSumDef_18,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ => by rw [coeff_monomial_mul, Int.natAbs_mul]).le

theorem le_of_mvpoly_lem_131 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P * Q) ≤ mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
  calc mvpolyCoeffSumDef_18 (P * Q) = mvpolyCoeffSumDef_18 (∑ a ∈ P.support, monomial a (P.coeff a) * Q) := by
        rw [← Finset.sum_mul, ← as_sum]
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_18 (monomial a (P.coeff a) * Q) := sum_le_of_mvpoly_finset_lem_16 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * mvpolyCoeffSumDef_18 Q :=
        Finset.sum_le_sum fun a _ => le_of_mvpoly_lem_110 _ _ _
    _ = mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by rw [← Finset.sum_mul]; rfl

theorem le_of_mvpoly_lem_15 {τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) ≤ mvpolyCoeffSumDef_18 P := by
  calc mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 (∑ a ∈ P.support, monomial (a.mapDomain f) (P.coeff a)) := by
        conv_lhs => rw [as_sum P]
        rw [map_sum]
        simp only [rename_monomial]
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_18 (monomial (a.mapDomain f) (P.coeff a)) := sum_le_of_mvpoly_finset_lem_16 _ _
    _ = mvpolyCoeffSumDef_18 P := Finset.sum_congr rfl fun a _ => aux_lem_10125 _ _

end Norm

section Bounded
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem mvpoly_iff_lem_9 : aux_sym_388 g P ↔ P.totalDegree ≤ g ∧ mvpolyCoeffSumDef_18 P ≤ 2 ^ g := Iff.rfl

theorem aux_sym_388.mono (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem mvpoly_lem_66 (c : ℤ) (hc : c.natAbs ≤ 2 ^ g) : aux_sym_388 g (C c : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C c).le.trans (Nat.zero_le g), ?_⟩
  change mvpolyCoeffSumDef_18 _ ≤ _
  rw [C_apply, aux_lem_10125]
  exact hc

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]
  exact mvpoly_lem_66 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_lem_247 (i : σ) (N : ℕ) : aux_sym_388 N (X i ^ N : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow], ?_⟩
  change mvpolyCoeffSumDef_18 _ ≤ _
  rw [X_pow_eq_monomial, aux_lem_10125]
  exact Nat.one_le_two_pow

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_247 i 1

theorem aux_sym_388.aux_sym_191 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  rw [mvpoly_iff_lem_9] at hP ⊢
  rwa [totalDegree_neg, eq_of_mvpoly_lem_133]

theorem aux_sym_388.add (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) := by
  rw [mvpoly_iff_lem_9] at hP hQ ⊢
  refine ⟨(totalDegree_add P Q).trans
    (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  calc mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := le_of_mvpoly_lem_32 P Q
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by rw [pow_succ, mul_two]

theorem aux_sym_388.aux_sym_60 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.aux_sym_191

theorem aux_sym_388.mul (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  rw [mvpoly_iff_lem_9] at hP hQ ⊢
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  calc mvpolyCoeffSumDef_18 (P * Q) ≤ mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := le_of_mvpoly_lem_131 P Q
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

theorem aux_sym_388.aux_sym_39 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_83 g
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
    exact ((h i (Finset.mem_insert_self i s)).mono (Nat.le_add_right g s.card)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_sym_388.aux_decl_100 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_413 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * g) g]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_sym_388.rename {τ : Type} (f : σ → τ) (hP : aux_sym_388 g P) :
    aux_sym_388 g (MvPolynomial.rename f P) := by
  rw [mvpoly_iff_lem_9] at hP ⊢
  exact ⟨(totalDegree_rename_le f P).trans hP.1, (le_of_mvpoly_lem_15 f P).trans hP.2⟩

theorem aux_sym_388.aux_decl_121 (i : σ) (hP : aux_sym_388 g P) :
    aux_sym_388 (2 * g) (MvPolynomial.pderiv i P) := by
  classical
  obtain ⟨aux_sym_8921, hsum⟩ := hP
  have h_step_44473 : MvPolynomial.pderiv i P =
      ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  have h_step_38954 : ∀ a ∈ P.support, Finsupp.degree a ≤ g :=
    fun a ha => (le_totalDegree ha).trans aux_sym_8921
  rw [h_step_44473]
  refine ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (h_step_38954 a ha).trans (Nat.le_mul_of_pos_left g two_pos)
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    simp only [aux_lem_10125, Int.natAbs_mul, Int.natAbs_natCast]
    calc ∑ a ∈ P.support, (P.coeff a).natAbs * a i ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g :=
          Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_left _ ((Finsupp.le_degree i a).trans (h_step_38954 a ha))
      _ = mvpolyCoeffSumDef_18 P * g := by rw [mvpolyCoeffSumDef_18, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hsum Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem aux_sym_388.det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (Fintype.card n * (g + Fintype.card n)) M.det := by
  classical
  set N := Fintype.card n with hN
  have aux_sym_8200 : ∀ τ : Equiv.Perm n, aux_sym_388 (N * g) (∏ i, M (τ i) i) := fun τ => by
    simpa using aux_sym_388.aux_decl_100 Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  have h_step_12338 : ∀ τ : Equiv.Perm n,
      aux_sym_388 (N * g) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · simpa using aux_sym_8200 τ
    · simpa [Units.neg_smul] using (aux_sym_8200 τ).aux_sym_191
  have hfac : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  rw [Matrix.det_apply]
  refine ⟨totalDegree_finsetSum_le fun τ _ => ?_, ?_⟩
  · exact (h_step_12338 τ).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc _ ≤ ∑ h_step_19962 : Equiv.Perm n, 2 ^ (N * g) := Finset.sum_le_sum fun τ _ => (h_step_12338 τ).2
      _ = N.factorial * 2 ^ (N * g) := by simp [hN, Fintype.card_perm]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * g) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (N * (g + N)) := by rw [← pow_add, mul_add, add_comm]

theorem aux_sym_388.coeff_of_mvpoly_option_lem_3 {R : MvPolynomial (Option σ) ℤ} (hR : aux_sym_388 g R)
    (k : ℕ) : aux_sym_388 g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1, ?_⟩
  set aux_sym_9784 := (optionEquivLeft ℤ σ R).coeff k
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k :=
    Function.LeftInverse.injective (g := Finsupp.some) fun d => Finsupp.some_optionElim k d
  calc ∑ d ∈ aux_sym_9784.support, (aux_sym_9784.coeff d).natAbs
        = ∑ d ∈ aux_sym_9784.support, (R.coeff (d.optionElim k)).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ aux_sym_9784.support.image fun d => d.optionElim k, (R.coeff e).natAbs :=
          (Finset.sum_image (f := fun e => (R.coeff e).natAbs) fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ e ∈ R.support, (R.coeff e).natAbs := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          rw [MvPolynomial.mem_support_iff, ← optionEquivLeft_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd
    _ ≤ 2 ^ g := hR.2

theorem aux_sym_388.mvpoly_aeval_ne_zero_lem_9 {F : Type} [Field F] [CharZero F] {x : σ → F}
    (hP : aux_sym_388 g P) (h0 : P ≠ 0) (hx : aeval x P = 0) (hg : g * (g + 1) ≤ g') :
    ∃ (H : MvPolynomial σ ℤ) (s : σ), aux_sym_388 g' H ∧ aeval x H = 0 ∧
      aeval x (MvPolynomial.pderiv s H) ≠ 0 := by
  obtain ⟨H, s, hd, hc, hH, hs⟩ :=
    AuxNs3019.AuxNs4389.aux_sym_7037.MvpolyFinsetNs5.mvpoly_aeval_ne_zero_lem_9 x h0 hP.1 hP.2 hx
  refine ⟨H, s, ⟨hd.trans ((Nat.le_mul_of_pos_right g g.succ_pos).trans hg), hc.trans ?_⟩, hH,
    hs⟩
  calc 2 ^ g * g ^ g ≤ 2 ^ g * 2 ^ (g * g) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g)
    _ = 2 ^ (g * (g + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg

end Bounded

section Mono
variable {g g' : ℕ}

theorem aux_sym_6190.mono {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : aux_sym_6190 g t) : aux_sym_6190 g' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, hb.mono h, hz⟩

theorem aux_sym_9536.mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_sym_6190.mono h hx

theorem AuxNs6360.mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨p, q, hp, hq, aux_sym_8036, heq⟩ := hx
  exact ⟨p, q, hp.mono h, hq.mono h, aux_sym_8036, heq⟩

end Mono

end aux_sym_5167.V.aux_sym_7037
