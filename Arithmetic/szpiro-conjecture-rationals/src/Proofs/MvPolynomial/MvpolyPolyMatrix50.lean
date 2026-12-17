module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial Matrix

variable {σ τ : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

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

private theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, support_neg, Int.natAbs_neg]

private theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_22]) fun j s hj ih => ?_
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_of_mvpoly_finset_lem_10 _ _).trans <| Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => aux_lem_17249 _ _))
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        unfold mvpolyCoeffSumDef_22
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem of_mvpoly_lem_124 {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (rename f P) = mvpolyCoeffSumDef_22 P := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
    Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

private theorem coeff_le_of_mvpoly_option_lem_2 (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    mvpolyCoeffSumDef_22 ((optionEquivLeft ℤ τ P).coeff k) ≤ mvpolyCoeffSumDef_22 P := by
  classical
  have hc : ∀ m, ((optionEquivLeft ℤ τ P).coeff k).coeff m = P.coeff (m.optionElim k) := by
    intro m
    rw [← optionEquivLeft_coeff_some_coeff_none, Finsupp.optionElim_apply_none,
      Finsupp.some_optionElim]
  unfold mvpolyCoeffSumDef_22
  rw [Finset.sum_congr rfl fun m _ => congrArg Int.natAbs (hc m), ← Finset.sum_image
    (f := fun n => (P.coeff n).natAbs) (g := fun m : τ →₀ ℕ => m.optionElim k) fun m _ m' _ h => by
      simpa using congrArg Finsupp.some h]
  refine Finset.sum_le_sum_of_subset fun n hn => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  exact (mem_support_coeff_optionEquivLeft (R := ℤ)).mp hm

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (h : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (eq_of_mvpoly_lem_107 P).le.trans hP.2⟩

private theorem aux_lem_33424 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) :=
  ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (le_of_mvpoly_lem_175 P Q).trans (by
      rw [pow_succ]; have := hP.2; have := hQ.2; unfold mvpolyCoeffSumDef_22; omega)⟩

private theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_62 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

private theorem mvpoly_lem_66 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le g), by
    change mvpolyCoeffSumDef_22 _ ≤ _; rw [C_apply]; exact (aux_lem_17249 0 m).le.trans hm⟩

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by change mvpolyCoeffSumDef_22 _ ≤ _; rw [X, aux_lem_17249]; simp⟩

private theorem aux_sym_10023 {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (of_mvpoly_lem_124 hf P).le.trans hP.2⟩

private theorem prod_le_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s ?_ fun j s hj ih => ?_
  · rw [Finset.prod_empty, Finset.prod_empty, ← C_1, C_apply, aux_lem_17249]; rfl
  · rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem prod_of_mvpoly_lem_2 {ι : Type} {D : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 D (f i)) : aux_sym_388 (s.card * D) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (prod_le_of_mvpoly_finset_lem_11 s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ D fun i hi => (hf i hi).1
  · rw [pow_mul', ← Finset.prod_const]
    exact Finset.prod_le_prod fun i hi => (hf i hi).2

private theorem det_of_mvpoly_matrix_lem_9 {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, aux_sym_388 D (M i j)) :
    aux_sym_388 (Fintype.card ι * Fintype.card ι + D * Fintype.card ι) M.det := by
  set n := Fintype.card ι
  have h_step_56076 : ∀ p : Equiv.Perm ι,
      aux_sym_388 0 (((Equiv.Perm.sign p : ℤ) : MvPolynomial σ ℤ)) := by
    intro p
    have h1 : aux_sym_388 0 (1 : MvPolynomial σ ℤ) := by
      simpa using mvpoly_lem_66 (σ := σ) (m := 1) (g := 0) (by simp)
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using h1
    · simpa [h] using aux_lem_16499 h1
  have h_step_12338 : ∀ p : Equiv.Perm ι, aux_sym_388 (D * n)
      (((Equiv.Perm.sign p : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (p i) i) := fun p => by
    simpa [n, mul_comm] using
      aux_lem_8754 (h_step_56076 p) (prod_of_mvpoly_lem_2 Finset.univ _ fun i _ => hM (p i) i)
  rw [Matrix.det_apply']
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => (h_step_12338 p).1.trans (by omega)),
    (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm ι, mvpolyCoeffSumDef_22 (((Equiv.Perm.sign p : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (p i) i)
      ≤ ∑ _p : Equiv.Perm ι, 2 ^ (D * n) := Finset.sum_le_sum fun p _ => (h_step_12338 p).2
    _ = n.factorial * 2 ^ (D * n) := by simp [Fintype.card_perm, n]
    _ ≤ 2 ^ (n * n) * 2 ^ (D * n) := by
        gcongr
        calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
          _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
          _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
    _ = 2 ^ (n * n + D * n) := (pow_add 2 _ _).symm

private theorem aeval_eval_eq_of_mvpoly_lem_73 {K : Type} [CommRing K] (y : τ → K) (x : K)
    (P : MvPolynomial (Option τ) ℤ) :
    aeval (fun o => o.elim x y) P = (optionEquivLeft ℤ τ P).eval₂ (aeval y).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [← Polynomial.coe_eval₂RingHom]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem poly_eq_of_mvpoly_lem_24 (r : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP, optionEquivLeft_X_some]

private theorem card_of_mvpoly_matrix_lem {K : Type} [Field K] {y : τ → K} {ι : Type} [Fintype ι]
    {D : ℕ} (N : Matrix ι ι (MvPolynomial τ ℤ)) (s : MvPolynomial τ ℤ)
    (hs : s ≠ 0) (h_step_33768 : aux_sym_388 D s) (hN : ∀ i j, aux_sym_388 D (N i j)) {x : K} {v : ι → K}
    (aux_sym_6589 : v ≠ 0) (h_step_34140 : N.map (aeval y) *ᵥ v = (aeval y s * x) • v) :
    aux_sym_9536 (Fintype.card ι * Fintype.card ι + (D + 2) * Fintype.card ι) y x := by
  classical
  set M : Matrix ι ι (MvPolynomial (Option τ) ℤ) :=
    Matrix.diagonal (fun _ => X none * rename some s) - N.map (rename some) with hM
  have hentry : ∀ i j, aux_sym_388 (D + 2) (M i j) := by
    intro i j
    have hdiag : aux_sym_388 (D + 1)
        (Matrix.diagonal (fun _ => X none * rename some s) i j : MvPolynomial (Option τ) ℤ) := by
      rw [Matrix.diagonal_apply]
      split_ifs
      · simpa [add_comm] using
          aux_lem_8754 (mvpoly_lem_226 none) (aux_sym_10023 (Option.some_injective τ) h_step_33768)
      · exact mvpoly_lem_83 _
    simpa [hM, sub_eq_add_neg] using aux_lem_33424 hdiag
      (aux_sym_6714 (aux_lem_16499 (aux_sym_10023 (Option.some_injective τ) (hN i j))) D.le_succ)
  refine ⟨M.det, fun h0 => ?_, det_of_mvpoly_matrix_lem_9 M hentry, ?_⟩
  · have key : optionEquivLeft ℤ τ M.det = N.charpoly.comp (Polynomial.C s * Polynomial.X) := by
      have hc : N.charpoly.comp (Polynomial.C s * Polynomial.X) =
          Polynomial.compRingHom (Polynomial.C s * Polynomial.X) N.charmatrix.det := rfl
      rw [hc, RingHom.map_det, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hM,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.charmatrix_apply]
      split_ifs
      · simp only [AlgEquiv.coe_toAlgHom, map_sub, map_mul, optionEquivLeft_X_none,
          poly_eq_of_mvpoly_lem_24, Polynomial.coe_compRingHom, Polynomial.X_comp,
          Polynomial.C_comp, mul_comm]
      · simp only [AlgEquiv.coe_toAlgHom, map_sub, map_zero, poly_eq_of_mvpoly_lem_24,
          Polynomial.coe_compRingHom, Polynomial.C_comp]
    rw [h0, map_zero, eq_comm, Polynomial.comp_eq_zero_iff] at key
    rcases key with h | ⟨-, h⟩
    · exact (Matrix.charpoly_monic N).ne_zero h
    · have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_C_mul_X s hs, Polynomial.natDegree_C] at this
      exact one_ne_zero this
  · rw [AlgHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, aux_sym_6589, ?_⟩
    have aux_sym_5060 : (aeval fun o => o.elim x y).mapMatrix M =
        Matrix.diagonal (fun _ => x * aeval y s) - N.map (aeval y) := by
      ext i j
      by_cases hij : i = j <;> simp [hM, hij, aeval_rename, Function.comp_def]
    rw [aux_sym_5060, Matrix.sub_mulVec, h_step_34140]
    ext i
    simp [mul_comm]

private theorem aux_lem_30607 {K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (hx : aux_sym_9536 g y x) : ∃ p : Polynomial (MvPolynomial τ ℤ), p ≠ 0 ∧ AuxNs4315 g p ∧
      p.eval₂ (aeval y).toRingHom x = 0 := by
  obtain ⟨P, hP0, h_step_38128, hPx⟩ := hx
  refine ⟨optionEquivLeft ℤ τ P, by simpa using hP0, ⟨?_, fun k => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans h_step_38128.1
  · exact (totalDegree_coeff_optionEquivLeft_le ℤ τ P k).trans h_step_38128.1
  · exact (coeff_le_of_mvpoly_option_lem_2 P k).trans h_step_38128.2
  · rwa [← aeval_eval_eq_of_mvpoly_lem_73]

private theorem mvpoly_matrix_ne_zero_of_poly_lem {K : Type} [Field K] {y : τ → K}
    (hy : Function.Injective (aeval y : MvPolynomial τ ℤ → K)) {g : ℕ} {a : K}
    {p : Polynomial (MvPolynomial τ ℤ)} (hp : p ≠ 0) (hpg : AuxNs4315 g p)
    (hpa : p.eval₂ (aeval y).toRingHom a = 0) :
    ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) (MvPolynomial τ ℤ)) (c : MvPolynomial τ ℤ),
      0 < d ∧ d ≤ g ∧ c ≠ 0 ∧ aux_sym_388 g c ∧ (∀ i k, aux_sym_388 g (A i k)) ∧
      A.map (aeval y) *ᵥ (fun k : Fin d => a ^ (k : ℕ)) =
        (aeval y c * a) • fun k : Fin d => a ^ (k : ℕ) := by
  set d := p.natDegree with hd
  have aux_sym_6653 : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => hp ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hpa
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hy (hpa.trans (map_zero _).symm), map_zero]
  have hc : ∀ k, aux_sym_388 g (p.coeff k) := hpg.2
  refine ⟨d, Matrix.of fun i k => if (i : ℕ) + 1 = d then -p.coeff k
    else if (k : ℕ) = i + 1 then p.leadingCoeff else 0, p.leadingCoeff, aux_sym_6653, hpg.1,
    Polynomial.leadingCoeff_ne_zero.mpr hp, hc _, fun i k => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs
    exacts [aux_lem_16499 (hc _), hc _, mvpoly_lem_83 _]
  · have hsum := hpa
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      ← Fin.sum_univ_eq_sum_range (fun k => (aeval y).toRingHom (p.coeff k) * a ^ k) d] at hsum
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hi : (i : ℕ) + 1 = d
    · simp only [hi, ite_true, map_neg, neg_mul, Finset.sum_neg_distrib]
      have aux_sym_5406 : a ^ d = a * a ^ (i : ℕ) := (congrArg (a ^ ·) hi.symm).trans (pow_succ' a i)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hd] at hsum
      rw [Polynomial.leadingCoeff, ← hd]
      linear_combination -hsum + (aeval y) (p.coeff d) * aux_sym_5406
    · have hlt : (i : ℕ) + 1 < d := lt_of_le_of_ne i.2 hi
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
      · simp [hi, pow_succ]
        ring
      · intro k _ hk
        have : (k : ℕ) ≠ i + 1 := fun h => hk (Fin.ext h)
        simp [hi, this]
      · simp

private theorem of_mvpoly_poly_lem_10 {g : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (hp : AuxNs4315 g p) : AuxNs4315 g p.reverse :=
  ⟨(Polynomial.reverse_natDegree_le p).trans hp.1, fun k => by
    rw [Polynomial.coeff_reverse]; exact hp.2 _⟩

theorem aux_lem_13757 : auxDef_8281 := by
  intro G G' hGG' E g a b ha hb
  have hsq : ∀ t, (t + 2) ^ 2 ≤ G t := fun t =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hGG'.1.2 t)
  have aux_sym_8526 : id ≤ G := fun t => le_trans (by simp only [id]; nlinarith) (hsq t)
  have h_step_35702 : G (G g) ≤ G' g :=
    calc G (G g) = G^[2] g := rfl
      _ ≤ G^[2] (G^[97] g) := Monotone.iterate hGG'.1.1 2 (Function.id_le_iterate_of_id_le aux_sym_8526 97 g)
      _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
      _ ≤ G' g := hGG'.2 g
  have hfin : ∀ {ι : Type} [Fintype ι] (D : ℕ) (x : E.K), Fintype.card ι ≤ G g → D + 2 ≤ G g →
      aux_sym_9536 (Fintype.card ι * Fintype.card ι + (D + 2) * Fintype.card ι) E.y x →
      aux_sym_9536 (G' g) E.y x := by
    intro ι _ D x hn hD ⟨P, hP0, h_step_38128, hPx⟩
    refine ⟨P, hP0, aux_sym_6714 h_step_38128 ((?_ : _ ≤ G (G g)).trans h_step_35702), hPx⟩
    have aux_sym_4939 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
    have := (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G g + 2)).trans (hGG'.1.2 (G g))
    have := Nat.mul_le_mul hn hn
    have := Nat.mul_le_mul hD hn
    nlinarith
  have hg : g * g ≤ G g ∧ 2 * g + 3 ≤ G g := by
    have := hsq g
    constructor <;> nlinarith
  have hy : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ → E.K) := by
    intro P Q h
    refine map_injective _ (algebraMap ℤ ℚ).injective_int
      (algebraicIndependent_iff_injective_aeval.mp E.indep ?_)
    rwa [aeval_map_algebraMap, aeval_map_algebraMap]
  have h1 : aux_sym_388 0 (1 : MvPolynomial E.τ ℤ) := by
    simpa using mvpoly_lem_66 (σ := E.τ) (m := 1) (g := 0) (by simp)
  have hconst : ∀ (D : ℕ) (r : MvPolynomial E.τ ℤ) (x : E.K), aux_sym_388 D r → D + 2 ≤ G g →
      aeval E.y r = x → aux_sym_9536 (G' g) E.y x := by
    intro D r x hr hD hrx
    refine hfin (ι := Unit) D x (by simpa using le_trans (by omega) hD) hD
      (card_of_mvpoly_matrix_lem (Matrix.of fun _ _ => r) 1 one_ne_zero (aux_sym_6714 h1 (Nat.zero_le D))
        (fun _ _ => hr) (v := fun _ => 1) (Function.ne_iff.mpr ⟨(), one_ne_zero⟩) ?_)
    ext
    simp [Matrix.mulVec, dotProduct, hrx]
  obtain ⟨p, hp0, hpg, hpa⟩ := aux_lem_30607 ha
  obtain ⟨q, aux_sym_2439, h_step_21268, hqb⟩ := aux_lem_30607 hb
  obtain ⟨d, A, c, hd, aux_sym_4448, hc0, hcg, h_step_46096, hA⟩ := mvpoly_matrix_ne_zero_of_poly_lem hy hp0 hpg hpa
  obtain ⟨d', B, c', hd', h_step_13757, h_step_39290, h_step_51585, hBg, hB⟩ := mvpoly_matrix_ne_zero_of_poly_lem hy aux_sym_2439 h_step_21268 hqb
  have h_step_51209 : ∀ i, ∑ k, aeval E.y (A i k) * a ^ (k : ℕ) = aeval E.y c * a * a ^ (i : ℕ) :=
      fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hA i
  have h_step_51467 : ∀ j, ∑ l, aeval E.y (B j l) * b ^ (l : ℕ) = aeval E.y c' * b * b ^ (j : ℕ) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hB j
  have aux_sym_6589 : (fun aux_sym_9412 : Fin d × Fin d' => a ^ (aux_sym_9412.1 : ℕ) * b ^ (aux_sym_9412.2 : ℕ)) ≠ 0 :=
    Function.ne_iff.mpr ⟨(⟨0, hd⟩, ⟨0, hd'⟩), by simp⟩
  have hu : (fun k : Fin d => a ^ (k : ℕ)) ≠ 0 := Function.ne_iff.mpr ⟨⟨0, hd⟩, by simp⟩
  have hcard : Fintype.card (Fin d × Fin d') ≤ G g := by
    simpa using (Nat.mul_le_mul aux_sym_4448 h_step_13757).trans hg.1
  have h_step_24792 : Fintype.card (Fin d) ≤ G g := by
    simpa using aux_sym_4448.trans ((Nat.le_mul_self g).trans hg.1)
  refine ⟨?_, ?_, ?_, ?_, fun i => hconst 1 (X i) _ (mvpoly_lem_226 i) (by omega) (aeval_X _ _),
    fun m hm => hconst g (C m) _ (mvpoly_lem_66 hm) (by omega) (by simp)⟩
  · refine hfin (2 * g + 1) _ hcard (by omega) (card_of_mvpoly_matrix_lem
      (Matrix.of fun aux_sym_9412 kl => (if aux_sym_9412.2 = kl.2 then c' * A aux_sym_9412.1 kl.1 else 0) +
        if aux_sym_9412.1 = kl.1 then c * B aux_sym_9412.2 kl.2 else 0) (c * c') (mul_ne_zero hc0 h_step_39290)
      (aux_sym_6714 (aux_lem_8754 hcg h_step_51585) (by omega)) (fun aux_sym_9412 kl => ?_) aux_sym_6589 ?_)
    · simp only [Matrix.of_apply]
      have hab : aux_sym_388 (g + g) (c' * A aux_sym_9412.1 kl.1) := aux_lem_8754 h_step_51585 (h_step_46096 _ _)
      have hba : aux_sym_388 (g + g) (c * B aux_sym_9412.2 kl.2) := aux_lem_8754 hcg (hBg _ _)
      have h0 : aux_sym_388 (g + g) (0 : MvPolynomial E.τ ℤ) := mvpoly_lem_83 _
      have key : ∀ P Q : MvPolynomial E.τ ℤ, aux_sym_388 (g + g) P → aux_sym_388 (g + g) Q →
          aux_sym_388 (2 * g + 1) (P + Q) := fun P Q hP hQ => by simpa [two_mul] using aux_lem_33424 hP hQ
      split_ifs <;> exact key _ _ (by assumption) (by assumption)
    · ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
        apply_ite (aeval E.y), map_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply,
        smul_eq_mul]
      have h2 : ∑ k : Fin d, ∑ l : Fin d', (if i = k then aeval E.y c * aeval E.y (B j l) *
          (a ^ (k : ℕ) * b ^ (l : ℕ)) else 0) =
          ∑ l : Fin d', aeval E.y c * aeval E.y (B j l) * (a ^ (i : ℕ) * b ^ (l : ℕ)) := by
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      calc _ = aeval E.y c' * (∑ k, aeval E.y (A i k) * a ^ (k : ℕ)) * b ^ (j : ℕ) +
            aeval E.y c * a ^ (i : ℕ) * ∑ l, aeval E.y (B j l) * b ^ (l : ℕ) := by
            rw [h2, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [h_step_51209, h_step_51467]; ring
  · refine hfin (g + g) _ hcard (by omega) (card_of_mvpoly_matrix_lem
      (Matrix.of fun aux_sym_9412 kl => A aux_sym_9412.1 kl.1 * B aux_sym_9412.2 kl.2) (c * c') (mul_ne_zero hc0 h_step_39290)
      (aux_lem_8754 hcg h_step_51585) (fun aux_sym_9412 kl => aux_lem_8754 (h_step_46096 _ _) (hBg _ _)) aux_sym_6589 ?_)
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_mul,
      Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
    calc _ = (∑ k, aeval E.y (A i k) * a ^ (k : ℕ)) * ∑ l, aeval E.y (B j l) * b ^ (l : ℕ) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h_step_51209, h_step_51467]; ring
  · refine hfin g _ h_step_24792 (by omega) (card_of_mvpoly_matrix_lem (-A) c hc0 hcg
      (fun i k => aux_lem_16499 (h_step_46096 i k)) hu ?_)
    ext i
    have := h_step_51209 i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, map_neg, neg_mul,
      Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [this]
    ring
  · by_cases ha0 : a = 0
    · exact hconst 0 0 _ (mvpoly_lem_83 0) (by omega) (by simp [ha0])
    have : Invertible a := invertibleOfNonzero ha0
    obtain ⟨d₂, A₂, c₂, hd₂, h_step_10641, hc₂, h_step_21648, h_step_42578, hA₂⟩ := mvpoly_matrix_ne_zero_of_poly_lem (a := a⁻¹) hy
      (mt Polynomial.reverse_eq_zero.mp hp0) (of_mvpoly_poly_lem_10 hpg)
      (by rw [← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff]; exact hpa)
    exact hfin g _ (by simpa using h_step_10641.trans ((Nat.le_mul_self g).trans hg.1)) (by omega)
      (card_of_mvpoly_matrix_lem A₂ c₂ hc₂ h_step_21648 h_step_42578 (Function.ne_iff.mpr ⟨⟨0, hd₂⟩, by simp⟩) hA₂)

end aux_sym_5167.V.aux_sym_7037.AuxNs32
