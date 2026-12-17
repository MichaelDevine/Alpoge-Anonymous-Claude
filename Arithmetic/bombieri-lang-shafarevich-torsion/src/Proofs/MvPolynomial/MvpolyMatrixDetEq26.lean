module

public import Proofs.Derivation.DerivationMatrixDet10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open Fintype (card)

private theorem aux_sym_12 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [aux_sym_5167.V.AuxStruct13.val]

private theorem eq_of_matrix_lem_684 {K F α β : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact aux_sym_12 z (P i k)

private theorem eq_of_matrix_lem_308 {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : aux_sym_5167.V.AuxStruct13 K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, eq_of_matrix_lem_684, eq_of_matrix_lem_684, eq_of_matrix_lem_684, Matrix.map_mul]

private theorem det_eq_of_matrix_lem_29 {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : aux_sym_5167.V.AuxStruct13 K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, eq_of_matrix_lem_684]
  exact (aux_sym_12 z _).trans (RingHom.map_det _ _)

private theorem aux_lem_21646 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := aux_sym_12 z (c : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) :
    z.val (0 : K) = 0 := by
  simpa using aux_lem_21646 z 0

private theorem aux_eq_lem_3267 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := aux_sym_12 z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← aux_sym_12 z ⟨x, hx⟩] at h
  simpa using h

private theorem le_of_mvpoly_lem_57 {σ : Type} (P R : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (P + R) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 R := by
  classical
  unfold mvpolyCoeffSumDef_18
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]

private theorem sum_le_of_mvpoly_finset_lem_2 {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∑ t ∈ s, P t) ≤ ∑ t ∈ s, mvpolyCoeffSumDef_18 (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [mvpolyCoeffSumDef_18]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (le_of_mvpoly_lem_57 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_10125 {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_18 (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_18
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private theorem mvpoly_lem_81 {σ : Type} (i : σ) (c : ℤ) :
    mvpolyCoeffSumDef_18 (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact aux_lem_10125 _ _

private theorem mvpoly_lem_297 {σ : Type} (i k : σ) :
    mvpolyCoeffSumDef_18 (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact aux_lem_10125 _ _

private theorem mvpoly_lem_55 {σ : Type} (c : ℤ) :
    mvpolyCoeffSumDef_18 (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact aux_lem_10125 _ _

private theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem aux_le_lem_1844 {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)

private theorem aux_le_lem_3984 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)

private theorem aux_lem_20275 (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.AuxNs1374 a X L k) (hL : a ≤ L')
    (hle : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) : 𝒢.AuxNs1374 a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (aux_sym_7553 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (aux_sym_7553 hle))⟩⟩

private theorem aux_le_lem_2579 (a : ℕ) : aux_sym_4185 a 3 + aux_sym_4185 a 1 + aux_sym_4185 a 2 + aux_sym_4185 a 1 ≤ aux_sym_4185 a 5 := by
  unfold aux_sym_4185
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith

private theorem aux_le_lem_9428 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a k' :=
  Nat.pow_le_pow_right (by positivity) h

private theorem aux_sym_8761 (h_step_3579 : derivationMvpolyLogDef) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.aux_sym_8954 X L f) : 𝒢.aux_sym_8954 X L' f :=
  (h_step_3579 ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h

private theorem sum_of_card_lem (h_step_3579 : derivationMvpolyLogDef) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.aux_sym_8954 X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : aux_sym_270 X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (aux_le_lem_3984 L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (sum_le_of_mvpoly_finset_lem_2 _ _).trans ((Finset.sum_le_sum fun i _ => mvpoly_lem_81 i (c i)).trans
        (hc.trans (aux_le_lem_1844 le_rfl hX)))
  have h := (h_step_3579 ℚ 𝒢 a X L).2.2.2.1 ι y _ hs h_step_4123 hX hcard hy hS
  simpa [mul_comm] using h

private theorem sum_of_card_lem_4 (h_step_3579 : derivationMvpolyLogDef) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.aux_sym_8954 X L (y k)) (hz : ∀ k, 𝒢.aux_sym_8954 X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (∑ k, y k * z k + c) := by
  have hS : aux_sym_270 X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (aux_le_lem_3984 L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (le_of_mvpoly_lem_57 _ _).trans (le_trans ?_ (hc.trans (aux_le_lem_1844 le_rfl hX)))
      refine Nat.add_le_add ((sum_le_of_mvpoly_finset_lem_2 _ _).trans ?_) (mvpoly_lem_55 c)
      refine (Finset.sum_le_sum fun k _ => mvpoly_lem_297 _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.aux_sym_8954 X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (h_step_3579 ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs h_step_4123 hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h

theorem aux_lem_15620 : auxDef_5709 := by
  intro h_step_3579 h_step_8352 h_step_10884 h_step_46709 𝒢 a X L j h κ ν _ _ v Ψ h_step_41950 ha hj h_step_41498 hΨ hH
  obtain ⟨m, B, h_step_40114, h_step_8328, h_step_4549⟩ := hH
  have aux_sym_5406 : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [aux_sym_5406.1, aux_sym_5406.2]
  have aux_sym_2090 : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := h_step_41950.1
  have h_step_4123 : a ≤ L := h_step_41950.2.1
  have hX : 2 ≤ X := h_step_41950.2.2.1
  have h_step_7159 := aux_le_lem_2579 a
  have h_step_47396 : 𝒢.AuxNs1374 a X L 4 :=
    aux_lem_20275 𝒢 h_step_41950 h_step_4123 (Nat.add_le_add_left (aux_le_lem_9428 a (by norm_num)) L)
  have h_step_49090 : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 3 + aux_sym_4185 a 1) 2 := aux_lem_20275 𝒢 h_step_41950 (by omega) (by omega)
  obtain ⟨h_step_9261, m', ℓ, hlen, h_step_19655, hli, h_step_26873⟩ := h_step_46709 𝒢 a X L j κ ν v Ψ h_step_47396 hna hj h_step_41498 hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card h_step_40114
    rw [h_step_26873] at e1
    rw [h_step_8328] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using h_step_40114.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => derivationListDef_3 v (ℓ i) (Ψ l) with h_step_40938
  have h_step_25144 : ∀ i l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (R i l) := fun i l => h_step_9261 (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (h_step_25144 i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, h_step_8328, ← h_step_26873]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have h_step_5833 : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, h_step_14040⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, h_step_14040, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, h_step_40938]
  obtain ⟨𝒬, h_step_53701, aux_sym_4563, hw⟩ := h_step_10884 ν m' B h_step_40114
  have h_step_35533 : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.aux_sym_8954 X (L + aux_sym_4185 a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, h_step_9299, -⟩ := aux_sym_4563 Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + aux_sym_4185 a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + aux_sym_4185 a 3) := Nat.pow_le_pow_right two_pos (by linarith [aux_sym_5406.1, aux_sym_5406.2])
    have h_step_865 : ∀ i k, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3 + aux_sym_4185 a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := sum_of_card_lem h_step_3579 𝒢 (R i) (fun l => Q l k) hs (by omega) hX h_step_35533
          (fun l => h_step_25144 i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, h_step_19841, h_step_51981⟩ :=
      (h_step_8352 ℚ 𝒢 a X _ h_step_49090).2.1 (Fin m') _ (by simpa using hmn.trans hna) h_step_865
    have h_step_5088 : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (h_step_865 i k).1
    have h_step_32373 : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [eq_of_matrix_lem_308 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [aux_lem_21646]
    have aux_sym_6395 : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := det_eq_of_matrix_lem_29 𝒢.z _ h_step_5088
      rw [h0, aux_sym_290, h_step_32373, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero h_step_5833 h_step_9299 h1.symm
    have h_step_41780 : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [eq_of_matrix_lem_308 _ _ _ (fun i k => (h_step_19841 i k).1) hRA, h_step_51981, h_step_32373, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h_step_5833)]
    refine ⟨aux_sym_6395, fun i l => ⟨?_, congrFun (congrFun h_step_41780 i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h_step_19841 i k).1 (hRA k l)
    · have aux_sym_7610 : card (Fin m') + c.natAbs ≤ 2 ^ (L + aux_sym_4185 a 3 + aux_sym_4185 a 1 + aux_sym_4185 a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + aux_sym_4185 a 3 + aux_sym_4185 a 1 + aux_sym_4185 a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := sum_of_card_lem_4 h_step_3579 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [aux_sym_5406.1, aux_sym_5406.2]) (fun k => h_step_19841 i k)
        (fun k => aux_sym_8761 h_step_3579 𝒢 (by omega) (by omega) (h_step_25144 k l)) aux_sym_7610
      rw [Matrix.mul_apply]
      exact aux_sym_8761 h_step_3579 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have h_step_34777 : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, h_step_1308⟩ := key t.1.1 t.1.2
    rw [aux_eq_lem_3267 _ (h_step_1308 _ _).1, (h_step_1308 _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have h_step_19501 : 0 ≤ auxDef_7287 B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul h_step_53701 (Nat.mul_le_mul_right _ hmn)
    nlinarith [aux_sym_5406.1, aux_sym_5406.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, h_step_34777]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, h_step_34777]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [h_step_19501.trans h_step_4549]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((aux_sym_4563 t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, h_step_37359, h_step_40743⟩ := hw w
    obtain ⟨aux_sym_6395, h_step_1308⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, h_step_40743⟩
    · rw [← h_step_19655, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (derivationListDef_3 v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, h_step_40938]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ aux_sym_6395]
    · rw [← h_step_8328, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (h_step_1308 i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, h_step_34777]
      split_ifs with he
      · cases w <;> simp [aux_sym_5179]
      · exact h_step_37359 i l

end aux_sym_5167.V.AuxNs1303
