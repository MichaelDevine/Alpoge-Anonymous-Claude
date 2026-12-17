module
public import Proofs.Derivation.DerivationMatrixDet10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

private lemma aux_sym_12 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (y : z.A) : z.val y =
    z.φ y := by
  simp [AuxStruct13.val]

private lemma aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  simpa using aux_sym_12 z 0

private lemma det_eq_of_matrix_lem_29 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {n : Type} [Fintype n]
    [DecidableEq n]
    (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]; rfl
  have h2 : M.map z.val = M'.map z.φ := by ext i j; exact aux_sym_12 z (M' i j)
  rw [h1, aux_sym_12, h2, RingHom.map_det]; rfl

private lemma sum_eq_lem_578 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {κ : Type} [Fintype κ]
    (p q : κ → K)
    (hp : ∀ b, p b ∈ z.A) (hq : ∀ b, q b ∈ z.A) : z.val (∑ b, p b * q b) = ∑ b, z.val (p b) * z.val
        (q b) := by
  have h : ∑ b, p b * q b = ((∑ b, (⟨p b, hp b⟩ : z.A) * ⟨q b, hq b⟩ : z.A) : K) :=
      by push_cast; rfl
  rw [h, aux_sym_12, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← aux_sym_12, ← aux_sym_12]

private lemma prod_eq_lem_49 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {κ : Type} [Fintype κ]
    (c : κ → K)
    (e : κ → ℕ) (hc : ∀ o, c o ∈ z.A) : z.val (∏ o, c o ^ e o) = ∏ o, z.val (c o) ^ e o := by
  have h : ∏ o, c o ^ e o = ((∏ o, (⟨c o, hc o⟩ : z.A) ^ e o : z.A) : K) := by push_cast; rfl
  rw [h, aux_sym_12, map_prod]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [map_pow, ← aux_sym_12]

private lemma eq_of_derivation_matrix_lem_5 {F : Type} [Field F] (𝒢 : Germ F) {κ κ' ι : Type} [Fintype κ']
    (P : Matrix κ κ' 𝒢.K)
    (v : κ' → Derivation ℚ 𝒢.K 𝒢.K) (g : ι → 𝒢.K) (hP : ∀ i b, P i b ∈ 𝒢.z.A)
    (aux_sym_6589 : ∀ b l, v b (g l) ∈ 𝒢.z.A) :
    𝒢.aux_sym_6674 (fun i => ∑ b, P i b • v b) g = P.map 𝒢.z.val * 𝒢.aux_sym_6674 v g := by
  ext i l
  have h : (∑ b, P i b • v b) (g l) = ∑ b, P i b * v b (g l) := by simp
  simp only [Germ.aux_sym_6674, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h]
  exact sum_eq_lem_578 _ _ _ (hP i) fun b => aux_sym_6589 b l

private lemma of_matrix_det_lem_55 {ι κ : Type} [Fintype κ] [DecidableEq κ] {x : ι → ℚ}
    {V : Matrix κ ι ℚ}
    {P : Matrix κ κ ℚ} {ε : ℝ} (hP : P.det ≠ 0) (h : matrixDef_6 x (P * V) ε) : matrixDef_6 x V ε := by
  obtain ⟨θ, hθ, hs⟩ := h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨P⁻¹ *ᵥ θ, fun h0 => hθ ?_, fun w c hc => ?_⟩
  · calc θ = P *ᵥ (P⁻¹ *ᵥ θ) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  · have h := hs w (c ᵥ* P⁻¹)
      (by rwa [vecMul_vecMul, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul])
    rwa [dotProduct_mulVec]

private lemma aux_le_lem_2554 (N : ℕ) (c : ℚ) : logHeight (fun e : Fin N => c ^ (e : ℕ)) ≤
    N * logHeight₁ c := by
  classical
  have hc : (fun I : Fin N → Fin 2 => ∏ a, ![c, 1] (I a)) ∘
      (fun e : Fin N => fun a : Fin N => if a < e then (0 : Fin 2) else 1) = fun e : Fin N => c ^
          (e : ℕ) := by
    funext e
    simp only [Function.comp]
    rw [show (∏ a : Fin N, ![c, 1] (if a < e then 0 else 1)) = ∏ a : Fin N, if a < e then c else 1 by
      refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs <;> rfl]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [← Fin.card_Iio e]
    congr 1
    ext a
    simp
  rw [← hc]
  refine (logHeight_comp_le _ _).trans ?_
  have hx : ∀ _a : Fin N, (![c, 1] : Fin 2 → ℚ) ≠ 0 := fun _ h => by
    have := congrFun h 1
    simp at this
  refine le_of_eq ?_
  rw [logHeight_fun_prod_eq (x := fun _ : Fin N => (![c, 1] : Fin 2 → ℚ)) hx]
  simp [logHeight₁_eq_logHeight]

private lemma aux_le_lem_8472 {κ : Type} [Fintype κ] (N : ℕ) (c : κ → ℚ) :
    logHeight (fun m : κ → Fin N => ∏ o, c o ^ (m o : ℕ)) ≤ N * ∑ o, logHeight₁ (c o) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (κ → Fin 0) := inferInstance
    rw [logHeight_eq_zero_of_subsingleton]
    simp
  · have hx : ∀ o, (fun e : Fin N => c o ^ (e : ℕ)) ≠ 0 := fun o h => by
      have := congrFun h ⟨0, hN⟩
      simp at this
    refine (logHeight_fun_prod_eq (x := fun o (e : Fin N) => c o ^ (e : ℕ)) hx).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => aux_le_lem_2554 N (c o)

private def mvpolyDef_61 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N : ℕ) (g : (κ → Fin N) → γ) :
    MvPolynomial (γ ⊕ κ) ℤ :=
  ∑ m : κ → Fin N, MvPolynomial.X (Sum.inl (g m)) * ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ)

private lemma aeval_sum_eq_lem_6 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ] (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (c : κ → K) :
    MvPolynomial.aeval (Sum.elim y c) (mvpolyDef_61 N g) = ∑ m, y (g m) * ∏ o, c o ^ (m o : ℕ) := by
  simp [mvpolyDef_61]

private lemma le_of_mvpoly_lem_77 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (P + Q) ≤ aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P + aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 Q := by
  classical
  unfold aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]
        · refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]

private lemma sum_le_of_mvpoly_finset_lem_8 {σ α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) :
    aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_77 _ _).trans (Nat.add_le_add_left ih _)

private lemma mvpoly_eq_lem_97 {σ : Type} (d : σ →₀ ℕ) :
    aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (MvPolynomial.monomial d (1 : ℤ)) = 1 := by
  classical
  unfold aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18
  rw [MvPolynomial.support_monomial]
  simp

private lemma mvpoly_finsupp_lem {R κ : Type} [CommSemiring R] [Fintype κ] (e : κ → ℕ) :
    ∏ o, (MvPolynomial.X o : MvPolynomial κ R) ^ e o =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma aux_ne_zero_lem_816 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ]
    (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (hy : ∃ m, y (g m) ≠ 0) :
    AuxNs1934.AuxNs47.subst y (mvpolyDef_61 N g) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := hy
  let E : (κ → Fin N) → κ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)
  have hE : ∀ m m', E m = E m' ↔ m = m' := fun m m' => by
    constructor
    · intro h; funext o; have := DFunLike.congr_fun h o; simp [E] at this; exact Fin.ext this
    · rintro rfl; rfl
  have hs : AuxNs1934.AuxNs47.subst y (mvpolyDef_61 N g) =
      ∑ m, MvPolynomial.monomial (E m) (y (g m)) := by
    simp only [AuxNs1934.AuxNs47.subst, mvpolyDef_61, map_sum, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mvpoly_finsupp_lem, MvPolynomial.C_mul_monomial, mul_one]
  intro h0
  have hc := congrArg (fun p : MvPolynomial κ K => p.coeff (E m₀)) h0
  simp only [hs] at hc
  simp [MvPolynomial.coeff_monomial, hE] at hc
  exact hm₀ hc


private lemma of_card_lem_42 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N b : ℕ)
    (g : (κ → Fin N) → γ)
    (hd : 1 + card κ * N ≤ b) (hn : N ^ card κ ≤ b) : aux_sym_388 b (mvpolyDef_61 N g) := by
  classical
  have hsum : ∀ m : κ → Fin N, ∑ o, (m o : ℕ) ≤ card κ * N := fun m => by
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    have h1 := MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun o => (MvPolynomial.X (Sum.inr o) : MvPolynomial (γ ⊕ κ) ℤ) ^ (m o : ℕ))
    simp only [MvPolynomial.totalDegree_X_pow] at h1
    have := hsum m
    omega
  · have h_step_12338 : ∀ m : κ → Fin N, aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (MvPolynomial.X (Sum.inl (g m)) *
        ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ) : MvPolynomial (γ ⊕ κ) ℤ) = 1 := by
      intro m
      simp only [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        mvpoly_eq_lem_97]
    have hl : aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (mvpolyDef_61 N g) ≤ N ^ card κ := by
      refine (sum_le_of_mvpoly_finset_lem_8 _ _).trans ?_
      simp only [h_step_12338, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_fin, le_refl]
    exact hl.trans (hn.trans (Nat.lt_two_pow_self).le)

private lemma mvpoly_finsupp_of_card_lem {κ : Type} [Fintype κ] (X N M : ℕ) (m : κ → Fin N) (hX : 1 ≤ X)
    (hM : card κ * N ≤ M) :
    aux_sym_10678.AuxNs6472.aux_sym_270 X M (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ o, (m o : ℕ) ≤ M
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
      _ ≤ M := hM
  · rw [mvpoly_eq_lem_97]; exact Nat.one_le_pow _ _ (by omega)

private lemma mvpoly_finsupp_lem_3 {K κ : Type} [Field K] [Fintype κ] {N : ℕ} (c : κ → K)
    (m : κ → Fin N) :
    MvPolynomial.aeval c (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) =
      ∏ o, c o ^ (m o : ℕ) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma aux_le_lem_2500 {a k r K h j₀ N : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hK : K = 2 * (4 * a * k + 1) ^ r) (hh : h = 2 * a * K) (hj : j₀ = 2 * h * k + 1)
        (hN : N = K ^ (r + 1)) :
    2 * j₀ ^ r ≤ N ∧ 2 * h * k < j₀ ∧ a + 16 * N ^ 6 * (h + 1) ≤ up r a ∧ a * N * (N * h + 1) ≤
        up r a ∧
      1 + (r + 1) * K ≤ up r a ∧ N ≤ up r a ∧ 1 ≤ K := by
  have e1 : 1 + (3 * r + 1) * (r + 1) + ((3 * r + 1) * (r + 1) + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 :=
      by
    nlinarith
  have e2 : r + (3 * r + 1) + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have aux_sym_7858 : (3 * r + 1) * (r + 1) ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have e0 : 6 * ((3 * r + 1) * (r + 1)) + 3 * r + 5 + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have ha : 1 ≤ a := le_trans hk hka
  have hK1 : 1 ≤ K := by
    rw [hK]; have := Nat.one_le_pow r (4 * a * k + 1) (by omega); omega
  obtain ⟨A, h_step_53407⟩ : ∃ A, A = a + 3 := ⟨_, rfl⟩
  have aux_sym_10764 : up r a = A ^ (40 * (r + 1) ^ 2) := by rw [up, h_step_53407]
  have hA : 4 ≤ A := by omega
  have hB : 4 * a * k + 1 ≤ A ^ 3 := by
    have h1 : 4 * a * k ≤ 4 * a * a := Nat.mul_le_mul_left _ hka
    have h2 : A ^ 3 = A * A * A := by ring
    rw [h2, h_step_53407]; nlinarith
  have hKA : K ≤ A ^ (3 * r + 1) := by
    rw [hK, pow_succ, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hB r) (by omega)
  have h_step_35558 : N ≤ A ^ ((3 * r + 1) * (r + 1)) := by
    rw [hN, pow_mul]; exact Nat.pow_le_pow_left hKA _
  have aux_sym_1977 : h + 1 ≤ A ^ (3 * r + 3) := by
    have h1 : h + 1 ≤ (2 * a + 1) * K := by rw [hh]; nlinarith
    have h2 : 2 * a + 1 ≤ A ^ 2 := by rw [sq, h_step_53407]; nlinarith
    calc h + 1 ≤ (2 * a + 1) * K := h1
      _ ≤ A ^ 2 * A ^ (3 * r + 1) := Nat.mul_le_mul h2 hKA
      _ = A ^ (3 * r + 3) := by rw [← pow_add]; ring_nf
  have hmono : ∀ m n, m ≤ n → A ^ m ≤ A ^ n := fun m n hmn => Nat.pow_le_pow_right (by omega) hmn
  have h_step_590 : ∀ m, a ≤ A ^ (m + 1) := fun m => by
    have := Nat.one_le_pow m A (by omega); rw [pow_succ]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = (3 * r + 1) * (r + 1) := ⟨_, rfl⟩
  rw [← hE] at h_step_35558
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hK1⟩
  ·
    have aux_sym_1391 : j₀ ≤ K * (4 * a * k + 1) := by
      rw [hj, hh]; nlinarith
    calc 2 * j₀ ^ r ≤ 2 * (K * (4 * a * k + 1)) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_1391 r)
      _ = K ^ r * (2 * (4 * a * k + 1) ^ r) := by rw [mul_pow]; ring
      _ = N := by rw [hN, ← hK, pow_succ]
  · omega
  · have h_step_17156 : 16 ≤ A ^ 2 := by nlinarith
    have h1 : 16 * N ^ 6 * (h + 1)   ≤ A ^ (6 * E + 3 * r + 5) := by
      calc 16 * N ^ 6 * (h + 1) ≤    A ^ 2 * (A ^ E) ^ 6 * A ^ (3 * r + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul h_step_17156 (Nat.pow_le_pow_left h_step_35558 6)) aux_sym_1977
        _ = A ^ (6 * E + 3 * r +     5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have h2 := h_step_590 (6 * E + 3 *  r + 5)
    have h3 : A ^ (6 * E + 3 * r     + 5 + 1) = A ^ (6 * E + 3 * r + 5) * A := pow_succ _ _
    have h4 : A ^ (6 * E + 3 * r     + 5 + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _
        (by rw [hE]; exact e0)
    rw [aux_sym_10764]
    have h5 : a ≤ A ^ (6 * E + 3     * r + 5) := le_trans (by omega) (h_step_590 (6 * E + 3 * r + 4))
    have aux_sym_10106 : 2 * A ^ (6 * E + 3 * r + 5) ≤ A ^ (6 * E + 3 * r + 5) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 : N * h + 1 ≤ A ^ (E + (3 * r + 3)) := by
      have := Nat.mul_le_mul h_step_35558 aux_sym_1977
      rw [← pow_add] at this
      have h' : N * h + 1 ≤ N * (h + 1) := by rw [mul_add, mul_one]; omega
      exact h'.trans this
    have h2 : a * N * (N * h + 1) ≤ A * A ^ E * A ^ (E + (3 * r + 3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) h_step_35558) h1
    have h3 : A * A ^ E * A ^ (E + (3 * r + 3)) = A ^ (E + 1 + (E + (3 * r + 3))) := by
      rw [← pow_succ', ← pow_add]
    have h4 : E + 1 + (E + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 := by
      have := e1; rw [← hE] at this; omega
    rw [aux_sym_10764]; exact h2.trans (h3.le.trans (hmono _ _ h4))
  · have h1 : r + 1 ≤ A ^ r := by
      have : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
      exact this.trans (Nat.pow_le_pow_left (by omega) r)
    have h2 : (r + 1) * K ≤ A ^ r * A ^ (3 * r + 1) := Nat.mul_le_mul h1 hKA
    rw [← pow_add] at h2
    have h3 := Nat.one_le_pow (r + (3 * r + 1)) A (by omega)
    have h4 : A ^ (r + (3 * r + 1) + 1) = A ^ (r + (3 * r + 1)) * A := pow_succ _ _
    have h5 : A ^ (r + (3 * r + 1) + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _ e2
    have aux_sym_10106 : 2 * A ^ (r + (3 * r + 1)) ≤ A ^ (r + (3 * r + 1)) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [aux_sym_10764]; omega
  · rw [aux_sym_10764]; exact h_step_35558.trans (hmono _ _ (by rw [hE]; exact aux_sym_7858))

private lemma sum_eq_of_matrix_lem_64 {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R)
    (g : κ → R) : ∑ b, g b • M.row b = g ᵥ* M := by
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]

private lemma lin_indep_iff_of_matrix_lem {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R) :
    LinearIndependent R M.row ↔ ∀ g : κ → R, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [sum_eq_of_matrix_lem_64]
  exact ⟨fun h g hg => funext (h g hg), fun h g hg => congrFun (h g hg)⟩

private lemma lin_indep_of_derivation_lem_4 (h_step_3579 : derivationMvpolyLogDef) (h_step_8352 : sumDef_148) (𝒢 : Germ ℚ) {a X L : ℕ} {κ ι : Type}
    [Finite κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hR : 𝒢.AuxNs1374 a X L 2)
    (aux_sym_6589 : 𝒢.aux_sym_311 X L v) (hf : ∀ l, 𝒢.aux_sym_8954 X L (f l)) (hD : LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f).row) :
    LinearIndependent ℚ (𝒢.aux_sym_6674 v f).row := by
  have := Fintype.ofFinite κ
  classical
  have h_step_18731 := h_step_3579 ℚ 𝒢 a X L
  have hsa := hR.1
  have hX := hR.2.2.1
  have h_step_39949 := (h_step_18731.2.1 hX).1
  have aux_sym_4200 := h_step_18731.2.2.1
  let M : Matrix κ (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => v b (𝒢.T i)
  have h_step_12914 : v = fun b => ∑ i, M b i • 𝒢.D i := funext fun b => aux_sym_4200 (v b)
  have h_step_5088 : ∀ b i, M b i ∈ 𝒢.z.A := fun b i => (aux_sym_6589.2 b i).1
  have hDA : ∀ i l, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i l =>
    (h_step_18731.2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) (h_step_39949.2 i)).1
  have hrows : 𝒢.aux_sym_6674 v f = M.map 𝒢.z.val * 𝒢.aux_sym_6674 𝒢.D f := by
    conv_lhs => rw [h_step_12914]
    exact eq_of_derivation_matrix_lem_5 𝒢 M 𝒢.D f h_step_5088 hDA
  have h_step_30946 : LinearIndependent 𝒢.K M.row := by
    rw [lin_indep_iff_of_matrix_lem]
    intro g hg
    have hd : (∑ b, g b • v b) = 0 := by
      rw [aux_sym_4200 (∑ b, g b • v b)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hg i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [show (∑ b, g b • v b) (𝒢.T i) = 0 by simpa [M] using this, zero_smul]
    have := Fintype.linearIndependent_iff.mp aux_sym_6589.1 g hd
    exact funext this
  have h_step_23991 : M.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ((linearIndependent_iff_card_eq_finrank_span).mp h_step_30946).symm
  have hrank := (h_step_8352 ℚ 𝒢 a X L hR).1 κ (Fin 𝒢.s) M (by simpa using hsa)
    fun b i => aux_sym_6589.2 b i
  rw [h_step_23991] at hrank
  have h_step_53980 : LinearIndependent ℚ (M.map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    exact hrank.symm.trans (Matrix.rank_eq_finrank_span_row _)
  rw [hrows, lin_indep_iff_of_matrix_lem]
  intro g hg
  rw [← Matrix.vecMul_vecMul] at hg
  have h1 := (lin_indep_iff_of_matrix_lem _).mp hD _ hg
  exact (lin_indep_iff_of_matrix_lem _).mp h_step_53980 g h1

private lemma sum_le_lem_11 {α γ : Type} [Fintype α] [Fintype γ] {I : α → γ}
    (hI : Function.Injective I) {g : γ → ℝ} (hg : ∀ x, 0 ≤ g x) : ∑ i, g (I i) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h => hI h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x

private lemma lin_indep_of_matrix_det_lem_5 {κ ι : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ}
    {V : Matrix κ ι ℚ} (hM : M.det ≠ 0) (hV : LinearIndependent ℚ V.row) :
    LinearIndependent ℚ (M * V).row := by
  rw [lin_indep_iff_of_matrix_lem] at hV ⊢
  intro g hg
  rw [← vecMul_vecMul] at hg
  exact Matrix.eq_zero_of_vecMul_eq_zero hM (hV _ hg)

theorem aux_lem_21496 : AuxNs3150 := by
  intro aux_sym_9408 h_step_3579 h_step_8352 h_step_13557 h_step_17529 𝒢 a a' k X L r J ι β _ _ f v u hk hka aux_sym_10764 h_step_21980 h_step_45874
  classical
  obtain ⟨aux_sym_4697, h_step_35131, ⟨h_step_43896, hcard⟩, hInv⟩ := h_step_45874
  have hD := h_step_21980
  obtain ⟨h_step_48612, h_step_24691, h_step_14704, hX, -⟩ := hD
  have h_step_46974 : ∀ i ≤ 6, aux_sym_4185 a' i ≤ aux_sym_4185 a' 6 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have h_step_39693 : 4 * aux_sym_4185 a' 6 ≤ aux_sym_4185 a' 7 := by
    unfold aux_sym_4185
    rw [pow_succ _ 6, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 := h_step_46974 1 (by norm_num)
  have aux_sym_514 := h_step_46974 2 (by norm_num)
  have hc3 := h_step_46974 3 (by norm_num)
  have h_step_48365 := (h_step_3579 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_step_21980
  have h_step_19400 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have aux_sym_5952 : 0 ≤ J := le_trans (by positivity) h_step_48365.1
  have h_step_14730 : ∀ L₀ k₀, L ≤ L₀ → L₀ + aux_sym_4185 a' k₀ ≤ L + aux_sym_4185 a' 7 → 𝒢.AuxNs1374 a' X L₀ k₀ :=
      fun L₀ k₀ h1 h2 =>
    (h_step_48365.2 a' L₀ 0 h_step_48612 (by omega) (by omega)).2.1 k₀ h2
  have h_step_16364 : ∀ L₀ L₀', L ≤ L₀ → L₀' ≤ L + aux_sym_4185 a' 7 → 𝒢.aux_decl_607 a' X L₀ L₀' J :=
      fun L₀ L₀' h1 h2 =>
    (h_step_48365.2 a' L₀ L₀' h_step_48612 (by omega) (by omega)).1 h2
  have hmono : ∀ {L₀ L₁ : ℕ} {g : 𝒢.K}, L₀ ≤ L₁ → 𝒢.aux_sym_8954 X L₀ g → 𝒢.aux_sym_8954 X L₁ g := fun h hg =>
    (h_step_3579 ℚ 𝒢 a' X _).1 X _ _ (by omega) le_rfl h hg
  have aux_sym_2511 : ∀ L₀ (g : 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K), L ≤ L₀ → L₀ + aux_sym_4185 a' 2 ≤ L + aux_sym_4185 a' 7 →
      𝒢.aux_sym_8954 X L₀ g → (∀ i, 𝒢.aux_sym_8954 X L₀ (d (𝒢.T i))) → 𝒢.aux_sym_8954 X (L₀ + aux_sym_4185 a' 2) (d g) :=
    fun L₀ g d h1 h2 hg hd => (h_step_3579 ℚ 𝒢 a' X L₀).2.2.2.2.2.1 g d (h_step_14730 L₀ 2 h1 h2) hg hd
  have hfx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (aux_sym_4697.1.2 l).2
  have aux_sym_8036 : ∀ {g : 𝒢.K}, 𝒢.z.val g ≠ 0 → g ≠ 0 := fun h h0 => h (by rw [h0, aux_sym_290])
  have h_step_15185 : 𝒢.aux_sym_311 X L v :=
    ⟨h_step_43896.1.comp Sum.inl Sum.inl_injective, fun b i => h_step_43896.2 (Sum.inl b) i⟩
  have hrs : r ≤ a' := by simp at hcard; omega
  have h_step_25153 : LinearIndependent ℚ (𝒢.aux_sym_6674 v f).row :=
    lin_indep_of_derivation_lem_4 h_step_3579 h_step_8352 𝒢 v f (h_step_14730 L 2 le_rfl (by omega)) h_step_15185 (fun l => (aux_sym_4697.1.2 l).1) h_step_35131
  obtain ⟨I, h_step_54332, -⟩ := aux_sym_9408 ℚ ι (Fin r) AbsoluteValue.trivial (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) hfx h_step_25153
  set t : Fin r → 𝒢.K := f ∘ I with ht
  have h_step_37491 : Function.Injective I := by
    intro i j hij
    by_contra hne'
    exact h_step_54332 (Matrix.det_zero_of_column_eq hne' fun a => by simp [matrixDef_211, hij])
  have hvt : ∀ a i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a' 2) (v a (t i)) := fun a i =>
    aux_sym_2511 L _ _ le_rfl (by omega) (aux_sym_4697.1.2 (I i)).1 (h_step_15185.2 a)
  have h_step_42791 : aux_sym_7846 v t ≠ 0 := by
    let M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun a i => v a (t i)
    have h_step_54861 : 𝒢.z.val M.det = (𝒢.aux_sym_6674 v t).det := det_eq_of_matrix_lem_29 _ M fun a i => (hvt a i).1
    have h_step_53199 : matrixDef_211 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) I =
        Matrix.of fun a b => (𝒢.z.val (t b))⁻¹ * 𝒢.aux_sym_6674 v t a b := by
      ext a b; simp [matrixDef_211, Germ.aux_sym_6674, div_eq_inv_mul, t]
    rw [h_step_53199, det_mul_row] at h_step_54332
    have aux_sym_7333 : M.det ≠ 0 := fun h0 => by
      rw [h0, aux_sym_290] at h_step_54861
      exact h_step_54332 (by rw [← h_step_54861, mul_zero])
    have hJ' : aux_sym_7846 v t = (∏ i, (t i)⁻¹) * M.det := by
      rw [← det_mul_row]; unfold aux_sym_7846; congr 1; ext a i; simp [M, div_eq_inv_mul]
    rw [hJ']
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (aux_sym_8036 (hfx (I i)))) aux_sym_7333
  obtain ⟨P, h_step_14958, h_step_4562, h_step_31055, h_step_19928, h_step_35907, hcomm⟩ := h_step_13557 ℚ 𝒢 a' X L (Fin r) t v
    (h_step_14730 L 3 le_rfl (by omega)) ⟨by simpa using hrs, fun i => aux_sym_4697.1.2 (I i)⟩ h_step_15185 h_step_42791
  have hcomm' := hcomm hInv
  set v' : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, P i b • v b with hv'
  have h_step_5439 : (P.map 𝒢.z.val).det ≠ 0 := by
    rw [h_step_4562, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h_step_31055
  have h_step_18576 : P.det ≠ 0 := fun h0 => h_step_5439 (by
    rw [← det_eq_of_matrix_lem_29 _ P fun i b => (h_step_14958 i b).1, h0, aux_sym_290])
  have h_step_22715 : ∀ {μ : Type} (g : μ → 𝒢.K) L₀, L ≤ L₀ → L₀ + aux_sym_4185 a' 2 ≤ L + aux_sym_4185 a' 7 →
      (∀ l, 𝒢.aux_sym_8954 X L₀ (g l)) → 𝒢.aux_sym_6674 v' g = P.map 𝒢.z.val * 𝒢.aux_sym_6674 v g := fun g L₀ h1 h2 hg =>
    eq_of_derivation_matrix_lem_5 𝒢 P v g (fun i b => (h_step_14958 i b).1)
      fun b l => (aux_sym_2511 L₀ _ _ h1 h2 (hg l) fun i => hmono h1 (h_step_15185.2 b i)).1
  have h_step_33726 : LinearIndependent ℚ (𝒢.aux_sym_6674 v' f).row := by
    rw [h_step_22715 f L le_rfl (by omega) fun l => (aux_sym_4697.1.2 l).1]
    exact lin_indep_of_matrix_det_lem_5 h_step_5439 h_step_25153
  set K := 2 * (4 * a * k + 1) ^ r with hK
  set h := 2 * a * K with hh
  set j₀ := 2 * h * k + 1 with hj
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223, aux_sym_9923⟩ := aux_le_lem_2500 (N := K ^ (r + 1)) hk hka hK hh hj rfl
  have hν : card (Option (Fin r) → Fin K) = K ^ (r + 1) := by simp
  set L₁ := L + aux_sym_4185 a' 3 with hL₁
  have h_step_4000 : aux_sym_4185 a' 1 ≤ aux_sym_4185 a' 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_11363 : L ≤ size L :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  let c : ι → Option (Fin r) → 𝒢.K := fun l o => o.elim (f l) t
  let Ψ : ι → (Option (Fin r) → Fin K) → 𝒢.K := fun l m => ∏ o, c l o ^ (m o : ℕ)
  have h_step_50574 : ∀ l o, 𝒢.aux_sym_8954 X L (c l o) ∧ 𝒢.z.val (c l o) ≠ 0 := fun l o => by
    cases o with
    | none => exact aux_sym_4697.1.2 l
    | some i => exact aux_sym_4697.1.2 (I i)
  have h_step_9830 : ∀ l, 𝒢.z.val ∘ Ψ l = fun m => ∏ o, 𝒢.z.val (c l o) ^ (m o : ℕ) := fun l => by
    funext m; exact prod_eq_lem_49 _ _ _ fun o => (h_step_50574 l o).1.1
  have hΨ : ∀ l, 𝒢.AuxNs220 a' X L₁ (Ψ l) := fun l => by
    refine ⟨by rw [hν]; exact le_trans aux_sym_6223 aux_sym_10764, fun m => ⟨?_, ?_⟩⟩
    · have := (h_step_3579 ℚ 𝒢 a' X L).2.2.2.1 (Option (Fin r)) (c l) _ h_step_48612 h_step_24691 hX
        (by simp; exact le_trans (Nat.succ_le_succ hrs) Nat.lt_two_pow_self)
            (fun o => (h_step_50574 l o).1)
        (mvpoly_finsupp_of_card_lem X K (size L) m (by omega) (by
          simp only [Fintype.card_option, Fintype.card_fin]; linarith))
      rw [mvpoly_finsupp_lem_3] at this
      exact hmono (by omega) this
    · rw [show 𝒢.z.val (Ψ l m) = (𝒢.z.val ∘ Ψ l) m from rfl, h_step_9830]
      exact Finset.prod_ne_zero_iff.mpr fun o _ => pow_ne_zero _ (h_step_50574 l o).2
  have hsum := aux_sym_4697.2
  have h_step_43670 : ∀ l, Height.logHeight (𝒢.z.val ∘ Ψ l) ≤ (h : ℕ) * J := fun l => by
    rw [h_step_9830]
    refine (aux_le_lem_8472 K (fun o => 𝒢.z.val (c l o))).trans ?_
    have h1 : logHeight₁ (𝒢.z.val (f l)) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      Finset.single_le_sum (f := fun l' => logHeight₁ (𝒢.z.val (f l')))
          (fun _ _ => zero_le_logHeight₁ _)
        (Finset.mem_univ l)
    have h2 : ∑ i, logHeight₁ (𝒢.z.val (f (I i))) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      sum_le_lem_11 h_step_37491 (g := fun l' => logHeight₁ (𝒢.z.val (f l'))) fun _ => zero_le_logHeight₁ _
    have h3 : ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ 2 * a * J := by
      rw [Fintype.sum_option]
      simp only [c, Option.elim, t, Function.comp]
      linarith
    calc (K : ℝ) * ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ K * (2 * a * J) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((h : ℕ) : ℝ) * J := by rw [hh]; push_cast; ring
  have h_step_1031 : 𝒢.AuxNs345 a X L₁ J f :=
      ⟨⟨aux_sym_4697.1.1, fun l => ⟨hmono (by omega) (aux_sym_4697.1.2 l).1, (aux_sym_4697.1.2 l).2⟩⟩, aux_sym_4697.2⟩
  have h_step_39514 : ∀ l, 𝒢.expDef_43 a' X (L₁ + aux_sym_4185 a' 6) J f v' (J / k) ∨
      ∃ y : (Option (Fin r) → Fin K) → 𝒢.K, y ≠ 0 ∧ ∑ m, y m * Ψ l m = 0 ∧ ∀ m, 𝒢.aux_sym_8954 X
          (L₁ + aux_sym_4185 a' 6) (y m) ∧
        logHeight₁ (𝒢.z.val (y m)) ≤ (card (Option (Fin r) → Fin K) * h + 1 : ℕ) * J ∧ ∀ i, v' i
            (y m) = 0 :=
    fun l => h_step_17529 𝒢 a a' k h j₀ X L₁ r J ι (Option (Fin r) → Fin K) f v' (Ψ l) hk hka
      (by rw [hν]; exact aux_sym_1186.trans aux_sym_10764) (by rw [hν]; exact n1) aux_sym_6544
      (h_step_16364 L₁ _ (by omega) (by omega)) h_step_1031 h_step_19928 h_step_33726 hcomm' (hΨ l) (h_step_43670 l)
  by_cases hS : ∃ l : ι, 𝒢.expDef_43 a' X (L₁ + aux_sym_4185 a' 6) J f v' (J / (k : ℝ))
  · left
    obtain ⟨l, n, f', h_step_55136, h_step_2522⟩ := hS
    refine ⟨n, f', ⟨⟨h_step_55136.1.1, fun q => ⟨hmono (by omega) (h_step_55136.1.2 q).1, (h_step_55136.1.2 q).2⟩⟩, h_step_55136.2⟩, ?_⟩
    rw [h_step_22715 _ (L₁ + aux_sym_4185 a' 6) (by omega) (by omega) fun q => (h_step_55136.1.2 q).1] at h_step_2522
    exact of_matrix_det_lem_55 h_step_5439 h_step_2522
  · right
    simp only [not_exists] at hS
    have hrel := fun l => (h_step_39514 l).resolve_left (hS l)
    choose Y h_step_33655 h_step_37043 h_step_55306 using hrel
    let e := Fintype.equivFin (ι × (Option (Fin r) → Fin K))
    let y : Fin (card (ι × (Option (Fin r) → Fin K))) → 𝒢.K := fun q => Y (e.symm q).1 (e.symm q).2
    have h_step_10088 := aux_sym_4697.1.1
    have hB : card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) ≤ a' :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_step_10088)) (aux_sym_9071.trans aux_sym_10764)
    refine ⟨I, card (ι × (Option (Fin r) → Fin K)), y, h_step_42791, ?_, fun q => ?_, ?_, fun l => ?_⟩
    · rw [Fintype.card_prod, hν]
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hB
    · obtain ⟨hr, -, aux_sym_10642⟩ := h_step_55306 (e.symm q).1 (e.symm q).2
      refine ⟨hmono (by omega) hr, fun i => ?_⟩
      have hw : P *ᵥ (fun b => v b (y q)) = 0 := by
        funext i'
        have := aux_sym_10642 i'
        simpa [v', Matrix.mulVec, dotProduct] using this
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h_step_18576 hw) i
    · calc ∑ q, logHeight₁ (𝒢.z.val (y q))
          = ∑ p : ι × (Option (Fin r) → Fin K), logHeight₁ (𝒢.z.val (Y p.1 p.2)) :=
            e.symm.sum_comp (fun p => logHeight₁ (𝒢.z.val (Y p.1 p.2)))
        _ ≤ ∑ p : ι × (Option (Fin r) → Fin K),
            ((card (Option (Fin r) → Fin K) * h + 1 : ℕ) : ℝ) * J :=
            Finset.sum_le_sum fun p _ => (h_step_55306 p.1 p.2).2.1
        _ = ((card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) : ℕ) : ℝ) * J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, hν]; push_cast; ring
        _ ≤ a' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) aux_sym_5952
    · refine ⟨mvpolyDef_61 K (fun m => e (l, m)), of_card_lem_42 K a' _ ?_ ?_, ?_, ?_⟩
      · simp only [Fintype.card_option, Fintype.card_fin]; exact aux_sym_9878.trans aux_sym_10764
      · simp only [Fintype.card_option, Fintype.card_fin]; exact aux_sym_6223.trans aux_sym_10764
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp (h_step_33655 l)
        exact aux_ne_zero_lem_816 K _ y ⟨m, by simpa [y] using hm⟩
      · rw [aeval_sum_eq_lem_6]
        simpa [y, Ψ, c, t, Fintype.prod_option] using h_step_37043 l

end aux_sym_5167.V.AuxNs1303
