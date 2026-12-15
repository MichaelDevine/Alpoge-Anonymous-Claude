module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

private lemma matrix_linear_eq_lem_10 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (y : z.A) : z.val y =
    z.φ y := by
  simp [CoreArithmeticNs62.val]

private lemma artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  simpa using matrix_linear_eq_lem_10 z 0

private lemma det_mem_of_matrix_lem_30 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {n : Type} [Fintype n]
    [DecidableEq n]
    (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]; rfl
  have h2 : M.map z.val = M'.map z.φ := by ext i j; exact matrix_linear_eq_lem_10 z (M' i j)
  rw [h1, matrix_linear_eq_lem_10, h2, RingHom.map_det]; rfl

private lemma sum_eq_lem_1676 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {κ : Type} [Fintype κ]
    (p q : κ → K)
    (hp : ∀ b, p b ∈ z.A) (hq : ∀ b, q b ∈ z.A) : z.val (∑ b, p b * q b) = ∑ b, z.val (p b) * z.val
        (q b) := by
  have h : ∑ b, p b * q b = ((∑ b, (⟨p b, hp b⟩ : z.A) * ⟨q b, hq b⟩ : z.A) : K) :=
      by push_cast; rfl
  rw [h, matrix_linear_eq_lem_10, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← matrix_linear_eq_lem_10, ← matrix_linear_eq_lem_10]

private lemma prod_eq_lem_176 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {κ : Type} [Fintype κ]
    (c : κ → K)
    (e : κ → ℕ) (hc : ∀ o, c o ∈ z.A) : z.val (∏ o, c o ^ e o) = ∏ o, z.val (c o) ^ e o := by
  have h : ∏ o, c o ^ e o = ((∏ o, (⟨c o, hc o⟩ : z.A) ^ e o : z.A) : K) := by push_cast; rfl
  rw [h, matrix_linear_eq_lem_10, map_prod]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [map_pow, ← matrix_linear_eq_lem_10]

private lemma matrix_linear_eq_of_matrix_sum_lem_4 {F : Type} [Field F] (𝒢 : Germ F) {κ κ' ι : Type} [Fintype κ']
    (P : Matrix κ κ' 𝒢.K)
    (v : κ' → Derivation ℚ 𝒢.K 𝒢.K) (g : ι → 𝒢.K) (hP : ∀ i b, P i b ∈ 𝒢.z.A)
    (core_arithmetic_eq_lem_15176 : ∀ b l, v b (g l) ∈ 𝒢.z.A) :
    𝒢.polynomial_rings_eq_lem_4394 (fun i => ∑ b, P i b • v b) g = P.map 𝒢.z.val * 𝒢.polynomial_rings_eq_lem_4394 v g := by
  ext i l
  have h : (∑ b, P i b • v b) (g l) = ∑ b, P i b * v b (g l) := by simp
  simp only [Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h]
  exact sum_eq_lem_1676 _ _ _ (hP i) fun b => core_arithmetic_eq_lem_15176 b l

private lemma matrix_linear_prop_of_matrix_det_lem_82 {ι κ : Type} [Fintype κ] [DecidableEq κ] {x : ι → ℚ}
    {V : Matrix κ ι ℚ}
    {P : Matrix κ κ ℚ} {ε : ℝ} (hP : P.det ≠ 0) (h : IsMatrixMatrixExistsPred x (P * V) ε) : IsMatrixMatrixExistsPred x V ε := by
  obtain ⟨θ, hθ, hs⟩ := h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨P⁻¹ *ᵥ θ, fun h0 => hθ ?_, fun w c hc => ?_⟩
  · calc θ = P *ᵥ (P⁻¹ *ᵥ θ) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  · have h := hs w (c ᵥ* P⁻¹)
      (by rwa [vecMul_vecMul, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul])
    rwa [dotProduct_mulVec]

private lemma log_height_le_lem_36 (N : ℕ) (c : ℚ) : logHeight (fun e : Fin N => c ^ (e : ℕ)) ≤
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

private lemma log_height_sum_prod_le_lem_8 {κ : Type} [Fintype κ] (N : ℕ) (c : κ → ℚ) :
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
    exact Finset.sum_le_sum fun o _ => log_height_le_lem_36 N (c o)

private def mvpolyPolyDef_284 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N : ℕ) (g : (κ → Fin N) → γ) :
    MvPolynomial (γ ⊕ κ) ℤ :=
  ∑ m : κ → Fin N, MvPolynomial.X (Sum.inl (g m)) * ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ)

private lemma artin_galois_prop_lem_1376 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ] (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (c : κ → K) :
    MvPolynomial.aeval (Sum.elim y c) (mvpolyPolyDef_284 N g) = ∑ m, y (g m) * ∏ o, c o ^ (m o : ℕ) := by
  simp [mvpolyPolyDef_284]

private lemma matrix_linear_le_of_mvpoly_poly_lem_18 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (P + Q) ≤ WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 P + WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 Q := by
  classical
  unfold WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48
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

private lemma sum_le_of_mvpoly_poly_lem_28 {σ α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) :
    WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (matrix_linear_le_of_mvpoly_poly_lem_18 _ _).trans (Nat.add_le_add_left ih _)

private lemma mvpoly_poly_eq_lem_1150 {σ : Type} (d : σ →₀ ℕ) :
    WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (MvPolynomial.monomial d (1 : ℤ)) = 1 := by
  classical
  unfold WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48
  rw [MvPolynomial.support_monomial]
  simp

private lemma mvpoly_poly_prod_eq_lem {R κ : Type} [CommSemiring R] [Fintype κ] (e : κ → ℕ) :
    ∏ o, (MvPolynomial.X o : MvPolynomial κ R) ^ e o =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma matrix_linear_ne_zero_lem_584 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ]
    (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (hy : ∃ m, y (g m) ≠ 0) :
    MatrixLinearNs768.PolynomialRingsNs14.subst y (mvpolyPolyDef_284 N g) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := hy
  let E : (κ → Fin N) → κ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)
  have hE : ∀ m m', E m = E m' ↔ m = m' := fun m m' => by
    constructor
    · intro h; funext o; have := DFunLike.congr_fun h o; simp [E] at this; exact Fin.ext this
    · rintro rfl; rfl
  have hs : MatrixLinearNs768.PolynomialRingsNs14.subst y (mvpolyPolyDef_284 N g) =
      ∑ m, MvPolynomial.monomial (E m) (y (g m)) := by
    simp only [MatrixLinearNs768.PolynomialRingsNs14.subst, mvpolyPolyDef_284, map_sum, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mvpoly_poly_prod_eq_lem, MvPolynomial.C_mul_monomial, mul_one]
  intro h0
  have hc := congrArg (fun p : MvPolynomial κ K => p.coeff (E m₀)) h0
  simp only [hs] at hc
  simp [MvPolynomial.coeff_monomial, hE] at hc
  exact hm₀ hc


private lemma matrix_linear_prop_lem_1146 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N b : ℕ)
    (g : (κ → Fin N) → γ)
    (hd : 1 + card κ * N ≤ b) (hn : N ^ card κ ≤ b) : Bounded2 b (mvpolyPolyDef_284 N g) := by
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
  · have h_abs_hyp_36 : ∀ m : κ → Fin N, WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (MvPolynomial.X (Sum.inl (g m)) *
        ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ) : MvPolynomial (γ ⊕ κ) ℤ) = 1 := by
      intro m
      simp only [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        mvpoly_poly_eq_lem_1150]
    have hl : WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (mvpolyPolyDef_284 N g) ≤ N ^ card κ := by
      refine (sum_le_of_mvpoly_poly_lem_28 _ _).trans ?_
      simp only [h_abs_hyp_36, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_fin, le_refl]
    exact hl.trans (hn.trans (Nat.lt_two_pow_self).le)

private lemma mvpoly_poly_eq_lem_2406 {κ : Type} [Fintype κ] (X N M : ℕ) (m : κ → Fin N) (hX : 1 ≤ X)
    (hM : card κ * N ≤ M) :
    WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X M (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ o, (m o : ℕ) ≤ M
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
      _ ≤ M := hM
  · rw [mvpoly_poly_eq_lem_1150]; exact Nat.one_le_pow _ _ (by omega)

private lemma mvpoly_poly_prod_eq_lem_8 {K κ : Type} [Field K] [Fintype κ] {N : ℕ} (c : κ → K)
    (m : κ → Fin N) :
    MvPolynomial.aeval c (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) =
      ∏ o, c o ^ (m o : ℕ) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp

private lemma matrix_linear_le_lem_596 {a k r K h j₀ N : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hK : K = 2 * (4 * a * k + 1) ^ r) (hh : h = 2 * a * K) (hj : j₀ = 2 * h * k + 1)
        (hN : N = K ^ (r + 1)) :
    2 * j₀ ^ r ≤ N ∧ 2 * h * k < j₀ ∧ a + 16 * N ^ 6 * (h + 1) ≤ up r a ∧ a * N * (N * h + 1) ≤
        up r a ∧
      1 + (r + 1) * K ≤ up r a ∧ N ≤ up r a ∧ 1 ≤ K := by
  have e1 : 1 + (3 * r + 1) * (r + 1) + ((3 * r + 1) * (r + 1) + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 :=
      by
    nlinarith
  have e2 : r + (3 * r + 1) + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have matrix_linear_eq_lem_9940 : (3 * r + 1) * (r + 1) ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have e0 : 6 * ((3 * r + 1) * (r + 1)) + 3 * r + 5 + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have ha : 1 ≤ a := le_trans hk hka
  have hK1 : 1 ≤ K := by
    rw [hK]; have := Nat.one_le_pow r (4 * a * k + 1) (by omega); omega
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A, A = a + 3 := ⟨_, rfl⟩
  have mvpoly_poly_ideal_exists_lem_42 : up r a = A ^ (40 * (r + 1) ^ 2) := by rw [up, h_step_hyp_60346]
  have hA : 4 ≤ A := by omega
  have hB : 4 * a * k + 1 ≤ A ^ 3 := by
    have h1 : 4 * a * k ≤ 4 * a * a := Nat.mul_le_mul_left _ hka
    have h2 : A ^ 3 = A * A * A := by ring
    rw [h2, h_step_hyp_60346]; nlinarith
  have hKA : K ≤ A ^ (3 * r + 1) := by
    rw [hK, pow_succ, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hB r) (by omega)
  have h_mem_hyp_2742 : N ≤ A ^ ((3 * r + 1) * (r + 1)) := by
    rw [hN, pow_mul]; exact Nat.pow_le_pow_left hKA _
  have abelianHeightsDef_168 : h + 1 ≤ A ^ (3 * r + 3) := by
    have h1 : h + 1 ≤ (2 * a + 1) * K := by rw [hh]; nlinarith
    have h2 : 2 * a + 1 ≤ A ^ 2 := by rw [sq, h_step_hyp_60346]; nlinarith
    calc h + 1 ≤ (2 * a + 1) * K := h1
      _ ≤ A ^ 2 * A ^ (3 * r + 1) := Nat.mul_le_mul h2 hKA
      _ = A ^ (3 * r + 3) := by rw [← pow_add]; ring_nf
  have hmono : ∀ m n, m ≤ n → A ^ m ≤ A ^ n := fun m n hmn => Nat.pow_le_pow_right (by omega) hmn
  have h_eq_hyp_76 : ∀ m, a ≤ A ^ (m + 1) := fun m => by
    have := Nat.one_le_pow m A (by omega); rw [pow_succ]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = (3 * r + 1) * (r + 1) := ⟨_, rfl⟩
  rw [← hE] at h_mem_hyp_2742
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hK1⟩
  ·
    have prop_fld_236 : j₀ ≤ K * (4 * a * k + 1) := by
      rw [hj, hh]; nlinarith
    calc 2 * j₀ ^ r ≤ 2 * (K * (4 * a * k + 1)) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prop_fld_236 r)
      _ = K ^ r * (2 * (4 * a * k + 1) ^ r) := by rw [mul_pow]; ring
      _ = N := by rw [hN, ← hK, pow_succ]
  · omega
  · have h_norm_lt_hyp_22 : 16 ≤ A ^ 2 := by nlinarith
    have h1 : 16 * N ^ 6 * (h + 1)   ≤ A ^ (6 * E + 3 * r + 5) := by
      calc 16 * N ^ 6 * (h + 1) ≤    A ^ 2 * (A ^ E) ^ 6 * A ^ (3 * r + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul h_norm_lt_hyp_22 (Nat.pow_le_pow_left h_mem_hyp_2742 6)) abelianHeightsDef_168
        _ = A ^ (6 * E + 3 * r +     5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have h2 := h_eq_hyp_76 (6 * E + 3 *  r + 5)
    have h3 : A ^ (6 * E + 3 * r     + 5 + 1) = A ^ (6 * E + 3 * r + 5) * A := pow_succ _ _
    have h4 : A ^ (6 * E + 3 * r     + 5 + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _
        (by rw [hE]; exact e0)
    rw [mvpoly_poly_ideal_exists_lem_42]
    have h5 : a ≤ A ^ (6 * E + 3     * r + 5) := le_trans (by omega) (h_eq_hyp_76 (6 * E + 3 * r + 4))
    have core_arithmetic_eq_lem_23628 : 2 * A ^ (6 * E + 3 * r + 5) ≤ A ^ (6 * E + 3 * r + 5) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 : N * h + 1 ≤ A ^ (E + (3 * r + 3)) := by
      have := Nat.mul_le_mul h_mem_hyp_2742 abelianHeightsDef_168
      rw [← pow_add] at this
      have h' : N * h + 1 ≤ N * (h + 1) := by rw [mul_add, mul_one]; omega
      exact h'.trans this
    have h2 : a * N * (N * h + 1) ≤ A * A ^ E * A ^ (E + (3 * r + 3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) h_mem_hyp_2742) h1
    have h3 : A * A ^ E * A ^ (E + (3 * r + 3)) = A ^ (E + 1 + (E + (3 * r + 3))) := by
      rw [← pow_succ', ← pow_add]
    have h4 : E + 1 + (E + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 := by
      have := e1; rw [← hE] at this; omega
    rw [mvpoly_poly_ideal_exists_lem_42]; exact h2.trans (h3.le.trans (hmono _ _ h4))
  · have h1 : r + 1 ≤ A ^ r := by
      have : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
      exact this.trans (Nat.pow_le_pow_left (by omega) r)
    have h2 : (r + 1) * K ≤ A ^ r * A ^ (3 * r + 1) := Nat.mul_le_mul h1 hKA
    rw [← pow_add] at h2
    have h3 := Nat.one_le_pow (r + (3 * r + 1)) A (by omega)
    have h4 : A ^ (r + (3 * r + 1) + 1) = A ^ (r + (3 * r + 1)) * A := pow_succ _ _
    have h5 : A ^ (r + (3 * r + 1) + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _ e2
    have core_arithmetic_eq_lem_23628 : 2 * A ^ (r + (3 * r + 1)) ≤ A ^ (r + (3 * r + 1)) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [mvpoly_poly_ideal_exists_lem_42]; omega
  · rw [mvpoly_poly_ideal_exists_lem_42]; exact h_mem_hyp_2742.trans (hmono _ _ (by rw [hE]; exact matrix_linear_eq_lem_9940))

private lemma sum_eq_of_matrix_lem_258 {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R)
    (g : κ → R) : ∑ b, g b • M.row b = g ᵥ* M := by
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]

private lemma matrix_linear_eq_zero_of_lin_indep_matrix_lem {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R) :
    LinearIndependent R M.row ↔ ∀ g : κ → R, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [sum_eq_of_matrix_lem_258]
  exact ⟨fun h g hg => funext (h g hg), fun h g hg => congrFun (h g hg)⟩

private lemma lin_indep_prop_lem_20 (h_step_hyp_4060 : MvpolyPolySumStruct8) (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) (𝒢 : Germ ℚ) {a X L : ℕ} {κ ι : Type}
    [Finite κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hR : 𝒢.SchemesCurvesNs180 a X L 2)
    (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v) (hf : ∀ l, 𝒢.MatrixLinearNs2330 X L (f l)) (hD : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f).row) :
    LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 v f).row := by
  have := Fintype.ofFinite κ
  classical
  have h_step_hyp_21180 := h_step_hyp_4060 ℚ 𝒢 a X L
  have hsa := hR.1
  have hX := hR.2.2.1
  have h_step_hyp_45240 := (h_step_hyp_21180.2.1 hX).1
  have matrix_linear_eq_lem_5150 := h_step_hyp_21180.2.2.1
  let M : Matrix κ (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => v b (𝒢.T i)
  have h_eq_hyp_2232 : v = fun b => ∑ i, M b i • 𝒢.D i := funext fun b => matrix_linear_eq_lem_5150 (v b)
  have h_mem_hyp_444 : ∀ b i, M b i ∈ 𝒢.z.A := fun b i => (core_arithmetic_eq_lem_15176.2 b i).1
  have hDA : ∀ i l, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i l =>
    (h_step_hyp_21180.2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) (h_step_hyp_45240.2 i)).1
  have hrows : 𝒢.polynomial_rings_eq_lem_4394 v f = M.map 𝒢.z.val * 𝒢.polynomial_rings_eq_lem_4394 𝒢.D f := by
    conv_lhs => rw [h_eq_hyp_2232]
    exact matrix_linear_eq_of_matrix_sum_lem_4 𝒢 M 𝒢.D f h_mem_hyp_444 hDA
  have h_lin_indep_hyp_86 : LinearIndependent 𝒢.K M.row := by
    rw [matrix_linear_eq_zero_of_lin_indep_matrix_lem]
    intro g hg
    have hd : (∑ b, g b • v b) = 0 := by
      rw [matrix_linear_eq_lem_5150 (∑ b, g b • v b)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hg i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [show (∑ b, g b • v b) (𝒢.T i) = 0 by simpa [M] using this, zero_smul]
    have := Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176.1 g hd
    exact funext this
  have h_eq_hyp_4226 : M.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ((linearIndependent_iff_card_eq_finrank_span).mp h_lin_indep_hyp_86).symm
  have hrank := (h_step_hyp_9506 ℚ 𝒢 a X L hR).1 κ (Fin 𝒢.s) M (by simpa using hsa)
    fun b i => core_arithmetic_eq_lem_15176.2 b i
  rw [h_eq_hyp_4226] at hrank
  have h_lin_indep_hyp_150 : LinearIndependent ℚ (M.map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    exact hrank.symm.trans (Matrix.rank_eq_finrank_span_row _)
  rw [hrows, matrix_linear_eq_zero_of_lin_indep_matrix_lem]
  intro g hg
  rw [← Matrix.vecMul_vecMul] at hg
  have h1 := (matrix_linear_eq_zero_of_lin_indep_matrix_lem _).mp hD _ hg
  exact (matrix_linear_eq_zero_of_lin_indep_matrix_lem _).mp h_lin_indep_hyp_150 g h1

private lemma sum_le_of_inj_lem {α γ : Type} [Fintype α] [Fintype γ] {I : α → γ}
    (hI : Function.Injective I) {g : γ → ℝ} (hg : ∀ x, 0 ≤ g x) : ∑ i, g (I i) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h => hI h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x

private lemma lin_indep_prop_of_matrix_lem_14 {κ ι : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ}
    {V : Matrix κ ι ℚ} (hM : M.det ≠ 0) (hV : LinearIndependent ℚ V.row) :
    LinearIndependent ℚ (M * V).row := by
  rw [matrix_linear_eq_zero_of_lin_indep_matrix_lem] at hV ⊢
  intro g hg
  rw [← vecMul_vecMul] at hg
  exact Matrix.eq_zero_of_vecMul_eq_zero hM (hV _ hg)

theorem matrix_linear_eq_lem_9102 : ArtinGaloisNs1386 := by
  intro core_arithmetic_eq_lem_21894 h_step_hyp_4060 h_step_hyp_9506 h_step_hyp_15350 h_step_hyp_19804 𝒢 a a' k X L r J ι β _ _ f v u hk hka mvpoly_poly_ideal_exists_lem_42 h_eq_hyp_3882 h_step_hyp_51808
  classical
  obtain ⟨primeDef_116, h_step_hyp_39782, ⟨h_step_hyp_49586, hcard⟩, hInv⟩ := h_step_hyp_51808
  have hD := h_eq_hyp_3882
  obtain ⟨h_le_hyp_13482, h_le_hyp_6866, h_le_hyp_4022, hX, -⟩ := hD
  have h_step_hyp_53056 : ∀ i ≤ 6, sumDef_256 a' i ≤ sumDef_256 a' 6 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have h_le_hyp_11080 : 4 * sumDef_256 a' 6 ≤ sumDef_256 a' 7 := by
    unfold sumDef_256
    rw [pow_succ _ 6, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 := h_step_hyp_53056 1 (by norm_num)
  have norm_le_lem_26 := h_step_hyp_53056 2 (by norm_num)
  have hc3 := h_step_hyp_53056 3 (by norm_num)
  have h_eq_hyp_8464 := (h_step_hyp_4060 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_eq_hyp_3882
  have h_log_le_hyp_386 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (by positivity) h_eq_hyp_8464.1
  have h_le_hyp_4028 : ∀ L₀ k₀, L ≤ L₀ → L₀ + sumDef_256 a' k₀ ≤ L + sumDef_256 a' 7 → 𝒢.SchemesCurvesNs180 a' X L₀ k₀ :=
      fun L₀ k₀ h1 h2 =>
    (h_eq_hyp_8464.2 a' L₀ 0 h_le_hyp_13482 (by omega) (by omega)).2.1 k₀ h2
  have h_le_hyp_4504 : ∀ L₀ L₀', L ≤ L₀ → L₀' ≤ L + sumDef_256 a' 7 → 𝒢.IsMatrixLinearPropPred40 a' X L₀ L₀' J :=
      fun L₀ L₀' h1 h2 =>
    (h_eq_hyp_8464.2 a' L₀ L₀' h_le_hyp_13482 (by omega) (by omega)).1 h2
  have hmono : ∀ {L₀ L₁ : ℕ} {g : 𝒢.K}, L₀ ≤ L₁ → 𝒢.MatrixLinearNs2330 X L₀ g → 𝒢.MatrixLinearNs2330 X L₁ g := fun h hg =>
    (h_step_hyp_4060 ℚ 𝒢 a' X _).1 X _ _ (by omega) le_rfl h hg
  have diff_deriv_eq_lem_12 : ∀ L₀ (g : 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K), L ≤ L₀ → L₀ + sumDef_256 a' 2 ≤ L + sumDef_256 a' 7 →
      𝒢.MatrixLinearNs2330 X L₀ g → (∀ i, 𝒢.MatrixLinearNs2330 X L₀ (d (𝒢.T i))) → 𝒢.MatrixLinearNs2330 X (L₀ + sumDef_256 a' 2) (d g) :=
    fun L₀ g d h1 h2 hg hd => (h_step_hyp_4060 ℚ 𝒢 a' X L₀).2.2.2.2.2.1 g d (h_le_hyp_4028 L₀ 2 h1 h2) hg hd
  have hfx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (primeDef_116.1.2 l).2
  have coeff_ne_zero_of_val_lem : ∀ {g : 𝒢.K}, 𝒢.z.val g ≠ 0 → g ≠ 0 := fun h h0 => h (by rw [h0, artin_galois_eq_zero_lem_6])
  have h_step_hyp_17208 : 𝒢.WittSubspaceNs64 X L v :=
    ⟨h_step_hyp_49586.1.comp Sum.inl Sum.inl_injective, fun b i => h_step_hyp_49586.2 (Sum.inl b) i⟩
  have hrs : r ≤ a' := by simp at hcard; omega
  have h_lin_indep_hyp_68 : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 v f).row :=
    lin_indep_prop_lem_20 h_step_hyp_4060 h_step_hyp_9506 𝒢 v f (h_le_hyp_4028 L 2 le_rfl (by omega)) h_step_hyp_17208 (fun l => (primeDef_116.1.2 l).1) h_step_hyp_39782
  obtain ⟨I, h_step_hyp_61400, -⟩ := core_arithmetic_eq_lem_21894 ℚ ι (Fin r) AbsoluteValue.trivial (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) hfx h_lin_indep_hyp_68
  set t : Fin r → 𝒢.K := f ∘ I with ht
  have h_inj_hyp_222 : Function.Injective I := by
    intro i j hij
    by_contra hne'
    exact h_step_hyp_61400 (Matrix.det_zero_of_column_eq hne' fun a => by simp [abelianHeightsDef_496, hij])
  have hvt : ∀ a i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a' 2) (v a (t i)) := fun a i =>
    diff_deriv_eq_lem_12 L _ _ le_rfl (by omega) (primeDef_116.1.2 (I i)).1 (h_step_hyp_17208.2 a)
  have h_exists_hyp_344 : abelianHeightsDef_608 v t ≠ 0 := by
    let M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun a i => v a (t i)
    have h_step_hyp_61964 : 𝒢.z.val M.det = (𝒢.polynomial_rings_eq_lem_4394 v t).det := det_mem_of_matrix_lem_30 _ M fun a i => (hvt a i).1
    have h_eq_hyp_9294 : abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I =
        Matrix.of fun a b => (𝒢.z.val (t b))⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 v t a b := by
      ext a b; simp [abelianHeightsDef_496, Germ.polynomial_rings_eq_lem_4394, div_eq_inv_mul, t]
    rw [h_eq_hyp_9294, det_mul_row] at h_step_hyp_61400
    have prop_fld_1538 : M.det ≠ 0 := fun h0 => by
      rw [h0, artin_galois_eq_zero_lem_6] at h_step_hyp_61964
      exact h_step_hyp_61400 (by rw [← h_step_hyp_61964, mul_zero])
    have hJ' : abelianHeightsDef_608 v t = (∏ i, (t i)⁻¹) * M.det := by
      rw [← det_mul_row]; unfold abelianHeightsDef_608; congr 1; ext a i; simp [M, div_eq_inv_mul]
    rw [hJ']
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (coeff_ne_zero_of_val_lem (hfx (I i)))) prop_fld_1538
  obtain ⟨P, h_step_hyp_16968, h_step_hyp_5184, h_step_hyp_35218, h_step_hyp_22546, h_sum_hyp_218, hcomm⟩ := h_step_hyp_15350 ℚ 𝒢 a' X L (Fin r) t v
    (h_le_hyp_4028 L 3 le_rfl (by omega)) ⟨by simpa using hrs, fun i => primeDef_116.1.2 (I i)⟩ h_step_hyp_17208 h_exists_hyp_344
  have hcomm' := hcomm hInv
  set v' : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, P i b • v b with hv'
  have h_det_ne_zero_hyp : (P.map 𝒢.z.val).det ≠ 0 := by
    rw [h_step_hyp_5184, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h_step_hyp_35218
  have h_det_hyp_38 : P.det ≠ 0 := fun h0 => h_det_ne_zero_hyp (by
    rw [← det_mem_of_matrix_lem_30 _ P fun i b => (h_step_hyp_16968 i b).1, h0, artin_galois_eq_zero_lem_6])
  have h_step_hyp_25702 : ∀ {μ : Type} (g : μ → 𝒢.K) L₀, L ≤ L₀ → L₀ + sumDef_256 a' 2 ≤ L + sumDef_256 a' 7 →
      (∀ l, 𝒢.MatrixLinearNs2330 X L₀ (g l)) → 𝒢.polynomial_rings_eq_lem_4394 v' g = P.map 𝒢.z.val * 𝒢.polynomial_rings_eq_lem_4394 v g := fun g L₀ h1 h2 hg =>
    matrix_linear_eq_of_matrix_sum_lem_4 𝒢 P v g (fun i b => (h_step_hyp_16968 i b).1)
      fun b l => (diff_deriv_eq_lem_12 L₀ _ _ h1 h2 (hg l) fun i => hmono h1 (h_step_hyp_17208.2 b i)).1
  have h_lin_indep_hyp_96 : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 v' f).row := by
    rw [h_step_hyp_25702 f L le_rfl (by omega) fun l => (primeDef_116.1.2 l).1]
    exact lin_indep_prop_of_matrix_lem_14 h_det_ne_zero_hyp h_lin_indep_hyp_68
  set K := 2 * (4 * a * k + 1) ^ r with hK
  set h := 2 * a * K with hh
  set j₀ := 2 * h * k + 1 with hj
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080, val_fld_6070⟩ := matrix_linear_le_lem_596 (N := K ^ (r + 1)) hk hka hK hh hj rfl
  have hν : card (Option (Fin r) → Fin K) = K ^ (r + 1) := by simp
  set L₁ := L + sumDef_256 a' 3 with hL₁
  have h_le_hyp_1108 : sumDef_256 a' 1 ≤ sumDef_256 a' 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_3082 : L ≤ size L :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  let c : ι → Option (Fin r) → 𝒢.K := fun l o => o.elim (f l) t
  let Ψ : ι → (Option (Fin r) → Fin K) → 𝒢.K := fun l m => ∏ o, c l o ^ (m o : ℕ)
  have h_step_hyp_57136 : ∀ l o, 𝒢.MatrixLinearNs2330 X L (c l o) ∧ 𝒢.z.val (c l o) ≠ 0 := fun l o => by
    cases o with
    | none => exact primeDef_116.1.2 l
    | some i => exact primeDef_116.1.2 (I i)
  have h_step_hyp_11194 : ∀ l, 𝒢.z.val ∘ Ψ l = fun m => ∏ o, 𝒢.z.val (c l o) ^ (m o : ℕ) := fun l => by
    funext m; exact prod_eq_lem_176 _ _ _ fun o => (h_step_hyp_57136 l o).1.1
  have hΨ : ∀ l, 𝒢.WittSubspaceNs36 a' X L₁ (Ψ l) := fun l => by
    refine ⟨by rw [hν]; exact le_trans polynomial_rings_le_lem_1080 mvpoly_poly_ideal_exists_lem_42, fun m => ⟨?_, ?_⟩⟩
    · have := (h_step_hyp_4060 ℚ 𝒢 a' X L).2.2.2.1 (Option (Fin r)) (c l) _ h_le_hyp_13482 h_le_hyp_6866 hX
        (by simp; exact le_trans (Nat.succ_le_succ hrs) Nat.lt_two_pow_self)
            (fun o => (h_step_hyp_57136 l o).1)
        (mvpoly_poly_eq_lem_2406 X K (size L) m (by omega) (by
          simp only [Fintype.card_option, Fintype.card_fin]; linarith))
      rw [mvpoly_poly_prod_eq_lem_8] at this
      exact hmono (by omega) this
    · rw [show 𝒢.z.val (Ψ l m) = (𝒢.z.val ∘ Ψ l) m from rfl, h_step_hyp_11194]
      exact Finset.prod_ne_zero_iff.mpr fun o _ => pow_ne_zero _ (h_step_hyp_57136 l o).2
  have hsum := primeDef_116.2
  have h_eq_hyp_7622 : ∀ l, Height.logHeight (𝒢.z.val ∘ Ψ l) ≤ (h : ℕ) * J := fun l => by
    rw [h_step_hyp_11194]
    refine (log_height_sum_prod_le_lem_8 K (fun o => 𝒢.z.val (c l o))).trans ?_
    have h1 : logHeight₁ (𝒢.z.val (f l)) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      Finset.single_le_sum (f := fun l' => logHeight₁ (𝒢.z.val (f l')))
          (fun _ _ => zero_le_logHeight₁ _)
        (Finset.mem_univ l)
    have h2 : ∑ i, logHeight₁ (𝒢.z.val (f (I i))) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      sum_le_of_inj_lem h_inj_hyp_222 (g := fun l' => logHeight₁ (𝒢.z.val (f l'))) fun _ => zero_le_logHeight₁ _
    have h3 : ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ 2 * a * J := by
      rw [Fintype.sum_option]
      simp only [c, Option.elim, t, Function.comp]
      linarith
    calc (K : ℝ) * ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ K * (2 * a * J) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((h : ℕ) : ℝ) * J := by rw [hh]; push_cast; ring
  have h_step_hyp_1208 : 𝒢.CoreArithmeticNs172 a X L₁ J f :=
      ⟨⟨primeDef_116.1.1, fun l => ⟨hmono (by omega) (primeDef_116.1.2 l).1, (primeDef_116.1.2 l).2⟩⟩, primeDef_116.2⟩
  have h_step_hyp_44762 : ∀ l, 𝒢.IsExpExistsPred6 a' X (L₁ + sumDef_256 a' 6) J f v' (J / k) ∨
      ∃ y : (Option (Fin r) → Fin K) → 𝒢.K, y ≠ 0 ∧ ∑ m, y m * Ψ l m = 0 ∧ ∀ m, 𝒢.MatrixLinearNs2330 X
          (L₁ + sumDef_256 a' 6) (y m) ∧
        logHeight₁ (𝒢.z.val (y m)) ≤ (card (Option (Fin r) → Fin K) * h + 1 : ℕ) * J ∧ ∀ i, v' i
            (y m) = 0 :=
    fun l => h_step_hyp_19804 𝒢 a a' k h j₀ X L₁ r J ι (Option (Fin r) → Fin K) f v' (Ψ l) hk hka
      (by rw [hν]; exact convexMeasureDef_106.trans mvpoly_poly_ideal_exists_lem_42) (by rw [hν]; exact n1) polynomial_rings_not_lem_24
      (h_le_hyp_4504 L₁ _ (by omega) (by omega)) h_step_hyp_1208 h_step_hyp_22546 h_lin_indep_hyp_96 hcomm' (hΨ l) (h_eq_hyp_7622 l)
  by_cases hS : ∃ l : ι, 𝒢.IsExpExistsPred6 a' X (L₁ + sumDef_256 a' 6) J f v' (J / (k : ℝ))
  · left
    obtain ⟨l, n, f', h_step_hyp_62280, h_mem_hyp_232⟩ := hS
    refine ⟨n, f', ⟨⟨h_step_hyp_62280.1.1, fun q => ⟨hmono (by omega) (h_step_hyp_62280.1.2 q).1, (h_step_hyp_62280.1.2 q).2⟩⟩, h_step_hyp_62280.2⟩, ?_⟩
    rw [h_step_hyp_25702 _ (L₁ + sumDef_256 a' 6) (by omega) (by omega) fun q => (h_step_hyp_62280.1.2 q).1] at h_mem_hyp_232
    exact matrix_linear_prop_of_matrix_det_lem_82 h_det_ne_zero_hyp h_mem_hyp_232
  · right
    simp only [not_exists] at hS
    have hrel := fun l => (h_step_hyp_44762 l).resolve_left (hS l)
    choose Y h_mem_hyp_2608 h_step_hyp_41998 h_step_hyp_62466 using hrel
    let e := Fintype.equivFin (ι × (Option (Fin r) → Fin K))
    let y : Fin (card (ι × (Option (Fin r) → Fin K))) → 𝒢.K := fun q => Y (e.symm q).1 (e.symm q).2
    have h_card_le_hyp_66 := primeDef_116.1.1
    have hB : card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) ≤ a' :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_card_le_hyp_66)) (polynomial_rings_le_lem_1608.trans mvpoly_poly_ideal_exists_lem_42)
    refine ⟨I, card (ι × (Option (Fin r) → Fin K)), y, h_exists_hyp_344, ?_, fun q => ?_, ?_, fun l => ?_⟩
    · rw [Fintype.card_prod, hν]
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hB
    · obtain ⟨hr, -, abs_sum_le_lem_246⟩ := h_step_hyp_62466 (e.symm q).1 (e.symm q).2
      refine ⟨hmono (by omega) hr, fun i => ?_⟩
      have hw : P *ᵥ (fun b => v b (y q)) = 0 := by
        funext i'
        have := abs_sum_le_lem_246 i'
        simpa [v', Matrix.mulVec, dotProduct] using this
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h_det_hyp_38 hw) i
    · calc ∑ q, logHeight₁ (𝒢.z.val (y q))
          = ∑ p : ι × (Option (Fin r) → Fin K), logHeight₁ (𝒢.z.val (Y p.1 p.2)) :=
            e.symm.sum_comp (fun p => logHeight₁ (𝒢.z.val (Y p.1 p.2)))
        _ ≤ ∑ p : ι × (Option (Fin r) → Fin K),
            ((card (Option (Fin r) → Fin K) * h + 1 : ℕ) : ℝ) * J :=
            Finset.sum_le_sum fun p _ => (h_step_hyp_62466 p.1 p.2).2.1
        _ = ((card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) : ℕ) : ℝ) * J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, hν]; push_cast; ring
        _ ≤ a' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) matrix_eq_zero_lem_168
    · refine ⟨mvpolyPolyDef_284 K (fun m => e (l, m)), matrix_linear_prop_lem_1146 K a' _ ?_ ?_, ?_, ?_⟩
      · simp only [Fintype.card_option, Fintype.card_fin]; exact polynomial_rings_le_lem_1756.trans mvpoly_poly_ideal_exists_lem_42
      · simp only [Fintype.card_option, Fintype.card_fin]; exact polynomial_rings_le_lem_1080.trans mvpoly_poly_ideal_exists_lem_42
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp (h_mem_hyp_2608 l)
        exact matrix_linear_ne_zero_lem_584 K _ y ⟨m, by simpa [y] using hm⟩
      · rw [artin_galois_prop_lem_1376]
        simpa [y, Ψ, c, t, Fintype.prod_option] using h_step_hyp_41998 l

end Arithmetic2.V.SharpForm
