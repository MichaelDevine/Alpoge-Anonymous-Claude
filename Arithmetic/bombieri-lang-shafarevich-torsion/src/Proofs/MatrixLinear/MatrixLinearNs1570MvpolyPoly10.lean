module
public import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66.MatrixLinearNs1570
open MvPolynomial Module Arithmetic2.V.EffectiveForm
open Fintype (card)

private def mvpolyPolyDef_10 {ι : Type} (i : ι) (D : ℕ) (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  ∑ s ∈ p.support, monomial (s + Finsupp.single i (D - s.degree)) (p.coeff s)

private lemma deg_eq_lem_70 {ι : Type} (s : ι →₀ ℕ) (c : ℚ) (z : ι → ℚ) (t : ℚ) :
    eval (t • z) (monomial s c) = t ^ s.degree * eval z (monomial s c) := by
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

private lemma polynomial_rings_le_of_poly_lem {ι : Type} (i : ι) {D : ℕ} {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ D) : (mvpolyPolyDef_10 i D p).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ isHomogeneous_monomial _ ?_
  have : s.degree ≤ D := (le_totalDegree hs).trans hp
  rw [map_add, Finsupp.degree_single]
  omega

private lemma matrix_linear_eq_of_mvpoly_poly_lem_168 {ι : Type} (i : ι) {D : ℕ} {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ D) (z : ι → ℚ) (hz : z i = 1) (t : ℚ) :
    eval (t • z) (mvpolyPolyDef_10 i D p) = t ^ D * eval z p := by
  conv_rhs => rw [p.as_sum]
  simp only [mvpolyPolyDef_10, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have : s.degree ≤ D := (le_totalDegree hs).trans hp
  rw [deg_eq_lem_70, map_add, Finsupp.degree_single, ← mul_one (p.coeff s),
    ← monomial_mul_monomial, mul_one, eval_mul, ← X_pow_eq_monomial, eval_pow, eval_X, hz, one_pow,
    mul_one, show s.degree + (D - s.degree) = D by omega]

private lemma mvpoly_poly_eq_lem_864 {ι : Type} {m : ℕ} {f : MvPolynomial ι ℚ}
    (hf : f.IsHomogeneous m) (z : ι → ℚ) (t : ℚ) : eval (t • z) f = t ^ m * eval z f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hs)
  rw [deg_eq_lem_70, hs']

private lemma mvpoly_poly_sum_eq_lem_6 (hN : PolynomialRingsNs86.IsMvpolyPolyIdealEqZeroPred) {g m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ) (hg : 1 ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ (f k).totalDegree ≤ g)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ H : κ → MvPolynomial ι ℚ, (∀ k, (H k).IsHomogeneous (PolynomialRingsNs86.matrixLinearDef_144 (card ι) g)) ∧
      ∑ k, H k * map (Int.castRingHom ℚ) (f k) =
        X i ^ (PolynomialRingsNs86.matrixLinearDef_144 (card ι) g + m) := by
  classical
  set D := PolynomialRingsNs86.matrixLinearDef_144 (card ι) g with hD
  let φ : Option κ → MvPolynomial ι ℚ :=
    fun o ↦ o.elim (X i - 1) fun k ↦ map (Int.castRingHom ℚ) (f k)
  have IsPolyCoeffNatDegLePred6 (o : Option κ) : (φ o).totalDegree ≤ g := by
    cases o with
    | none =>
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simpa [totalDegree_X] using hg
      · simp
    | some k =>
      change (map (Int.castRingHom ℚ) (f k)).totalDegree ≤ g
      exact Finset.sup_le fun s hs ↦ (le_totalDegree (support_map_subset _ (f k) hs)).trans (hf k).2
  have mvpoly_poly_coeff_eq_lem_106 (k : κ) (y : ι → AlgebraicClosure ℚ) :
      aeval y (map (Int.castRingHom ℚ) (f k)) = aeval y (f k) := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have hnz (y : ι → AlgebraicClosure ℚ) : ∃ o, aeval y (φ o) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h1 : y i = 1 := by
      have := hcon none
      simp only [φ, Option.elim, map_sub, aeval_X, map_one] at this
      exact sub_eq_zero.mp this
    have h0 := witt_subspace_prop_of_mvpoly_poly_lem_138 y fun k ↦ by simpa [φ, mvpoly_poly_coeff_eq_lem_106] using hcon (some k)
    simp [h0] at h1
  obtain ⟨h, h_step_hyp_48972, hsum⟩ := hN ℚ ι (Option κ) g φ IsPolyCoeffNatDegLePred6 hnz
  refine ⟨fun k ↦ mvpolyPolyDef_10 i D (h (some k)), fun k ↦ polynomial_rings_le_of_poly_lem i (h_step_hyp_48972 _), ?_⟩
  apply mul_left_cancel₀ (X_ne_zero i : (X i : MvPolynomial ι ℚ) ≠ 0)
  apply MvPolynomial.funext
  intro y
  by_cases hy : y i = 0
  · simp [hy]
  set t := y i with ht
  set z : ι → ℚ := t⁻¹ • y with h_step_hyp_5108
  have hz : z i = 1 := by simp [z, ← ht, hy]
  have hyz : y = t • z := by
    ext j
    have hj : t * (t⁻¹ * y j) = y j := by rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]
    simp [z, hj]
  have key : ∑ k, eval z (h (some k)) * eval z (map (Int.castRingHom ℚ) (f k)) = 1 := by
    have := congrArg (eval z) hsum
    simpa [Fintype.sum_option, φ, hz, map_sum] using this
  have hti : (t • z) i = t := by simp [hz]
  rw [hyz]
  simp only [eval_mul, map_sum, eval_X, eval_pow, hti]
  rw [Finset.sum_congr rfl fun k _ ↦ by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_168 i (h_step_hyp_48972 _) z hz t,
      mvpoly_poly_eq_lem_864 ((hf k).1.map (Int.castRingHom ℚ)) z t]]
  rw [show ∑ k, t ^ D * eval z (h (some k)) * (t ^ m * eval z (map (Int.castRingHom ℚ) (f k))) =
      t ^ (D + m) * ∑ k, eval z (h (some k)) * eval z (map (Int.castRingHom ℚ) (f k)) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring, key, mul_one]

open Matrix Submodule in
private theorem det_inj_exists_lem_2 {K μ ι : Type} [Field K] [Finite ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (a : Fin r → μ) (h : Fin r → ι), Function.Injective h ∧
      (of fun i k ↦ A (a i) (h k)).det ≠ 0 ∧
      ∀ m, A m ∈ span K (Set.range fun i ↦ A (a i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, a, -, h_mem_hyp_2074, hind⟩ := exists_linearIndependent' K A
  have : Finite κ := hind.finite
  let _ := Fintype.ofFinite κ
  let B : Matrix κ ι K := of fun i j ↦ A (a i) j
  have hcols : span K (Set.range B.col) = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, show B.row = A ∘ a from rfl,
      finrank_span_eq_card hind,
      finrank_fintype_fun_eq_card]
  obtain ⟨κ', f, hf, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' K B.col
  let e := (Basis.mk hli (by rw [mvpoly_poly_submodule_exists_lem_6, hcols])).indexEquiv (Pi.basisFun K κ)
  let n := Fintype.equivFin κ
  let S : Matrix κ κ K := of fun i k ↦ B i (f (e.symm k))
  have hS : S.det ≠ 0 := by
    refine (isUnit_iff_isUnit_det S).1 (linearIndependent_cols_iff_isUnit.1 ?_) |>.ne_zero
    exact hli.comp _ e.symm.injective
  refine ⟨Fintype.card κ, a ∘ n.symm, f ∘ e.symm ∘ n.symm,
    hf.comp (e.symm.injective.comp n.symm.injective), ?_, fun m ↦ ?_⟩
  · rwa [show (of fun i k ↦ A ((a ∘ n.symm) i) ((f ∘ e.symm ∘ n.symm) k)) =
      S.submatrix n.symm n.symm from rfl, det_submatrix_equiv_self]
  · rw [show (fun i ↦ A ((a ∘ n.symm) i)) = (A ∘ a) ∘ n.symm from rfl,
      n.symm.surjective.range_comp, h_mem_hyp_2074]
    exact subset_span ⟨m, rfl⟩

open Matrix Submodule in
private theorem det_sum_eq_of_inj_lem {K μ ι : Type} [Field K] [Fintype ι] {r : ℕ} (A : μ → ι → K)
    (b : μ → K) (a : Fin r → μ) (h : Fin r → ι) (hh : Function.Injective h)
    (diff_det_eq_of_matrix_lem_6 : (of fun i k ↦ A (a i) (h k)).det ≠ 0)
    (h_mem_hyp_2074 : ∀ m, A m ∈ span K (Set.range fun i ↦ A (a i)))
    (h_exists_hyp_20 : ∃ c : ι → K, ∀ m, ∑ j, A m j * c j = b m) (m : μ) :
    ∑ j, A m j * Function.extend h (fun k ↦ (of fun i k ↦ A (a i) (h k)).det⁻¹ *
      ((of fun i k ↦ A (a i) (h k)).updateCol k (b ∘ a)).det) 0 j = b m := by
  obtain ⟨c₀, hc₀⟩ := h_exists_hyp_20
  set M : Matrix (Fin r) (Fin r) K := of fun i k ↦ A (a i) (h k)
  set c := Function.extend h (fun k ↦ M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0
  have hsum (v : ι → K) : ∑ j, v j * c j = ∑ k, v (h k) * (M.det⁻¹ * (M.updateCol k (b ∘ a)).det) :=
    (Fintype.sum_of_injective h hh _ _ (fun j hj ↦ by simp [c, Function.extend_apply' _ _ _ hj])
      fun k ↦ by simp [c, hh.extend_apply]).symm
  have artin_galois_le_lem_3434 (i : Fin r) : ∑ j, A (a i) j * c j = ∑ j, A (a i) j * c₀ j := by
    have := congrFun (mulVec_cramer M (b ∘ a)) i
    simp only [mulVec, dotProduct, cramer_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at this
    rw [hsum, hc₀, ← inv_mul_cancel_left₀ diff_det_eq_of_matrix_lem_6 (b (a i)), ← this, Finset.mul_sum]
    simp [M, mul_left_comm]
  have key : ∀ v ∈ span K (Set.range fun i ↦ A (a i)), ∑ j, v j * c j = ∑ j, v j * c₀ j := by
    intro v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact artin_galois_le_lem_3434 i
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul t x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  rw [key _ (h_mem_hyp_2074 m), hc₀]

open Matrix in
private lemma sum_exists_lem_290 {μ J : Type} [Fintype J] (A : μ → J → ℤ) (b : μ → ℤ) {B : ℕ}
    (hB : 1 ≤ B) (hA : ∀ e j, (A e j).natAbs ≤ B) (hb : ∀ e, (b e).natAbs ≤ B)
    (h_exists_hyp_20 : ∃ c : J → ℚ, ∀ e, ∑ j, (A e j : ℚ) * c j = b e) :
    ∃ (R : ℤ) (c : J → ℤ), R ≠ 0 ∧ (∀ j, (c j).natAbs ≤ (card J).factorial * B ^ card J) ∧
      ∀ e, ∑ j, A e j * c j = R * b e := by
  classical
  obtain ⟨r, a, h, hh, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := det_inj_exists_lem_2 fun e j ↦ (A e j : ℚ)
  set IsPolyCardExistsPred : Matrix (Fin r) (Fin r) ℤ := of fun i k ↦ A (a i) (h k)
  set M : Matrix (Fin r) (Fin r) ℚ := of fun i k ↦ (A (a i) (h k) : ℚ)
  have hM : M = IsPolyCardExistsPred.map (Int.cast) := by ext; simp [M, IsPolyCardExistsPred]
  have h_log_hyp_324 : (IsPolyCardExistsPred.det : ℚ) = M.det := by rw [hM, Int.cast_det]
  have hU (k : Fin r) : ((IsPolyCardExistsPred.updateCol k (b ∘ a)).det : ℚ) =
      (M.updateCol k (fun i ↦ (b (a i) : ℚ))).det := by
    rw [Int.cast_det]
    congr 1
    ext i l
    simp [updateCol_apply, M, IsPolyCardExistsPred]
  have h_norm_lt_hyp_44 : IsPolyCardExistsPred.det ≠ 0 := by
    intro h0
    apply diff_det_eq_of_matrix_lem_6
    rw [← h_log_hyp_324, h0, Int.cast_zero]
  set submoduleDef_248 : J → ℤ := Function.extend h (fun k ↦ (IsPolyCardExistsPred.updateCol k (b ∘ a)).det) 0
  have hr : r ≤ card J := by simpa using Fintype.card_le_of_injective h hh
  refine ⟨IsPolyCardExistsPred.det, submoduleDef_248, h_norm_lt_hyp_44, fun j ↦ ?_, fun e ↦ ?_⟩
  · by_cases hj : ∃ k, h k = j
    · obtain ⟨k, rfl⟩ := hj
      simp only [submoduleDef_248, hh.extend_apply]
      have hle := Matrix.det_le (A := IsPolyCardExistsPred.updateCol k (b ∘ a)) (abv := AbsoluteValue.abs)
        (x := (B : ℤ)) fun i l ↦ by
          rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]
          rw [updateCol_apply]
          split_ifs
          · exact_mod_cast hb _
          · exact_mod_cast hA _ _
      rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at hle
      have h1 : (Nat.factorial r * B ^ r : ℕ) ≤ (card J).factorial * B ^ card J :=
        Nat.mul_le_mul (Nat.factorial_le hr) (Nat.pow_le_pow_right hB hr)
      have h2 : ((IsPolyCardExistsPred.updateCol k (b ∘ a)).det.natAbs : ℤ) ≤ (Nat.factorial r * B ^ r : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        exact hle
      have h3 : (IsPolyCardExistsPred.updateCol k (b ∘ a)).det.natAbs ≤ Nat.factorial r * B ^ r := by
        exact_mod_cast h2
      exact h3.trans h1
    · simp [submoduleDef_248, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hj ⟨k, hk⟩]
  · have h_sum_hyp_126 : ∑ j, (A e j : ℚ) * Function.extend h (fun k ↦ M.det⁻¹ *
        (M.updateCol k ((fun e ↦ (b e : ℚ)) ∘ a)).det) 0 j = b e :=
      det_sum_eq_of_inj_lem (fun e j ↦ (A e j : ℚ)) (fun e ↦ (b e : ℚ)) a h hh diff_det_eq_of_matrix_lem_6 h_mem_hyp_2074 h_exists_hyp_20 e
    have hc (j : J) : (submoduleDef_248 j : ℚ) = M.det * Function.extend h (fun k ↦ M.det⁻¹ *
        (M.updateCol k ((fun e ↦ (b e : ℚ)) ∘ a)).det) 0 j := by
      by_cases hj : ∃ k, h k = j
      · obtain ⟨k, rfl⟩ := hj
        simp only [submoduleDef_248, hh.extend_apply]
        rw [hU, mul_inv_cancel_left₀ diff_det_eq_of_matrix_lem_6]
        rfl
      · simp [submoduleDef_248, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hj ⟨k, hk⟩]
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul]
    simp_rw [hc]
    rw [h_log_hyp_324, ← h_sum_hyp_126, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

def matrixLinearDef_922 (g : ℕ) : ℕ := (g + 2) ^ (g * (g + 4))

def matrixLinearDef_1054 (g : ℕ) : ℕ :=
  matrixLinearDef_922 g ^ (matrixLinearDef_922 g + 1) * 2 ^ (g * matrixLinearDef_922 g)

private def IsCardDegLePred (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) : Finset (ι →₀ ℕ) :=
  ((Finset.univ : Finset (ι → Fin (D + 1))).image fun v ↦
    Finsupp.equivFunOnFinite.symm fun j ↦ (v j : ℕ)).filter (·.degree = D)

private lemma card_le_lem_186 (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    (IsCardDegLePred ι D).card ≤ (D + 1) ^ card ι := by
  unfold IsCardDegLePred
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp [Finset.card_univ, Fintype.card_fin]

private lemma matrix_linear_mem_of_deg_lem {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {s : ι →₀ ℕ}
    (hs : s.degree = D) : s ∈ IsCardDegLePred ι D := by
  unfold IsCardDegLePred
  have hle (j : ι) : s j < D + 1 := by
    refine Nat.lt_succ_of_le (hs ▸ ?_)
    by_cases hj : j ∈ s.support
    · exact Finset.single_le_sum (f := fun i ↦ s i) (fun _ _ ↦ Nat.zero_le _) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨fun j ↦ ⟨s j, hle j⟩, Finset.mem_univ _, ?_⟩, hs⟩
  ext j
  simp

private lemma matrix_linear_le_lem_1036 {g n k : ℕ} (hg : 1 ≤ g) (h : n + k ≤ g) :
    n * k * (PolynomialRingsNs86.matrixLinearDef_144 n g + 1) ^ n ≤ matrixLinearDef_922 g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hD : PolynomialRingsNs86.matrixLinearDef_144 n g + 1 ≤ (g + 2) ^ (g + 3) := by
    unfold PolynomialRingsNs86.matrixLinearDef_144
    have h1 : (g + 1) ^ (n + 2) < (g + 2) ^ (n + 2) := Nat.pow_lt_pow_left (by omega) (by omega)
    calc (n + 2) * (g + 1) ^ (n + 2) + 1 ≤ (n + 2) * ((g + 1) ^ (n + 2) + 1) := by nlinarith
      _ ≤ (g + 2) * (g + 2) ^ (n + 2) := Nat.mul_le_mul (by omega) h1
      _ = (g + 2) ^ (n + 3) := by ring
      _ ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnk : n * k ≤ (g + 2) ^ 2 := by nlinarith
  unfold matrixLinearDef_922
  calc n * k * (PolynomialRingsNs86.matrixLinearDef_144 n g + 1) ^ n ≤ (g + 2) ^ 2 * ((g + 2) ^ (g + 3)) ^ n :=
        Nat.mul_le_mul hnk (Nat.pow_le_pow_left hD n)
    _ = (g + 2) ^ (2 + (g + 3) * n) := by rw [← pow_mul, ← pow_add]
    _ ≤ (g + 2) ^ (g * (g + 4)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

private lemma matrix_linear_le_lem_1446 {g t j : ℕ} (ht : t ≤ matrixLinearDef_922 g)
    (hj : j ≤ matrixLinearDef_922 g) : t * (j.factorial * (2 ^ g) ^ j) ≤ matrixLinearDef_1054 g := by
  have hQ : 0 < matrixLinearDef_922 g := by unfold matrixLinearDef_922; positivity
  have hfac : j.factorial ≤ matrixLinearDef_922 g ^ matrixLinearDef_922 g :=
    (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hj j).trans (Nat.pow_le_pow_right hQ hj))
  have htwo : (2 ^ g) ^ j ≤ 2 ^ (g * matrixLinearDef_922 g) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left g hj)
  calc t * (j.factorial * (2 ^ g) ^ j)
      ≤ matrixLinearDef_922 g * (matrixLinearDef_922 g ^ matrixLinearDef_922 g * 2 ^ (g * matrixLinearDef_922 g)) :=
        Nat.mul_le_mul ht (Nat.mul_le_mul hfac htwo)
    _ = matrixLinearDef_1054 g := by unfold matrixLinearDef_1054; ring

private lemma matrix_linear_le_lem_864 (g : ℕ) : matrixLinearDef_922 g ≤ 2 ^ ((g + 2) ^ 3) := by
  unfold matrixLinearDef_922
  calc (g + 2) ^ (g * (g + 4)) ≤ (2 ^ (g + 2)) ^ (g * (g + 4)) :=
        Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := g + 2)).le _
    _ = 2 ^ ((g + 2) * (g * (g + 4))) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((g + 2) ^ 3) := Nat.pow_le_pow_right two_pos (by nlinarith)

private lemma matrix_linear_le_lem_2448 (g : ℕ) :
    matrixLinearDef_1054 g ≤ 2 ^ ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) := by
  have hQ := matrix_linear_le_lem_864 g
  unfold matrixLinearDef_1054
  calc matrixLinearDef_922 g ^ (matrixLinearDef_922 g + 1) * 2 ^ (g * matrixLinearDef_922 g)
      ≤ (2 ^ ((g + 2) ^ 3)) ^ (2 ^ ((g + 2) ^ 3) + 1) * 2 ^ (g * 2 ^ ((g + 2) ^ 3)) := by
        refine Nat.mul_le_mul ((Nat.pow_le_pow_left hQ _).trans ?_) ?_
        · exact Nat.pow_le_pow_right (by positivity) (by omega)
        · exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left g hQ)
    _ = 2 ^ ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) := by
        rw [← pow_mul, ← pow_add]

private lemma matrix_linear_le_lem_1996 (g : ℕ) :
    g + ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) ≤
      2 ^ (10 * (g + 2) ^ 3) := by
  have matrix_linear_mem_lem_2216 : g ≤ (g + 2) ^ 3 := (Nat.le_add_right g 2).trans (Nat.le_self_pow (by norm_num) _)
  have hc1 : 1 ≤ (g + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 2) ^ 3 = c at matrix_linear_mem_lem_2216 hc1 ⊢
  have h_step_hyp_60864 : c < 2 ^ c := Nat.lt_two_pow_self
  have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  calc g + (c * (2 ^ c + 1) + g * 2 ^ c) ≤ 4 * c * 2 ^ c := by
        nlinarith [Nat.mul_le_mul matrix_linear_mem_lem_2216 (le_refl (2 ^ c)), Nat.mul_le_mul_left c hp]
    _ ≤ 4 * 2 ^ c * 2 ^ c := by gcongr
    _ = 2 ^ (2 * c + 2) := by rw [show 2 * c + 2 = c + c + 2 by ring, pow_add, pow_add]; ring
    _ ≤ 2 ^ (10 * c) := Nat.pow_le_pow_right two_pos (by omega)

theorem log_le_lem_22 (g : ℕ) :
    (g : ℝ) + Real.log (matrixLinearDef_1054 g) ≤ ((2 ^ (10 * (g + 2) ^ 3) : ℕ) : ℝ) := by
  have hB : 0 < matrixLinearDef_1054 g := by unfold matrixLinearDef_1054 matrixLinearDef_922; positivity
  have h1 : (matrixLinearDef_1054 g : ℝ) ≤
      ((2 ^ ((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (matrix_linear_le_lem_2448 g)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have diff_on_diff_exists_lem_8 : Real.log (matrixLinearDef_1054 g) ≤
      (((g + 2) ^ 3 * (2 ^ ((g + 2) ^ 3) + 1) + g * 2 ^ ((g + 2) ^ 3) : ℕ) : ℝ) := by
    refine (Real.log_le_log (by exact_mod_cast hB) h1).trans ?_
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_eq_hyp_6
  have hE := Nat.cast_le (α := ℝ) |>.mpr (matrix_linear_le_lem_1996 g)
  rw [Nat.cast_add] at hE
  linarith

private lemma coeff_prop_of_mvpoly_poly_lem_46 {R ι κ : Type} [CommRing R] [Fintype κ] (T : Finset (ι →₀ ℕ))
    (f : κ → MvPolynomial ι R) (c : κ × T → R) (e : ι →₀ ℕ) :
    (∑ k, (∑ s : T, monomial (s : ι →₀ ℕ) (c (k, s))) * f k).coeff e =
      ∑ j : κ × T, (monomial (j.2 : ι →₀ ℕ) 1 * f j.1).coeff e * c j := by
  rw [Fintype.sum_prod_type, coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h : monomial (s : ι →₀ ℕ) (c (k, s)) = C (c (k, s)) * monomial (s : ι →₀ ℕ) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h, mul_assoc, coeff_C_mul, mul_comm]

private lemma matrix_linear_mem_of_coeff_sum_lem_2 {R ι : Type} [CommRing R] [DecidableEq ι] (T : Finset (ι →₀ ℕ))
    (c : T → R) (t : ι →₀ ℕ) :
    (∑ s : T, monomial (s : ι →₀ ℕ) (c s)).coeff t = if h : t ∈ T then c ⟨t, h⟩ else 0 := by
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · intro s _ hs
      rw [ite_eq_right_iff]
      exact fun he ↦ absurd (Subtype.ext he) hs
    · simp
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd s.2 h

private lemma coeff_le_of_mvpoly_poly_lem_60 {ι : Type} (p : MvPolynomial ι ℤ) (t : ι →₀ ℕ) :
    (p.coeff t).natAbs ≤ ∑ a ∈ p.support, (p.coeff a).natAbs := by
  by_cases ht : t ∈ p.support
  · exact Finset.single_le_sum (f := fun a ↦ (p.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _) ht
  · rw [notMem_support_iff.mp ht]
    simp

private lemma sum_eq_lem_1184 {R ι J : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype J]
    (i : ι) (A : J → R) (c : ι × J → R) :
    ∑ p : ι × J, (if p.1 = i then A p.2 else 0) * c p = ∑ j, A j * c (i, j) := by
  rw [Fintype.sum_prod_type]
  simp [ite_mul]

theorem mvpoly_poly_supp_exists_lem_2 (hN : PolynomialRingsNs86.IsMvpolyPolyIdealEqZeroPred) {g m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ) (hcard : card ι + card κ + m ≤ g)
    (hι : Nonempty ι) (hf : ∀ k, (f k).IsHomogeneous m ∧ Bounded2 g (f k))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) :
    ∃ (R : ℤ) (a : ι → κ → MvPolynomial ι ℤ), R ≠ 0 ∧
      (∀ i k, (a i k).IsHomogeneous (PolynomialRingsNs86.matrixLinearDef_144 (card ι) g) ∧
        ∑ s ∈ (a i k).support, ((a i k).coeff s).natAbs ≤ matrixLinearDef_1054 g) ∧
      ∀ i, ∑ k, a i k * f k = C R * X i ^ (PolynomialRingsNs86.matrixLinearDef_144 (card ι) g + m) := by
  classical
  set D := PolynomialRingsNs86.matrixLinearDef_144 (card ι) g with hD
  set T := IsCardDegLePred ι D with hT
  have hg : 1 ≤ g := by
    have := Fintype.card_pos (α := ι)
    omega
  have hκ : Nonempty κ := by
    by_contra hκ
    have : IsEmpty κ := not_nonempty_iff.mp hκ
    have h1 := congrFun (witt_subspace_prop_of_mvpoly_poly_lem_138 (fun _ ↦ 1) fun k ↦ isEmptyElim k) (Classical.arbitrary ι)
    simp at h1
  have h_deg_eq_hyp_8 (s : T) : (s : ι →₀ ℕ).degree = D := by
    have hs := s.2
    simp only [hT, IsCardDegLePred, Finset.mem_filter] at hs
    exact hs.2
  choose H hH h_eq_hyp_9546 using
    mvpoly_poly_sum_eq_lem_6 hN f hg (fun k ↦ ⟨(hf k).1, (hf k).2.1⟩) witt_subspace_prop_of_mvpoly_poly_lem_138
  set A₀ : (ι →₀ ℕ) → κ × T → ℤ := fun e j ↦ (monomial (j.2 : ι →₀ ℕ) 1 * f j.1).coeff e
    with hA₀
  set A : ι × (ι →₀ ℕ) → ι × (κ × T) → ℤ := fun e j ↦ if j.1 = e.1 then A₀ e.2 j.2 else 0
    with h_step_hyp_60346
  set b : ι × (ι →₀ ℕ) → ℤ := fun e ↦ (X e.1 ^ (D + m) : MvPolynomial ι ℤ).coeff e.2 with h_step_hyp_54758
  have hA (e : ι × (ι →₀ ℕ)) (j : ι × (κ × T)) : (A e j).natAbs ≤ 2 ^ g := by
    simp only [h_step_hyp_60346, hA₀]
    split_ifs
    · rw [coeff_monomial_mul']
      split_ifs
      · rw [one_mul]
        exact (coeff_le_of_mvpoly_poly_lem_60 _ _).trans (hf j.2.1).2.2
      · simp
    · simp
  have hb (e : ι × (ι →₀ ℕ)) : (b e).natAbs ≤ 2 ^ g := by
    simp only [h_step_hyp_54758, X_pow_eq_monomial, coeff_monomial]
    split_ifs
    · exact Nat.one_le_two_pow
    · simp
  have hHT (i : ι) (k : κ) :
      ∑ s : T, monomial (s : ι →₀ ℕ) ((H i k).coeff (s : ι →₀ ℕ)) = H i k := by
    refine MvPolynomial.ext _ _ fun t ↦ ?_
    rw [matrix_linear_mem_of_coeff_sum_lem_2]
    split_ifs with ht
    · rfl
    · by_contra coeff_ne_zero_of_val_lem
      refine ht (matrix_linear_mem_of_deg_lem ?_)
      have := hH i k (Ne.symm coeff_ne_zero_of_val_lem)
      rwa [Finsupp.degree_eq_weight_one]
  have hcast (p : MvPolynomial ι ℤ) (t : ι →₀ ℕ) :
      ((p.coeff t : ℤ) : ℚ) = (map (Int.castRingHom ℚ) p).coeff t := by
    rw [coeff_map]
    rfl
  have h_exists_hyp_20 : ∃ c : ι × (κ × T) → ℚ, ∀ e, ∑ j, (A e j : ℚ) * c j = b e := by
    refine ⟨fun j ↦ (H j.1 j.2.1).coeff (j.2.2 : ι →₀ ℕ), fun e ↦ ?_⟩
    have hsplit : ∑ j, (A e j : ℚ) * (H j.1 j.2.1).coeff (j.2.2 : ι →₀ ℕ) =
        ∑ j : κ × T, (A₀ e.2 j : ℚ) * (H e.1 j.1).coeff (j.2 : ι →₀ ℕ) := by
      rw [← sum_eq_lem_1184 e.1 (fun j : κ × T ↦ (A₀ e.2 j : ℚ))
        (fun j ↦ (H j.1 j.2.1).coeff (j.2.2 : ι →₀ ℕ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [h_step_hyp_60346]
      split_ifs <;> simp
    rw [hsplit]
    calc ∑ j : κ × T, (A₀ e.2 j : ℚ) * (H e.1 j.1).coeff (j.2 : ι →₀ ℕ)
        = ∑ j : κ × T, (monomial (j.2 : ι →₀ ℕ) 1 * map (Int.castRingHom ℚ) (f j.1)).coeff e.2 *
            (H e.1 j.1).coeff (j.2 : ι →₀ ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hA₀, hcast, map_mul, map_monomial, map_one]
      _ = (∑ k, (∑ s : T, monomial (s : ι →₀ ℕ) ((H e.1 k).coeff (s : ι →₀ ℕ))) *
            map (Int.castRingHom ℚ) (f k)).coeff e.2 :=
          (coeff_prop_of_mvpoly_poly_lem_46 T (fun k ↦ map (Int.castRingHom ℚ) (f k))
            (fun j ↦ (H e.1 j.1).coeff (j.2 : ι →₀ ℕ)) e.2).symm
      _ = b e := by
          simp_rw [hHT]
          rw [h_eq_hyp_9546, h_step_hyp_54758, hcast, map_pow, map_X]
  obtain ⟨R, c, hR, hc, h_step_hyp_7084⟩ := sum_exists_lem_290 A b Nat.one_le_two_pow hA hb h_exists_hyp_20
  refine ⟨R, fun i k ↦ ∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s)), hR, fun i k ↦ ⟨?_, ?_⟩,
    fun i ↦ ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_monomial _ (h_deg_eq_hyp_8 s)
  · have h_nat_deg_hyp_74 := matrix_linear_le_lem_1036 (n := card ι) (k := card κ) hg (by omega)
    have hpos : 0 < card ι * card κ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hTcard : T.card ≤ matrixLinearDef_922 g :=
      (card_le_lem_186 ι D).trans ((Nat.le_mul_of_pos_left _ hpos).trans h_nat_deg_hyp_74)
    have h_step_hyp_31224 : card (ι × (κ × T)) ≤ matrixLinearDef_922 g := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, ← mul_assoc]
      exact (Nat.mul_le_mul_left _ (card_le_lem_186 ι D)).trans h_nat_deg_hyp_74
    have hsupp : (∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).support ⊆ T := by
      intro t ht
      rw [MvPolynomial.mem_support_iff, matrix_linear_mem_of_coeff_sum_lem_2] at ht
      by_contra h
      simp [h] at ht
    calc ∑ s ∈ (∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).support,
          ((∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).coeff s).natAbs
        ≤ ∑ t ∈ T, ((∑ s : T, monomial (s : ι →₀ ℕ) (c (i, k, s))).coeff t).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ Nat.zero_le _
      _ ≤ ∑ _t ∈ T, (card (ι × (κ × T))).factorial * (2 ^ g) ^ card (ι × (κ × T)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [matrix_linear_mem_of_coeff_sum_lem_2]
          simp only [ht, ↓reduceDIte]
          exact hc _
      _ = T.card * ((card (ι × (κ × T))).factorial * (2 ^ g) ^ card (ι × (κ × T))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ matrixLinearDef_1054 g := matrix_linear_le_lem_1446 hTcard h_step_hyp_31224
  · refine MvPolynomial.ext _ _ fun e ↦ ?_
    rw [coeff_prop_of_mvpoly_poly_lem_46 T f (fun j ↦ c (i, j)) e, coeff_C_mul]
    have := h_step_hyp_7084 (i, e)
    rw [← sum_eq_lem_1184 i (fun j : κ × T ↦ A₀ e j) c] at *
    convert this using 2

end Arithmetic2.V.WittSubspaceNs66.MatrixLinearNs1570
