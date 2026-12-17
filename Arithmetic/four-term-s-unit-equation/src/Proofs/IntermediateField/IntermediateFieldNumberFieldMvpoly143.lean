import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace aux_sym_8647

def aux_sym_3851 (al x0 x1 : ℤ) : Fin 4 → Fin 3 → ℤ :=
  ![![1, -al, x0], ![0, 1, x1], ![0, 0, 1], ![-1, al - 1, -(x0 + x1 + 1)]]

def mvpolyAevalDef_51 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (fun j : Fin 3 => aux_sym_378 (aux_sym_3851 al x0 x1) 1 (X 0) (X 1) j.castSucc) G

def aux_decl_269 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem eq_of_mvpoly_lem_166 {σ : Type} (G : MvPolynomial σ ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (r : ℚ) (v : σ → ℚ) : aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at aux_sym_8921
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← aux_sym_8921, Finsupp.sum]

theorem aeval_eq_of_mvpoly_lem_164 {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (r : K) (v : σ → K) :
    aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at aux_sym_8921
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← aux_sym_8921, Finsupp.sum]

theorem aeval_eval_eq_of_mvpoly_lem_6 {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : K) = aeval (fun j => (r j : K)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem aeval_eq_of_mvpoly_lem_103 {σ K : Type} [Field K] [CharZero K] (G : MvPolynomial σ ℤ) (v : σ → K) :
    aeval v (map (Int.castRingHom ℚ) G) = aeval v G := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aux_decl_186 {K : Type} [Field K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (al x0 x1 : ℤ) (s : Fin 4 → K) (hs : auxDef_210 s)
    (hsG : aeval (Fin.init s) G = 0) (hb : s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0) :
    (∀ j, ∑ i, aux_sym_3851 al x0 x1 i j = 0) ∧
      (∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 (aux_sym_3851 al x0 x1) z x y) ∧
      (∀ i, s i = (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)) * aux_sym_378 (aux_sym_3851 al x0 x1) 1
        ((s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)))
        (s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))) i) ∧
      aeval ![(s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
        s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))] (mvpolyAevalDef_51 G al x0 x1) = 0 := by
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  obtain ⟨A, hA⟩ : ∃ A, A = s 1 - x1 * s 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s 0 - x0 * s 2 + al * A := ⟨_, rfl⟩
  rw [← hA, ← hB] at hb ⊢
  have h0 : s 0 = B - al * A + x0 * s 2 := by rw [hB]; ring
  have h1 : s 1 = A + x1 * s 2 := by rw [hA]; ring
  have h3 : s 3 = -B + (al - 1) * A - (x0 + x1 + 1) * s 2 := by
    rw [hB, hA]; linear_combination hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [aux_sym_3851, Fin.sum_univ_four]
  · intro v aux_sym_6589
    have hv' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using aux_sym_6589
    refine ⟨v 0 - x0 * v 2 + al * (v 1 - x1 * v 2), v 1 - x1 * v 2, v 2, ?_⟩
    funext i
    fin_cases i <;> simp [aux_sym_378, aux_sym_3851]
    linarith
  · intro i
    fin_cases i <;> simp only [aux_sym_378, aux_sym_3851] <;> simp <;> field_simp <;>
      simp only [h0, h1, h3] <;> ring
  · unfold mvpolyAevalDef_51
    rw [aeval_eq_bind₁, aeval_bind₁]
    have aux_sym_2202 : (fun j : Fin 3 => aeval ![A / B, s 2 / B]
        (aux_sym_378 (aux_sym_3851 al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc)) =
        fun j => B⁻¹ * Fin.init s j := by
      funext j
      fin_cases j <;> simp [aux_sym_378, aux_sym_3851, Fin.init] <;> field_simp <;> simp only [h0, h1] <;> ring
    rw [aux_sym_2202, aeval_eq_of_mvpoly_lem_164 G e he, hsG, mul_zero]

theorem mvpoly_aeval_le_lem_16 {σ τ : Type} (G : MvPolynomial σ ℤ) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g G).totalDegree ≤ G.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (d i) (hg i))

theorem eval_eq_lem_100 {σ : Type} (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : ℚ) = aeval (fun j => (r j : ℚ)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem ne_zero_of_mvpoly_lem_4 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0)
    (he : G.IsHomogeneous e) : (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro hD0
  apply hG
  have hF : (G * X 2).IsHomogeneous (e + 1) := he.mul (isHomogeneous_X _ _)
  have h0 : G * X 2 = 0 := by
    refine hF.eq_zero_of_forall_eval_eq_zero fun r => ?_
    rw [eval_mul, eval_X]
    by_cases hr : r 2 = 0
    · simp [hr]
    apply mul_eq_zero_of_left
    have hrq : (r 2 : ℚ) ≠ 0 := by exact_mod_cast hr
    have key : ((eval r G : ℤ) : ℚ) = (r 2 : ℚ) ^ e *
        aeval ![(r 0 : ℚ) / r 2, (r 1 : ℚ) / r 2]
          (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) := by
      rw [eval_eq_lem_100, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁, ← eq_of_mvpoly_lem_166 G e he]
      refine congrArg (fun f => aeval f G) ?_
      funext j
      fin_cases j <;> simp <;> field_simp
    rw [hD0, map_zero, mul_zero] at key
    exact_mod_cast key
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem aux_decl_415 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0) (he : G.IsHomogeneous e) :
    ∃ x0 x1 : ℤ, 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e ∧ eval ![x0, x1, 1] G ≠ 0 := by
  set D : MvPolynomial (Fin 2) ℤ := aeval ![X 0, X 1, 1] G with h_step_7547
  have hD : D ≠ 0 := ne_zero_of_mvpoly_lem_4 G e hG he
  have h_step_41706 : D.totalDegree ≤ e := by
    refine (mvpoly_aeval_le_lem_16 G _ fun i => ?_).trans (by rw [he.totalDegree hG])
    fin_cases i <;> simp [totalDegree_X]
  obtain ⟨t, ht, htd⟩ := Finset.exists_mem_eq_sup D.support (support_nonempty.mpr hD)
    fun s => s.sum fun _ e => e
  have h_step_25190 : D.totalDegree = Finsupp.degree t := htd
  obtain ⟨p, hpS, hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero D t
    (mem_support_iff.mp ht) h_step_25190 (fun _ => Finset.Icc (0 : ℤ) e) fun i => by
      have h1 : t i ≤ D.totalDegree :=
        (monomial_le_degreeOf i ht).trans (degreeOf_le_totalDegree _ _)
      simp only [Int.card_Icc]
      omega
  refine ⟨p 0, p 1, (Finset.mem_Icc.mp (hpS 0)).1, (Finset.mem_Icc.mp (hpS 0)).2,
    (Finset.mem_Icc.mp (hpS 1)).1, (Finset.mem_Icc.mp (hpS 1)).2, ?_⟩
  have : eval p D = eval ![p 0, p 1, 1] G := by
    simp only [← aeval_eq_eval]
    rw [h_step_7547, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁]
    refine congrArg (fun f => aeval f G) ?_
    funext j
    fin_cases j <;> simp
  rwa [← this]

theorem coeff_sum_eq_of_mvpoly_lem_36 {σ : Type} (P : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : P.support ⊆ S) : aux_decl_269 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem le_of_mvpoly_lem_88 {σ : Type} (P Q : MvPolynomial σ ℤ) : aux_decl_269 (P + Q) ≤ aux_decl_269 P + aux_decl_269 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_36 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_36 P _ Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_36 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]; exact Int.natAbs_add_le _ _

theorem sum_le_of_finset_lem_11 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_decl_269 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_decl_269 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_decl_269]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_88 _ _).trans (by omega)

theorem aux_lem_2979 {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : aux_decl_269 (monomial d a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [aux_decl_269, ha]
  · simp [aux_decl_269, support_monomial, ha]

theorem aux_le_lem_9933 {σ : Type} (P Q : MvPolynomial σ ℤ) : aux_decl_269 (P * Q) ≤ aux_decl_269 P * aux_decl_269 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h, show aux_decl_269 P * aux_decl_269 Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs by
        rw [aux_decl_269, aux_decl_269, Finset.sum_mul_sum]]
  refine (sum_le_of_finset_lem_11 _ _).trans (Finset.sum_le_sum fun a _ => (sum_le_of_finset_lem_11 _ _).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun b _ => by rw [aux_lem_2979, Int.natAbs_mul]

theorem mvpoly_eq_lem_132 {σ : Type} : aux_decl_269 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', aux_lem_2979]; rfl

theorem le_of_mvpoly_lem_102 {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) : aux_decl_269 (P ^ n) ≤ aux_decl_269 P ^ n := by
  induction n with
  | zero => simp [mvpoly_eq_lem_132]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_9933 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_finset_lem_14 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_decl_269 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_decl_269 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_lem_132]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (aux_le_lem_9933 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aeval_le_of_mvpoly_lem_9 {σ τ : Type} (G : MvPolynomial σ ℤ) (e M : ℕ) (hG : G.totalDegree ≤ e)
    (hM : 1 ≤ M) (g : σ → MvPolynomial τ ℤ) (hg : ∀ i, aux_decl_269 (g i) ≤ M) :
    aux_decl_269 (aeval g G) ≤ aux_decl_269 G * M ^ e := by
  rw [aeval_def, eval₂_eq]
  refine (sum_le_of_finset_lem_11 _ _).trans ?_
  rw [aux_decl_269, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  refine (aux_le_lem_9933 _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [algebraMap_eq, ← monomial_zero', aux_lem_2979]
  · refine (prod_le_of_mvpoly_finset_lem_14 _ _).trans ?_
    calc ∏ i ∈ d.support, aux_decl_269 (g i ^ d i) ≤ ∏ i ∈ d.support, M ^ d i :=
          Finset.prod_le_prod fun i _ => (le_of_mvpoly_lem_102 _ _).trans (Nat.pow_le_pow_left (hg i) _)
      _ = M ^ (d.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ M ^ e := Nat.pow_le_pow_right hM ((le_totalDegree hd).trans hG)

theorem aux_le_lem_5441 (m : ℕ) : 3 * (m + 1) ^ 2 + 2 * m + 1 ≤ 2 ^ (2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by ring, pow_add]
    nlinarith

theorem mvpoly_eq_zero_lem_16 {σ : Type} (n : ℤ) : ((n : MvPolynomial σ ℤ)).totalDegree = 0 := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, totalDegree_C]

theorem mvpoly_eq_lem_99 {σ : Type} (n : ℤ) : aux_decl_269 (n : MvPolynomial σ ℤ) = n.natAbs := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, ← monomial_zero', aux_lem_2979]

theorem mvpoly_eq_lem_87 {σ : Type} (i : σ) : aux_decl_269 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, aux_lem_2979]; rfl

theorem mvpoly_le_lem_168 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (aux_sym_378 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).totalDegree ≤ 1 := by
  unfold aux_sym_378
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [mul_one, mvpoly_eq_zero_lem_16]; omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [mvpoly_eq_zero_lem_16, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [mvpoly_eq_zero_lem_16, totalDegree_X]

theorem mvpoly_le_lem_58 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    aux_decl_269 (aux_sym_378 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i) ≤
      (c i 0).natAbs + (c i 1).natAbs + (c i 2).natAbs := by
  unfold aux_sym_378
  refine (le_of_mvpoly_lem_88 _ _).trans (Nat.add_le_add ((le_of_mvpoly_lem_88 _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · rw [mul_one, mvpoly_eq_lem_99]
  · refine (aux_le_lem_9933 _ _).trans ?_
    rw [mvpoly_eq_lem_99, mvpoly_eq_lem_87, mul_one]
  · refine (aux_le_lem_9933 _ _).trans ?_
    rw [mvpoly_eq_lem_99, mvpoly_eq_lem_87, mul_one]

theorem aux_le_lem_895 (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 4)
    (j : Fin 3) :
    |aux_sym_3851 al x0 x1 i j| ≤ al + x0 + x1 + 1 := by
  fin_cases i <;> fin_cases j <;> simp [aux_sym_3851]
  all_goals first
    | linarith
    | (rw [abs_le]; constructor <;> linarith)

theorem mvpoly_le_lem_173 (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 3) :
    ((aux_decl_269 (aux_sym_378 (aux_sym_3851 al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) : ℕ) : ℤ) ≤
      al + x0 + x1 + 1 := by
  refine (Nat.cast_le.mpr (mvpoly_le_lem_58 _ _)).trans ?_
  push_cast
  fin_cases i <;> simp [aux_sym_3851, abs_of_nonneg ha, abs_of_nonneg h0, abs_of_nonneg h1] <;> linarith

theorem size (m e : ℕ) (G : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e) (hem : e ≤ m)
    (hG : aux_decl_269 G ≤ 2 ^ (m * (m + 3))) (al x0 x1 : ℤ) (aux_sym_8854 : 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2)
    (hx : 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e) :
    aux_sym_388 ((m + 3) ^ 3) (mvpolyAevalDef_51 G al x0 x1) ∧
      ∀ i j, (aux_sym_3851 al x0 x1 i j).natAbs ≤ 2 ^ ((m + 3) ^ 3) := by
  obtain ⟨ha0, aux_sym_4153⟩ := aux_sym_8854
  obtain ⟨h0, h_step_19109, h1, h_step_17385⟩ := hx
  set M : ℕ := 3 * (m + 1) ^ 2 + 2 * m + 1 with h_step_20107
  have hsum : al + x0 + x1 + 1 ≤ (M : ℤ) := by
    have h_step_7172 : (e : ℤ) ≤ m := by exact_mod_cast hem
    have hsq : ((e : ℤ) + 1) ^ 2 ≤ ((m : ℤ) + 1) ^ 2 := by nlinarith
    simp only [h_step_20107]
    push_cast
    linarith
  have hM2 : M ≤ 2 ^ (2 * m + 3) := aux_le_lem_5441 m
  have hmono : 2 * m + 3 ≤ (m + 3) ^ 3 := by nlinarith
  have hM3 : M ≤ 2 ^ ((m + 3) ^ 3) := hM2.trans (Nat.pow_le_pow_right (by norm_num) hmono)
  have aux_sym_7077 : ∀ i j, (aux_sym_3851 al x0 x1 i j).natAbs ≤ M := fun i j => by
    have := (aux_le_lem_895 al x0 x1 ha0 h0 h1 i j).trans hsum
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have h_step_53182 : G.totalDegree ≤ e := by
    by_cases h_step_41509 : G = 0
    · simp [h_step_41509]
    · rw [he.totalDegree h_step_41509]
  have aux_sym_8921 : (mvpolyAevalDef_51 G al x0 x1).totalDegree ≤ e :=
    (mvpoly_aeval_le_lem_16 G _ fun i => mvpoly_le_lem_168 _ _).trans h_step_53182
  refine ⟨⟨aux_sym_8921.trans (hem.trans (by nlinarith)), ?_⟩, fun i j => (aux_sym_7077 i j).trans hM3⟩
  change aux_decl_269 (mvpolyAevalDef_51 G al x0 x1) ≤ _
  have aux_sym_10077 : ∀ i : Fin 3,
      aux_decl_269 (aux_sym_378 (aux_sym_3851 al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) ≤ M :=
    fun i => by exact_mod_cast (mvpoly_le_lem_173 al x0 x1 ha0 h0 h1 i).trans hsum
  refine (aeval_le_of_mvpoly_lem_9 G e M h_step_53182 (by omega) _ aux_sym_10077).trans ?_
  calc aux_decl_269 G * M ^ e ≤ 2 ^ (m * (m + 3)) * (2 ^ (2 * m + 3)) ^ m :=
        Nat.mul_le_mul hG ((Nat.pow_le_pow_right (by omega) hem).trans (Nat.pow_le_pow_left hM2 m))
    _ = 2 ^ (m * (m + 3) + (2 * m + 3) * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((m + 3) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def mvpolyPolyAlgHomDef_13 (σ R : Type) [CommRing R] :
    MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

theorem poly_eq_lem_25 {σ R : Type} [CommRing R] (u : σ →₀ ℕ) (a : R) :
    mvpolyPolyAlgHomDef_13 σ R (monomial u a) = Polynomial.monomial u.degree (monomial u a) := by
  rw [mvpolyPolyAlgHomDef_13, aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod_mul, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_mul, map_prod]
  simp only [map_pow]
  rw [Finsupp.degree_apply]
  ring

theorem coeff_eq_of_mvpoly_lem_47 {σ R : Type} [CommRing R] (F : MvPolynomial σ R) (m : ℕ) :
    (mvpolyPolyAlgHomDef_13 σ R F).coeff m = homogeneousComponent m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [poly_eq_lem_25, Polynomial.coeff_monomial]
    ext d
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases hud : u = d
    · subst hud
      by_cases h : u.degree = m <;> simp [h]
    · by_cases h : u.degree = m <;> simp [h, hud, coeff_monomial]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem exists_of_mvpoly_lem {σ R : Type} [CommRing R] [IsDomain R] {P H : MvPolynomial σ R}
    {n : ℕ} (hH : H ≠ 0) (hn : H.IsHomogeneous n) (hP : P ∣ H) : ∃ d, P.IsHomogeneous d := by
  obtain ⟨Q, rfl⟩ := hP
  have hfg : mvpolyPolyAlgHomDef_13 σ R P * mvpolyPolyAlgHomDef_13 σ R Q =
      Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    ext m : 1
    rw [coeff_eq_of_mvpoly_lem_47, Polynomial.coeff_monomial, homogeneousComponent_of_mem hn]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hf : mvpolyPolyAlgHomDef_13 σ R P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have hg : mvpolyPolyAlgHomDef_13 σ R Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have h1 := Polynomial.natDegree_mul hf hg
  rw [hfg, Polynomial.natDegree_monomial_eq _ hH] at h1
  have h2 := Polynomial.natTrailingDegree_mul hf hg
  rw [hfg, Polynomial.natTrailingDegree_monomial hH] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (mvpolyPolyAlgHomDef_13 σ R P)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (mvpolyPolyAlgHomDef_13 σ R Q)
  refine ⟨(mvpolyPolyAlgHomDef_13 σ R P).natDegree, fun u hu => ?_⟩
  have hc : (homogeneousComponent u.degree P).coeff u ≠ 0 := by
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact hu
  rw [← coeff_eq_of_mvpoly_lem_47] at hc
  rw [show (Finsupp.weight 1) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact hc (by
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := mvpolyPolyAlgHomDef_13 σ R P)
        (by omega)]
      simp)
  · exact hc (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp)

theorem eval_eq_of_mvpoly_lem_7 {σ : Type} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (v i : ℚ)) (map (Int.castRingHom ℚ) P) = (eval v P : ℚ) := by
  rw [eval_map, eval, coe_eval₂Hom]
  have := eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) v P
  simp only [eq_intCast, RingHom.comp_id] at this
  exact this.symm

theorem mvpoly_eq_of_coeff_lem_4 {σ : Type} (P : MvPolynomial σ ℚ) (hP : ∀ a, ∃ z : ℤ, P.coeff a = z) :
    ∃ G : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) G = P := by
  have : P ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    obtain ⟨z, hz⟩ := hP a
    exact ⟨z, by simp [hz]⟩
  exact this

theorem mvpoly_coeff_eq_zero_lem {K : Type} [Field K] [CharZero K] (k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (aux_sym_6589 : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ k ∧ aeval v G = 0 ∧
      (∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p) ∧
      map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H := by
  classical
  have hinj : Function.Injective (map (σ := Fin 3) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int _)
  set aux_sym_7169 := map (Int.castRingHom ℚ) H with h_step_16007
  have h_step_48597 : aux_sym_7169 ≠ 0 := fun h => hH (hinj (by rw [← h_step_16007, h, map_zero]))
  have h_step_44063 : aux_sym_7169.IsHomogeneous k := hk.map _
  have h_step_508 : aeval v aux_sym_7169 = 0 := by
    rw [h_step_16007, aeval_eq_of_mvpoly_lem_103, aux_sym_6589]
  obtain ⟨F, h_step_35926, h_step_33782⟩ : ∃ F ∈ UniqueFactorizationMonoid.factors aux_sym_7169, aeval v F = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h_step_48597
    have h := congrArg (aeval v) hu
    rw [map_mul, h_step_508, map_multiset_prod] at h
    have hu0 : aeval v (u : MvPolynomial (Fin 3) ℚ) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
    have h' := (mul_eq_zero.mp h).resolve_right hu0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h'
    obtain ⟨F, hF, hF0⟩ := h'
    exact ⟨F, hF, hF0⟩
  have h_step_48329 := UniqueFactorizationMonoid.irreducible_of_factor F h_step_35926
  have h_step_30938 := UniqueFactorizationMonoid.dvd_of_mem_factors h_step_35926
  have hF0 : F ≠ 0 := h_step_48329.ne_zero
  obtain ⟨e, h_step_46593⟩ := exists_of_mvpoly_lem h_step_48597 h_step_44063 h_step_30938
  have h_step_44514 : e ≤ k := by
    obtain ⟨Q, hQ⟩ := h_step_30938
    have h_step_17208 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact h_step_48597 hQ
    have := totalDegree_mul_of_isDomain hF0 h_step_17208
    rw [← hQ, h_step_44063.totalDegree h_step_48597, h_step_46593.totalDegree hF0] at this
    omega
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have htd : F.totalDegree = 0 := by rw [h_step_46593.totalDegree hF0, he0]
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    rw [htd, aeval_C] at h_step_33782
    have hc0 : F.coeff 0 = 0 := (algebraMap ℚ K).injective (h_step_33782.trans (map_zero _).symm)
    rw [hc0, C_0] at htd
    exact hF0 htd
  set D : ℕ := ∏ a ∈ F.support, (F.coeff a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (F.coeff a).den_nz
  obtain ⟨aux_sym_4746, h_step_41509⟩ := mvpoly_eq_of_coeff_lem_4 (C (D : ℚ) * F) (fun a => by
    rw [coeff_C_mul]
    by_cases haF : a ∈ F.support
    · obtain ⟨t, ht⟩ : (F.coeff a).den ∣ D := Finset.dvd_prod_of_mem _ haF
      refine ⟨(F.coeff a).num * t, ?_⟩
      rw [ht]
      push_cast
      rw [← Rat.mul_den_eq_num (F.coeff a)]
      ring
    · rw [notMem_support_iff.mp haF, mul_zero]
      exact ⟨0, by simp⟩)
  have h_step_25187 : aux_sym_4746 ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_step_41509
    exact mul_ne_zero ((isUnit_iff_ne_zero.mpr hD0).map C).ne_zero hF0 h_step_41509.symm
  set g : ℤ := aux_sym_4746.support.gcd aux_sym_4746.coeff with h_step_45057
  have hg : ∀ a, g ∣ aux_sym_4746.coeff a := by
    intro a
    by_cases ha : a ∈ aux_sym_4746.support
    · exact Finset.gcd_dvd ha
    · rw [notMem_support_iff.mp ha]
      exact dvd_zero _
  have hg0 : g ≠ 0 := by
    rw [h_step_45057, Ne, Finset.gcd_eq_zero_iff]
    intro h
    apply h_step_25187
    ext a
    by_cases ha : a ∈ aux_sym_4746.support
    · simpa using h a ha
    · simpa using notMem_support_iff.mp ha
  obtain ⟨G, hG⟩ := mvpoly_eq_of_coeff_lem_4 (C ((g : ℚ)⁻¹) * map (Int.castRingHom ℚ) aux_sym_4746) (fun a => by
    obtain ⟨t, ht⟩ := hg a
    refine ⟨t, ?_⟩
    rw [coeff_C_mul, coeff_map, ht]
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    simp only [eq_intCast, Int.cast_mul]
    field_simp)
  have h_step_32086 : ∀ a, aux_sym_4746.coeff a = g * G.coeff a := by
    intro a
    have h := congrArg (fun P => P.coeff a) hG
    simp only [coeff_map, coeff_C_mul, eq_intCast] at h
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    have h2 : ((aux_sym_4746.coeff a : ℤ) : ℚ) = (g * G.coeff a : ℤ) := by
      push_cast
      rw [h]
      field_simp
    exact_mod_cast h2
  set c : ℚ := (g : ℚ)⁻¹ * D with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (by exact_mod_cast hg0)) hD0
  have h_step_52251 : map (Int.castRingHom ℚ) G = C c * F := by
    rw [hG, h_step_41509, ← mul_assoc, ← C_mul]
  have h_step_44638 : IsUnit (C c : MvPolynomial (Fin 3) ℚ) := (isUnit_iff_ne_zero.mpr hc0).map C
  refine ⟨G, e, ?_, ?_, he1, h_step_44514, ?_, ?_, ?_⟩
  · rw [h_step_52251, irreducible_isUnit_mul h_step_44638]
    exact h_step_48329
  · apply IsHomogeneous.of_map (RingHom.injective_int (Int.castRingHom ℚ))
    rw [h_step_52251]
    exact h_step_46593.C_mul c
  · rw [← aeval_eq_of_mvpoly_lem_103, h_step_52251, map_mul, h_step_33782, mul_zero]
  · intro p hp
    have hpg : p * g ∣ g := by
      rw [h_step_45057]
      refine Finset.dvd_gcd fun a _ => ?_
      rw [h_step_32086 a, mul_comm p g]
      exact mul_dvd_mul_left g (hp a)
    have : p ∣ 1 := by
      rw [← mul_dvd_mul_iff_right hg0, one_mul]
      exact hpg
    exact isUnit_of_dvd_one this
  · rw [h_step_52251]
    exact h_step_44638.mul_left_dvd.mpr h_step_30938

theorem complex_norm_eq_of_poly_lem_2 (p : Polynomial ℤ) (i : ℕ) :
    ((p.coeff i).natAbs : ℝ) = ‖(p.map (Int.castRingHom ℂ)).coeff i‖ := by
  rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem complex_coeff_le_of_poly_lem_2 (h : Polynomial ℤ) :
    (h.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∑ i ∈ h.support, ((h.coeff i).natAbs : ℝ) := by
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans_eq ?_
  rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ (RingHom.injective_int _)]
  exact Finset.sum_congr rfl fun i _ => (complex_norm_eq_of_poly_lem_2 h i).symm

theorem poly_coeff_le_lem_24 (g h : Polynomial ℤ) (hg : g.IsPrimitive) (hh : h ≠ 0)
    (hd : g.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ)) :
    ∑ i ∈ g.support, (g.coeff i).natAbs ≤
      2 ^ h.natDegree * ∑ i ∈ h.support, (h.coeff i).natAbs := by
  have hd' : g.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
    simpa [algebraMap_int_eq] using hd
  have hgh : g ∣ h := hg.dvd_of_fraction_map_dvd_fraction_map hd'
  have aux_sym_8921 : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh hh
  obtain ⟨q, rfl⟩ := hgh
  have hq : q ≠ 0 := by rintro rfl; exact hh (by simp)
  set M := ((g * q).map (Int.castRingHom ℂ)).mahlerMeasure with hM
  have aux_sym_7333 : 0 ≤ M := Polynomial.mahlerMeasure_nonneg _
  have h_step_53182 : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have h_step_36023 : ∀ i, ((g.coeff i).natAbs : ℝ) ≤ (g.natDegree.choose i : ℝ) * M := by
    intro i
    rw [complex_norm_eq_of_poly_lem_2, ← h_step_53182, hM, Polynomial.map_mul]
    exact Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i _ _
      (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  have key : (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ)) ≤
      (2 : ℝ) ^ (g * q).natDegree * ∑ i ∈ (g * q).support, (((g * q).coeff i).natAbs : ℝ) := by
    calc (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ))
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ((g.coeff i).natAbs : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.natDegree.choose i : ℝ) * M :=
          Finset.sum_le_sum fun i _ => h_step_36023 i
      _ = (2 : ℝ) ^ g.natDegree * M := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose g.natDegree
      _ ≤ (2 : ℝ) ^ (g * q).natDegree * M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) aux_sym_8921) aux_sym_7333
      _ ≤ _ := mul_le_mul_of_nonneg_left (complex_coeff_le_of_poly_lem_2 _) (by positivity)
  exact_mod_cast key

theorem poly_coeff_mem_of_mvpoly_lem_5 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P =
      ∑ a ∈ P.support, Polynomial.monomial (a 1 + (m + 1) * a 2) (P.coeff a) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  change algebraMap ℤ (Polynomial ℤ) (P.coeff a) *
    (1 ^ a 0 * Polynomial.X ^ a 1 * (Polynomial.X ^ (m + 1)) ^ a 2) = _
  rw [one_pow, one_mul, ← pow_mul, pow_add, Polynomial.algebraMap_eq]

theorem eq_of_mvpoly_lem_268 (P : MvPolynomial (Fin 3) ℤ) (d : ℕ) (hP : P.IsHomogeneous d)
    (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) : a 0 + a 1 + a 2 = d := by
  have h := hP (MvPolynomial.mem_support_iff.mp ha)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h

theorem aux_eq_lem_6989 (m d : ℕ) (hdm : d ≤ m) (a b : Fin 3 →₀ ℕ) (ha : a 0 + a 1 + a 2 = d)
    (hb : b 0 + b 1 + b 2 = d) (h : a 1 + (m + 1) * a 2 = b 1 + (m + 1) * b 2) : a = b := by
  have h2 : a 2 = b 2 := by
    have h' := congrArg (· / (m + 1)) h
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h'
    simpa using h'
  rw [h2] at h
  have h1 : a 1 = b 1 := Nat.add_right_cancel h
  ext i
  fin_cases i
  · show a 0 = b 0
    omega
  · exact h1
  · exact h2

theorem poly_coeff_eq_of_mvpoly_lem_4 (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) :
    (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff
      (a 1 + (m + 1) * a 2) = P.coeff a := by
  rw [poly_coeff_mem_of_mvpoly_lem_5, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [if_neg]
    intro h
    exact hba (aux_eq_lem_6989 m d hdm b a (eq_of_mvpoly_lem_268 P d hP b hb)
      (eq_of_mvpoly_lem_268 P d hP a ha) h)
  · intro h
    exact absurd ha h

theorem poly_coeff_mem_of_mvpoly_lem_6 (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) :
    ∑ i ∈ (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support,
      ((aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff i).natAbs =
      aux_decl_269 P := by
  set f : (Fin 3 →₀ ℕ) → ℕ := fun a => a 1 + (m + 1) * a 2 with hf
  have hsub : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support ⊆
      P.support.image f := by
    intro i hi
    by_contra hni
    apply (Polynomial.mem_support_iff.mp hi)
    rw [poly_coeff_mem_of_mvpoly_lem_5, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    intro h
    exact hni (Finset.mem_image.mpr ⟨b, hb, h⟩)
  rw [Finset.sum_subset hsub fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi]; rfl]
  rw [Finset.sum_image fun a ha b hb h => aux_eq_lem_6989 m d hdm a b (eq_of_mvpoly_lem_268 P d hP a ha)
    (eq_of_mvpoly_lem_268 P d hP b hb) h]
  unfold aux_decl_269
  exact Finset.sum_congr rfl fun a ha => by rw [poly_coeff_eq_of_mvpoly_lem_4 m d hdm P hP a ha]

theorem poly_aeval_of_mvpoly_lem_15 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℚ), Polynomial.X, Polynomial.X ^ (m + 1)]
        (map (Int.castRingHom ℚ) P) =
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).map
        (Int.castRingHom ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, Polynomial.map_mul]
    fin_cases i <;> simp


theorem le_of_mvpoly_coeff_lem_8 (m e k : ℕ) (G H : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e)
    (hk : H.IsHomogeneous k) (aux_sym_9143 : k ≤ m) (hH : H ≠ 0)
    (hG : ∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p)
    (hd : map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H) :
    aux_decl_269 G ≤ 2 ^ (m * (m + 1)) * aux_decl_269 H := by
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    have h2 := hG 2 (by simp)
    simp [Int.isUnit_iff] at h2
  have hinj : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial (Fin 3) ℤ → _) :=
    map_injective _ Int.cast_injective
  have h_step_43070 : map (Int.castRingHom ℚ) G ≠ 0 := fun h => h_step_41509 (hinj (by rw [h, map_zero]))
  have h_step_39551 : map (Int.castRingHom ℚ) H ≠ 0 := fun h => hH (hinj (by rw [h, map_zero]))
  have h_step_44514 : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hd
    have h_step_17208 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact h_step_39551 hQ
    have h := congrArg totalDegree hQ
    rw [totalDegree_mul_of_isDomain h_step_43070 h_step_17208, (hk.map _).totalDegree h_step_39551,
      (he.map _).totalDegree h_step_43070] at h
    omega
  have hem : e ≤ m := h_step_44514.trans aux_sym_9143
  have hprim :
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    refine hG r fun a => ?_
    by_cases ha : a ∈ G.support
    · rw [← poly_coeff_eq_of_mvpoly_lem_4 m e hem G he a ha]
      exact hr _
    · rw [MvPolynomial.mem_support_iff, not_not] at ha
      rw [ha]
      exact dvd_zero r
  have h_step_8519 : aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H ≠ 0 := by
    obtain ⟨a, ha0⟩ := ne_zero_iff.mp hH
    have ha : a ∈ H.support := MvPolynomial.mem_support_iff.mpr ha0
    intro h0
    have h := poly_coeff_eq_of_mvpoly_lem_4 m k aux_sym_9143 H hk a ha
    rw [h0, Polynomial.coeff_zero] at h
    exact ha0 h.symm
  have hdvd : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).map
      (Int.castRingHom ℚ) ∣
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).map
        (Int.castRingHom ℚ) := by
    rw [← poly_aeval_of_mvpoly_lem_15, ← poly_aeval_of_mvpoly_lem_15]
    exact map_dvd _ hd
  have aux_sym_8921 : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).natDegree ≤
      m * (m + 1) := by
    rw [poly_coeff_mem_of_mvpoly_lem_5]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have h := eq_of_mvpoly_lem_268 H k hk a ha
    nlinarith
  have hB := poly_coeff_le_lem_24 _ _ hprim h_step_8519 hdvd
  rw [poly_coeff_mem_of_mvpoly_lem_6 m e hem G he, poly_coeff_mem_of_mvpoly_lem_6 m k aux_sym_9143 H hk] at hB
  exact hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) aux_sym_8921))

theorem aux_sym_37 {K : Type} [Field K] [CharZero K] (m k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hb : aux_sym_388 m H)
    (aux_sym_6589 : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ m ∧ aeval v G = 0 ∧ aux_decl_269 G ≤ 2 ^ (m * (m + 3)) := by
  obtain ⟨G, e, hirr, he, he1, h_step_44514, h_step_6200, hprim, hdvd⟩ := mvpoly_coeff_eq_zero_lem k H v hH hk aux_sym_6589
  have aux_sym_9143 : k ≤ m := by
    have h := hb.1
    rwa [hk.totalDegree hH] at h
  refine ⟨G, e, hirr, he, he1, h_step_44514.trans aux_sym_9143, h_step_6200, ?_⟩
  have h1 := le_of_mvpoly_coeff_lem_8 m e k G H he hk aux_sym_9143 hH hprim hdvd
  have h2 : aux_decl_269 H ≤ 2 ^ m := hb.2
  calc aux_decl_269 G ≤ 2 ^ (m * (m + 1)) * aux_decl_269 H := h1
    _ ≤ 2 ^ (m * (m + 1)) * 2 ^ m := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (m * (m + 1) + m) := by rw [pow_add]
    _ ≤ 2 ^ (m * (m + 3)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def finsuppDef_29 (d : ℕ) (a : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - (a 0 + a 1), a 0, a 1]

theorem aux_eq_lem_9718 (d : ℕ) (a : Fin 2 →₀ ℕ) (h : a 0 + a 1 ≤ d) :
    (finsuppDef_29 d a).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [finsuppDef_29, Finsupp.coe_equivFunOnFinite_symm]
  simp
  omega

theorem mvpoly_aeval_lem_77 (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℚ) :
    (aeval ![1, X 0, X 1] (monomial (finsuppDef_29 d a) c) : MvPolynomial (Fin 2) ℚ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [finsuppDef_29, algebraMap_eq]

theorem mvpoly_aeval_eq_lem_53 (P : MvPolynomial (Fin 2) ℚ) :
    ∃ Q : MvPolynomial (Fin 3) ℚ, Q.IsHomogeneous P.totalDegree ∧
      (aeval ![1, X 0, X 1] Q : MvPolynomial (Fin 2) ℚ) = P := by
  refine ⟨∑ a ∈ P.support, monomial (finsuppDef_29 P.totalDegree a) (P.coeff a), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
    refine aux_eq_lem_9718 _ _ ?_
    have h := le_totalDegree ha
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  · rw [map_sum]
    simp_rw [mvpoly_aeval_lem_77]
    exact (as_sum P).symm

theorem mvpoly_poly_lem_15 (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      Polynomial.eval 1 (finSuccEquiv ℚ 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · rw [finSuccEquiv_X_succ]
      simp only [Polynomial.eval_C, Matrix.cons_val_succ]
      congr 1
      fin_cases j <;> rfl

theorem poly_le_of_mvpoly_lem_3 (P : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e) :
    (finSuccEquiv ℚ 2 P).natDegree ≤ e := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree P 0).trans hP.totalDegree_le

theorem mvpoly_poly_mem_lem_16 (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      ∑ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
        (finSuccEquiv ℚ 2 P).coeff i := by
  rw [mvpoly_poly_lem_15, Polynomial.eval_eq_sum_range]
  simp

theorem mvpoly_coeff_lem_9 (P : MvPolynomial (Fin 3) ℚ) (e k : ℕ) (hP : P.IsHomogeneous e)
    (hk : k ≤ e) :
    homogeneousComponent (e - k) (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      (finSuccEquiv ℚ 2 P).coeff k := by
  have hn := poly_le_of_mvpoly_lem_3 P e hP
  rw [mvpoly_poly_mem_lem_16, map_sum]
  have h : ∀ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
      homogeneousComponent (e - k) ((finSuccEquiv ℚ 2 P).coeff i) =
        if k = i then (finSuccEquiv ℚ 2 P).coeff i else 0 := by
    intro i hi
    have hi' : i ≤ e := by rw [Finset.mem_range] at hi; omega
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hP.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)))]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki, show e - k ≠ e - i by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hk'
  · rfl
  · rw [Finset.mem_range, not_lt] at hk'
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem eq_of_mvpoly_aeval_lem_7 (P Q : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e)
    (hQ : Q.IsHomogeneous e)
    (h : (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) = aeval ![1, X 0, X 1] Q) :
    P = Q := by
  apply (finSuccEquiv ℚ 2).injective
  ext1 k
  by_cases hk : k ≤ e
  · rw [← mvpoly_coeff_lem_9 P e k hP hk, ← mvpoly_coeff_lem_9 Q e k hQ hk, h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((poly_le_of_mvpoly_lem_3 P e hP).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((poly_le_of_mvpoly_lem_3 Q e hQ).trans_lt (by omega))]

theorem mvpoly_aeval_eq_lem_95 (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (he : G.IsHomogeneous e)
    (hX : ¬ X 0 ∣ G) :
    (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ).totalDegree = e := by
  apply le_antisymm
  · rw [mvpoly_poly_mem_lem_16]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ e := by
      have := poly_le_of_mvpoly_lem_3 G e he
      rw [Finset.mem_range] at hi
      omega
    exact ((he.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)).totalDegree_le).trans
      (Nat.sub_le e i)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := mvpoly_coeff_lem_9 G e 0 he (Nat.zero_le e)
    rw [Nat.sub_zero, homogeneousComponent_eq_zero _ _ hlt] at h0
    apply hX
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0.symm
    refine ⟨(finSuccEquiv ℚ 2).symm q, ?_⟩
    apply (finSuccEquiv ℚ 2).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hq]

theorem mvpoly_aeval_lem_57 (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hirr : Irreducible G)
    (he : G.IsHomogeneous e) (hX : ¬ X 0 ∣ G) :
    Irreducible (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) := by
  have hD := mvpoly_aeval_eq_lem_95 G e he hX
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    exact hX (dvd_zero _)
  have hD0 : (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h =>
    h_step_41509 (eq_of_mvpoly_aeval_lem_7 G 0 e he (isHomogeneous_zero _ _ _) (by rw [h, map_zero]))
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨r, hr, h_step_21353⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have he0 : e = 0 := by rw [← hD, h_step_21353, totalDegree_C]
    subst he0
    have aux_sym_1388 : G = C r :=
      eq_of_mvpoly_aeval_lem_7 G (C r) 0 he (isHomogeneous_C (σ := Fin 3) r) (by rw [h_step_21353]; simp)
    rw [aux_sym_1388] at hirr
    exact hirr.not_isUnit (hr.map C)
  · have h_step_37854 : A ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, zero_mul])
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, mul_zero])
    obtain ⟨A', hA', h_step_14621⟩ := mvpoly_aeval_eq_lem_53 A
    obtain ⟨B', hB', h_step_25159⟩ := mvpoly_aeval_eq_lem_53 B
    have aux_sym_8200 : (A' * B').IsHomogeneous e := by
      rw [← hD, hAB, totalDegree_mul_of_isDomain h_step_37854 hB0]
      exact hA'.mul hB'
    have hG' : G = A' * B' := eq_of_mvpoly_aeval_lem_7 G (A' * B') e he aux_sym_8200 (by
      rw [map_mul, h_step_14621, h_step_25159]
      exact hAB)
    rcases hirr.isUnit_or_isUnit hG' with h | h
    · left
      rw [← h_step_14621]
      exact h.map _
    · right
      rw [← h_step_25159]
      exact h.map _

theorem mvpoly_aeval_lem_52 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    map (Int.castRingHom ℚ) (mvpolyAevalDef_51 G al x0 x1) =
      aeval ![(1 : MvPolynomial (Fin 2) ℚ), X 0, X 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) := by
  unfold mvpolyAevalDef_51
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X]
    congr 1
    fin_cases i <;> (simp [aux_sym_378, aux_sym_3851]; try ring)

theorem mvpoly_alg_hom_eq_lem_23 (al x0 x1 : ℤ) :
    (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem mvpoly_alg_hom_eq_lem_50 (al x0 x1 : ℤ) :
    (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem mvpoly_lem_206 (al x0 x1 : ℤ) (i : Fin 3) :
    ((![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X ℚ 0).sub (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  · exact (isHomogeneous_X ℚ 1).add (isHomogeneous_C_mul_X _ 2)
  · exact isHomogeneous_X ℚ 2

theorem mvpoly_aeval_lem_21 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    eval ![(0 : ℚ), 0, 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
      ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; push_cast; ring
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X, eval_X]
    push_cast
    congr 1
    fin_cases i <;> simp

theorem of_mvpoly_eval_lem_4 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (al x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (map (Int.castRingHom ℚ) (mvpolyAevalDef_51 G al x0 x1)) := by
  let E := AlgEquiv.ofAlgHom _ _ (mvpoly_alg_hom_eq_lem_23 al x0 x1) (mvpoly_alg_hom_eq_lem_50 al x0 x1)
  have hF : Irreducible (E (map (Int.castRingHom ℚ) G)) := (MulEquiv.irreducible_iff E).mpr hirr
  have h_step_46593 := (he.map (Int.castRingHom ℚ)).aeval _ (mvpoly_lem_206 al x0 x1)
  rw [one_mul] at h_step_46593
  rw [mvpoly_aeval_lem_52]
  refine mvpoly_aeval_lem_57 _ e hF h_step_46593 ?_
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (eval ![(0 : ℚ), 0, 1]) hQ
  change eval ![(0 : ℚ), 0, 1] (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2,
    X 1 + C (x1 : ℚ) * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
    eval ![(0 : ℚ), 0, 1] (X 0 * Q) at h0
  rw [mvpoly_aeval_lem_21, map_mul, eval_X] at h0
  simp at h0
  exact hc h0

theorem lt_of_mvpoly_lem {σ : Type} (Q R : MvPolynomial σ ℤ) (n m : ℕ)
    (hQ : ∀ d ∈ Q.support, d.degree < n) (hR : R.totalDegree ≤ m) :
    ∀ d ∈ (Q * R).support, d.degree < n + m := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul Q R hd)
  have hb' : b.degree ≤ m := le_trans (le_of_eq rfl) ((le_totalDegree hb).trans hR)
  rw [map_add]
  exact Nat.add_lt_add_of_lt_of_le (hQ a ha) hb'

theorem lt_of_mvpoly_lem_9 {σ : Type} (P Q : MvPolynomial σ ℤ) (n : ℕ)
    (hP : ∀ d ∈ P.support, d.degree < n) (hQ : ∀ d ∈ Q.support, d.degree < n) :
    ∀ d ∈ (P + Q).support, d.degree < n := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  exacts [hP d h, hQ d h]

theorem sum_lt_of_mvpoly_finset_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, d.degree < n) :
    ∀ d ∈ (∑ i ∈ s, f i).support, d.degree < n := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf i hi d hd'

theorem sum_prod_lt_of_mvpoly_lem {σ ι : Type} (s : Finset ι) (a b : ι → MvPolynomial σ ℤ)
    (k : ι → ℕ) (hab : ∀ i ∈ s, ∀ d ∈ (a i - b i).support, d.degree < k i)
    (ha : ∀ i ∈ s, (a i).totalDegree ≤ k i) (hb : ∀ i ∈ s, (b i).totalDegree ≤ k i) :
    ∀ d ∈ (∏ i ∈ s, a i - ∏ i ∈ s, b i).support, d.degree < ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hs := Finset.mem_insert_self i s
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have e1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + (∏ j ∈ s, a j - ∏ j ∈ s, b j) * b i := by ring
    rw [e1]
    refine lt_of_mvpoly_lem_9 _ _ _ (lt_of_mvpoly_lem _ _ _ _ (hab i hs) ?_) ?_
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j hj => ha j (hsub j hj))
    · rw [add_comm]
      exact lt_of_mvpoly_lem _ _ _ _ (ih (fun j hj => hab j (hsub j hj))
        (fun j hj => ha j (hsub j hj)) (fun j hj => hb j (hsub j hj))) (hb i hs)

theorem lt_of_mvpoly_lem_8 {σ : Type} (a b : MvPolynomial σ ℤ) (n : ℕ)
    (hab : ∀ d ∈ (a - b).support, d.degree < 1) (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) : ∀ d ∈ (a ^ n - b ^ n).support, d.degree < n := by
  have h := sum_prod_lt_of_mvpoly_lem (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => 1)
    (fun _ _ => hab) (fun _ _ => ha) (fun _ _ => hb)
  simpa using h

theorem aeval_lt_of_mvpoly_lem {σ τ : Type} (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (a b : σ → MvPolynomial τ ℤ)
    (hab : ∀ i, ∀ d ∈ (a i - b i).support, d.degree < 1)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1) :
    ∀ d ∈ (aeval a G - aeval b G).support, d.degree < e := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine sum_lt_of_mvpoly_finset_lem_2 _ _ _ fun c hc => ?_
  rw [← mul_sub, mul_comm]
  have hce : c.degree = e := (he.degree_eq_sum_deg_support hc).symm
  have aux_sym_5406 : ∀ (p : MvPolynomial τ ℤ) (n : ℕ), p.totalDegree ≤ 1 → (p ^ n).totalDegree ≤ n :=
    fun p n hp => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n hp)
  have h := lt_of_mvpoly_lem _ (algebraMap ℤ (MvPolynomial τ ℤ) (G.coeff c)) _ 0
    (sum_prod_lt_of_mvpoly_lem c.support (fun i => a i ^ c i) (fun i => b i ^ c i) (fun i => c i)
      (fun i _ => lt_of_mvpoly_lem_8 _ _ _ (hab i) (ha i) (hb i))
      (fun i _ => aux_sym_5406 _ _ (ha i)) (fun i _ => aux_sym_5406 _ _ (hb i)))
    (by rw [algebraMap_eq, totalDegree_C])
  rw [add_zero, ← Finsupp.degree_apply, hce] at h
  exact h

theorem mvpoly_lem_36 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (aux_sym_378 c 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).IsHomogeneous 1 := by
  unfold aux_sym_378
  rw [mul_zero, zero_add, ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 1),
    ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 2)]
  exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem mvpoly_lt_lem_13 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    ∀ d ∈ (aux_sym_378 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i -
      aux_sym_378 c 0 (X 0) (X 1) i).support, d.degree < 1 := by
  have h : aux_sym_378 c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i - aux_sym_378 c 0 (X 0) (X 1) i =
      C (c i 0) := by
    unfold aux_sym_378
    rw [eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ)]
    ring
  rw [h]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; simp
  · exact absurd rfl hd

theorem aeval_eq_of_mvpoly_lem_139 {σ τ S : Type} [CommSemiring S] [Algebra ℤ S] (f : τ → S)
    (g : σ → MvPolynomial τ ℤ) (φ : MvPolynomial σ ℤ) :
    aeval f (aeval g φ) = aeval (fun i => aeval f (g i)) φ := by
  rw [aeval_eq_bind₁ g, aeval_bind₁]

theorem finsupp_eq_lem_11 (e : ℕ) (d : Fin 2 →₀ ℕ) (hd : d.degree = e)
    (h : d 0 = 0 ∨ d 1 = e) : d = Finsupp.single 1 e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  ext i
  fin_cases i <;> simp <;> omega

theorem poly_coeff_le_of_mvpoly_lem_2 (L : MvPolynomial (Fin 2) ℤ) (e : ℕ) (hL : L.IsHomogeneous e) :
    (aeval ![1, Polynomial.X] L : Polynomial ℚ).natDegree ≤ e ∧
      (aeval ![1, Polynomial.X] L : Polynomial ℚ).coeff e = ((eval ![0, 1] L : ℤ) : ℚ) := by
  classical
  have hsum : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      ∑ d ∈ L.support, Polynomial.C ((L.coeff d : ℤ) : ℚ) * Polynomial.X ^ d 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two]
  have aux_sym_8921 : ∀ d ∈ L.support, d.degree = e := fun d hd =>
    (hL.degree_eq_sum_deg_support hd).symm
  have aux_sym_398 : eval ![0, 1] L = L.coeff (Finsupp.single 1 e) := by
    rw [eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp [Fin.prod_univ_two]
    · intro b hb aux_sym_8036
      have h0 : b 0 ≠ 0 := fun h0 => aux_sym_8036 (finsupp_eq_lem_11 e b (aux_sym_8921 b hb) (Or.inl h0))
      simp [Fin.prod_univ_two, zero_pow h0]
    · intro hn
      rw [notMem_support_iff.mp hn, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finsupp.le_degree 1 d
    rwa [aux_sym_8921 d hd] at this
  · rw [hsum, Polynomial.finsetSum_coeff, aux_sym_398]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp
    · intro b hb aux_sym_8036
      split_ifs with h
      · exact absurd (finsupp_eq_lem_11 e b (aux_sym_8921 b hb) (Or.inr h.symm)) aux_sym_8036
      · rfl
    · intro hn
      simp [notMem_support_iff.mp hn]


theorem mvpoly_poly_eq_of_eval_lem (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e) (al x0 x1 : ℤ)
    (hc : eval ![x0, x1, 1] G ≠ 0) :
    (mvpolyAevalDef_51 G al x0 x1).totalDegree = e ∧
      top (mvpolyAevalDef_51 G al x0 x1) = aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G ∧
      (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ).natDegree =
        e := by
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨L, h_step_47527⟩ : ∃ L, L = aeval (fun j : Fin 3 =>
      aux_sym_378 (aux_sym_3851 al x0 x1) 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc) G := ⟨_, rfl⟩
  have h_step_56133 : L.IsHomogeneous e := by
    rw [h_step_47527]
    simpa using he.aeval _ (fun j => mvpoly_lem_36 (aux_sym_3851 al x0 x1) j.castSucc)
  have aux_sym_8976 : ∀ d ∈ (mvpolyAevalDef_51 G al x0 x1 - L).support, d.degree < e := by
    rw [h_step_47527]
    exact aeval_lt_of_mvpoly_lem G e he _ _ (fun i => mvpoly_lt_lem_13 _ _)
      (fun i => mvpoly_le_lem_168 _ _) (fun i => (mvpoly_lem_36 _ _).totalDegree_le)
  have hcomp : homogeneousComponent e (mvpolyAevalDef_51 G al x0 x1) = L := by
    have h : mvpolyAevalDef_51 G al x0 x1 = L + (mvpolyAevalDef_51 G al x0 x1 - L) := by ring
    rw [h, map_add, homogeneousComponent_eq_self h_step_56133,
      homogeneousComponent_eq_zero' e _ fun d hd => (aux_sym_8976 d hd).ne, add_zero]
  have aux_sym_1515 : eval ![0, 1] L = eval ![x0, x1, 1] G := by
    have hk : ∀ {σ : Type} (f : σ → ℤ) (p : MvPolynomial σ ℤ), eval f p = aeval f p :=
      fun f p => by rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [hk, hk, h_step_47527, aeval_eq_of_mvpoly_lem_139]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [aux_sym_378, aux_sym_3851]
  have h_step_14704 : L ≠ 0 := by
    rintro rfl
    rw [map_zero] at aux_sym_1515
    exact hc aux_sym_1515.symm
  have h_step_25190 : (mvpolyAevalDef_51 G al x0 x1).totalDegree = e := by
    refine le_antisymm ?_ ?_
    · exact (mvpoly_aeval_le_lem_16 G _ fun i => mvpoly_le_lem_168 _ _).trans
        (he.totalDegree h_step_41509).le
    · by_contra h
      have h0 := homogeneousComponent_eq_zero e _ (not_le.mp h)
      rw [hcomp] at h0
      exact h_step_14704 h0
  have hT : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
    rw [h_step_47527, aeval_eq_of_mvpoly_lem_139]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [aux_sym_378, aux_sym_3851] <;> ring
  refine ⟨h_step_25190, ?_, ?_⟩
  · unfold top
    rw [h_step_25190, hcomp, hT]
  · rw [← hT]
    have h := poly_coeff_le_of_mvpoly_lem_2 L e h_step_56133
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h.1 ?_
    rw [h.2, aux_sym_1515]
    exact_mod_cast hc

theorem poly_coeff_le_lem_12 {R : Type} [CommRing R] (c d : R) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).natDegree ≤ 1 ∧
      (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).coeff 1 = d := by
  constructor
  · rw [add_comm]; exact Polynomial.natDegree_linear_le
  · simp [Polynomial.coeff_C]

theorem poly_coeff_le_lem_66 {R : Type} [CommRing R] (c d : Fin 3 → R) (m : Fin 3 →₀ ℕ) :
    (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree ≤
        m 0 + m 1 + m 2 ∧
      (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff
        (m 0 + m 1 + m 2) = ∏ i, d i ^ m i := by
  have hd : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree
      ≤ m i := fun i =>
    (Polynomial.natDegree_pow_le_of_le (m i) (poly_coeff_le_lem_12 (c i) (d i)).1).trans (by simp)
  have hc : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff (m i)
      = d i ^ m i := fun i => by
    have h := Polynomial.coeff_pow_of_natDegree_le (m := m i) (poly_coeff_le_lem_12 (c i) (d i)).1
    rwa [mul_one, (poly_coeff_le_lem_12 (c i) (d i)).2] at h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have aux_sym_3145 := Polynomial.natDegree_mul_le.trans (add_le_add (hd 0) (hd 1))
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add aux_sym_3145 (hd 2)), ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le aux_sym_3145 (hd 2),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (hd 0) (hd 1), hc, hc, hc]

theorem poly_coeff_le_lem_53 (p q : Polynomial (Polynomial ℚ)) (n k : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ k) :
    ∀ i, ((p * q).coeff i).natDegree ≤ n + k := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    Polynomial.natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem poly_coeff_le_lem_26 (p : Polynomial (Polynomial ℚ)) (n : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ k i, ((p ^ k).coeff i).natDegree ≤ k * n := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, zero_mul, Nat.le_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro i
    rw [pow_succ]
    exact (poly_coeff_le_lem_53 _ _ _ _ ih hp i).trans (Nat.succ_mul k n).ge

theorem poly_coeff_le_lem_49 (c d : Polynomial ℚ) (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) :
    ∀ i, ((Polynomial.C c + Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
  intro i
  have h1 : ((Polynomial.C c).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]
  have h2 : ((Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C_mul_X]; split_ifs <;> simp [hd]
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

theorem poly_coeff_le_lem_69 (c d : Fin 3 → Polynomial ℚ) (hc : ∀ j, (c j).natDegree ≤ 1)
    (hd : ∀ j, (d j).natDegree ≤ 1) (m : Fin 3 →₀ ℕ) (i : ℕ) :
    ((∏ j, (Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) ^ m j).coeff i).natDegree
      ≤ m 0 + m 1 + m 2 := by
  have h := fun j => poly_coeff_le_lem_26 _ 1 (poly_coeff_le_lem_49 (c j) (d j) (hc j) (hd j)) (m j)
  rw [Fin.prod_univ_three]
  simpa using poly_coeff_le_lem_53 _ _ _ _ (poly_coeff_le_lem_53 _ _ _ _ (h 0) (h 1)) (h 2) i

theorem poly_coeff_le_of_mvpoly_lem_12 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (c d : Fin 3 → Polynomial ℚ) :
    (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).natDegree ≤ e ∧
      (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).coeff e = aeval d G ∧
      ((∀ j, (c j).natDegree ≤ 1) → (∀ j, (d j).natDegree ≤ 1) →
        ∀ i, ((aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
          Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) := by
  have hsum : ∀ m ∈ G.support, m 0 + m 1 + m 2 = e := fun m hm => by
    have h := he (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hz : ∀ z : ℤ, algebraMap ℤ (Polynomial (Polynomial ℚ)) z =
      Polynomial.C (algebraMap ℤ (Polynomial ℚ) z) := fun z => by simp
  have h_step_18726 : ∀ z : ℤ, (algebraMap ℤ (Polynomial ℚ) z).natDegree = 0 := fun z => by simp
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_, fun hc hd i => ?_⟩
  · rw [hz]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((poly_coeff_le_lem_66 c d m).1).trans (hsum m hm).le)
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul, ← hsum m hm, (poly_coeff_le_lem_66 c d m).2]
  · rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [h_step_18726, zero_add, ← hsum m hm]
    exact poly_coeff_le_lem_69 c d hc hd m i

theorem poly_aeval_of_mvpoly_lem_10 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) := by
  set aux_sym_3717 := map (Int.castRingHom ℚ) G with h_step_17067
  set w : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![C (x0 : ℚ) * X 2 - X 1, X 0 + C (x1 : ℚ) * X 2, X 2] with hw
  let φ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    AlgEquiv.ofAlgHom (aeval w) (aeval ![X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2 - X 0, X 2])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
  have hF : Irreducible (aeval w aux_sym_3717) := (MulEquiv.irreducible_iff φ).mpr hirr
  have hw1 : ∀ i, (w i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_X _ _)
    · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X _ _
  have h_step_1316 : (aeval w aux_sym_3717).IsHomogeneous e := by
    simpa using (he.map (Int.castRingHom ℚ)).aeval w hw1
  have aux_sym_398 : (eval ![(0 : ℚ), 0, 1]).comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ))) = (Int.castRingHom ℚ).comp (eval ![x0, x1, 1]) :=
    ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [hw])
  have hX : ¬ X 0 ∣ aeval w aux_sym_3717 := by
    rintro ⟨q, hq⟩
    have h := RingHom.congr_fun aux_sym_398 G
    change (eval ![(0 : ℚ), 0, 1]) (aeval w aux_sym_3717) =
      (Int.castRingHom ℚ) (eval ![x0, x1, 1] G) at h
    rw [hq, eval_mul, eval_X] at h
    simp at h
    exact hc (by exact_mod_cast h.symm)
  have hQ := mvpoly_aeval_lem_57 (aeval w aux_sym_3717) e hF h_step_1316 hX
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (aeval (R := ℚ) (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℚ))).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (C : ℚ →+* MvPolynomial (Fin 2) ℚ) (X 0)) (X 1)
  let ψ : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
    RingEquiv.ofRingHom f g
      (Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun q => by simp [f, g]) (by simp [f, g]))
        (by simp [f, g]))
      (ringHom_ext (fun r => by simp [f, g]) (fun i => by fin_cases i <;> simp [f, g]))
  have key : f.comp ((aeval ![1, X 0, X 1]).toRingHom.comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ)))) = (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
        Polynomial.X - Polynomial.C Polynomial.X,
        1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X]).toRingHom :=
    ringHom_ext (fun r => by simp [f]) (fun i => by fin_cases i <;> simp [f, hw])
  have h := (MulEquiv.irreducible_iff ψ).mpr hQ
  have h2 : ψ (aeval ![1, X 0, X 1] (aeval w aux_sym_3717)) = aeval ![Polynomial.C (Polynomial.C
      (x0 : ℚ)) * Polynomial.X - Polynomial.C Polynomial.X,
      1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] G :=
    RingHom.congr_fun key G
  rwa [h2] at h

theorem poly_coeff_le_of_mvpoly_lem_3 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).natDegree = e ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).leadingCoeff =
        Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) ∧
      (∀ i, ((aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) ∧
      ∀ al : ℤ, (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).map (Polynomial.evalRingHom (al : ℚ)) =
        aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
          1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
  have h_step_22501 := poly_aeval_of_mvpoly_lem_10 G e hirr he x0 x1 hc
  set v : Fin 3 → Polynomial (Polynomial ℚ) := ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
    Polynomial.X - Polynomial.C Polynomial.X,
    1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] with h_step_46596
  set c : Fin 3 → Polynomial ℚ := ![-Polynomial.X, 1, 0] with h_step_47321
  set d : Fin 3 → Polynomial ℚ := ![Polynomial.C (x0 : ℚ), Polynomial.C (x1 : ℚ), 1]
    with h_step_14440
  have aux_sym_6589 : v = fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X := by
    funext j
    fin_cases j <;> simp [h_step_46596, h_step_47321, h_step_14440] <;> ring
  have h_step_21523 : aeval d G = Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
    have key : (aeval d).toRingHom = (Polynomial.C : ℚ →+* Polynomial ℚ).comp
        ((Int.castRingHom ℚ).comp (eval ![x0, x1, 1])) :=
      ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [h_step_14440])
    exact RingHom.congr_fun key G
  obtain ⟨h1, h2, h3⟩ := poly_coeff_le_of_mvpoly_lem_12 G e he c d
  rw [← aux_sym_6589] at h1 h2 h3
  have aux_sym_8036 : (aeval v G).coeff e ≠ 0 := by
    rw [h2, h_step_21523, Ne, Polynomial.C_eq_zero]
    exact_mod_cast hc
  have aux_sym_8921 : (aeval v G).natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 aux_sym_8036
  refine ⟨h_step_22501, aux_sym_8921, ?_, h3 (fun j => by fin_cases j <;> simp [h_step_47321])
    (fun j => by fin_cases j <;> simp [h_step_14440]), fun al => ?_⟩
  · rw [Polynomial.leadingCoeff, aux_sym_8921, h2, h_step_21523]
  · have key : (Polynomial.mapRingHom (Polynomial.evalRingHom (al : ℚ))).comp
        (aeval v).toRingHom = (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X -
          Polynomial.C (al : ℚ), 1 + Polynomial.C (x1 : ℚ) * Polynomial.X,
          Polynomial.X]).toRingHom :=
      ringHom_ext (R := ℤ) (fun r => by simp) (fun i => by fin_cases i <;> simp [h_step_46596])
    exact RingHom.congr_fun key G

theorem poly_det_le_of_matrix_lem_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

theorem poly_iff_lem_3 {K : Type} [Field K] [CharZero K] (f : Polynomial K) (e : ℕ)
    (he : 1 ≤ e) (hf : f.natDegree = e) :
    f.Separable ↔ Polynomial.resultant f (Polynomial.derivative f) e (e - 1) ≠ 0 := by
  have h1 : (Polynomial.derivative f).natDegree = e - 1 := by
    rw [Polynomial.natDegree_derivative, hf]
  have key : Polynomial.resultant f (Polynomial.derivative f) e (e - 1) =
      Polynomial.resultant f (Polynomial.derivative f) := by
    rw [h1, hf]
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  rw [key, Ne, Polynomial.resultant_eq_zero_iff, Polynomial.separable_def]
  constructor
  · rintro hs ⟨_, hn⟩
    exact hn hs
  · intro h
    by_contra hn
    exact h ⟨Or.inl aux_sym_706, hn⟩

theorem poly_finset_le_of_coeff_lem (P : Polynomial (Polynomial ℚ)) (e : ℕ) (c : ℚ) (hc : c ≠ 0)
    (hirr : Irreducible P) (aux_sym_8921 : P.natDegree = e) (he : 1 ≤ e)
    (hlc : P.leadingCoeff = Polynomial.C c) (aux_sym_8282 : ∀ i, (P.coeff i).natDegree ≤ e) :
    ∃ B : Finset ℚ, B.card ≤ 2 * e ^ 2 ∧
      ∀ a ∉ B, (P.map (Polynomial.evalRingHom a)).Separable := by
  classical
  set R := Polynomial.resultant P (Polynomial.derivative P) e (e - 1) with hR
  have hprim : P.IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h := hr P.natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr hc.isUnit)
  have h_step_43365 : Irreducible (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ℚ)) hprim).mp hirr
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) :=
    IsFractionRing.injective _ _
  have h_step_10512 : (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, aux_sym_8921]
  have hRK : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) R ≠ 0 := by
    rw [hR, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map]
    exact (poly_iff_lem_3 _ e he h_step_10512).mp h_step_43365.separable
  have h_step_12408 : R ≠ 0 := fun h => hRK (by rw [h, map_zero])
  have h_step_1308 : ∀ i j, ((Polynomial.sylvester P (Polynomial.derivative P) e (e - 1)) i j).natDegree
      ≤ e := by
    intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 : ((↑(↑i - ↑j₁ : ℕ) : Polynomial ℚ) + 1).natDegree = 0 := by
          rw [← Nat.cast_succ, Polynomial.natDegree_natCast]
        rw [h2, add_zero]
        exact aux_sym_8282 _
      · simp
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact aux_sym_8282 _
      · simp
  have h_step_51560 : R.natDegree ≤ 2 * e ^ 2 := by
    have h1 : R.natDegree ≤ (e + (e - 1)) * e := poly_det_le_of_matrix_lem_2 _ e h_step_1308
    have h2 : e + (e - 1) ≤ 2 * e := by omega
    calc R.natDegree ≤ (e + (e - 1)) * e := h1
      _ ≤ 2 * e * e := Nat.mul_le_mul_right _ h2
      _ = 2 * e ^ 2 := by ring
  refine ⟨R.roots.toFinset, ?_, fun a ha => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans h_step_51560)
  · have h_step_30107 : R.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h_step_12408]
      exact h0
    have h_step_34535 : Polynomial.evalRingHom a P.leadingCoeff ≠ 0 := by
      rw [hlc, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact hc
    have h_step_28569 : (P.map (Polynomial.evalRingHom a)).natDegree = e := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h_step_34535, aux_sym_8921]
    rw [poly_iff_lem_3 _ e he h_step_28569, Polynomial.derivative_map,
      Polynomial.resultant_map_map, Polynomial.coe_evalRingHom]
    exact h_step_30107

theorem aeval_eq_of_mvpoly_ring_hom_lem_32 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (f : Fin 3 → A) (G : MvPolynomial (Fin 3) ℤ) :
    φ (aeval f G) = aeval (fun j => φ (f j)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

theorem mvpoly_aeval_lem_59 (F : MvPolynomial (Fin 3) ℚ) :
    X 0 ∣ F - aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) F := by
  set z : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, X 1, X 2] with hz
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, show p * X i - aeval z p * z i =
      (p - aeval z p) * X i + aeval z p * (X i - z i) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i <;> simp [hz]

theorem of_mvpoly_aeval_lem_32 {K : Type} [Field K] [CharZero K] (F : MvPolynomial (Fin 3) ℚ)
    (hF : Irreducible F) (v : Fin 3 → K) (aux_sym_6589 : aeval v F = 0)
    (f g : Fin 3 → MvPolynomial (Fin 3) ℚ) (hfg : ∀ j, aeval g (f j) = X j)
    (hz : aeval (fun j => aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j)) F = 0)
    (hl : aeval v (g 0) ≠ 0)
    (h_step_17229 : eval 0 (g 0) = 0) : False := by
  have aux_sym_8526 : aeval g (aeval f F) = F := by
    rw [comp_aeval_apply, show (fun j => aeval g (f j)) = X from funext hfg, aeval_X_left_apply]
  have hz' : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (aeval f F) = 0 := by
    rw [comp_aeval_apply]; exact hz
  obtain ⟨U, hU⟩ : X 0 ∣ aeval f F := by
    have := mvpoly_aeval_lem_59 (aeval f F)
    rwa [hz', sub_zero] at this
  have h_step_54226 : F = g 0 * aeval g U := by rw [← aux_sym_8526, hU, map_mul, aeval_X]
  rcases hF.isUnit_or_isUnit h_step_54226 with h | h
  · have := h.map (eval 0)
    rw [h_step_17229] at this
    exact not_isUnit_zero this
  · have h2 := (h.map (aeval v)).ne_zero
    rw [h_step_54226, map_mul] at aux_sym_6589
    exact mul_ne_zero hl h2 aux_sym_6589

theorem mvpoly_aeval_eq_zero_of_poly_lem_2 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G = 0) :
    aeval (fun j => C (p j) * X 1 + C (q j) * X 2 : Fin 3 → MvPolynomial (Fin 3) ℚ) G = 0 := by
  set K : MvPolynomial (Fin 3) ℚ := aeval (fun j => C (p j) * X 1 + C (q j) * X 2) G with hK
  have h0 : K * X 1 = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y 1 = 0
    · rw [hy, mul_zero]
    · apply mul_eq_zero_of_left
      have h1 : eval y K = aeval (fun j => y 1 * (p j + q j * (y 2 / y 1))) G := by
        rw [hK, aeval_eq_of_mvpoly_ring_hom_lem_32]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp only [map_add, map_mul, eval_C, eval_X]
        field_simp
      have h2 : aeval (fun j => p j + q j * (y 2 / y 1)) G = 0 := by
        have := congrArg (Polynomial.evalRingHom (y 2 / y 1)) hQ
        rw [aeval_eq_of_mvpoly_ring_hom_lem_32, map_zero] at this
        rw [← this]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp
      rw [h1, eq_of_mvpoly_lem_166 G e he, h2, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem poly_aeval_ne_zero_of_mvpoly_lem_6 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (v : Fin 3 → K)
    (aux_sym_6589 : aeval v G = 0) (p q : Fin 3 → ℚ) (f g : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hfg : ∀ j, aeval g (f j) = X j)
    (hpq : ∀ j, aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j) =
      C (p j) * X 1 + C (q j) * X 2)
    (hl : aeval v (g 0) ≠ 0) (h_step_17229 : eval 0 (g 0) = 0) :
    aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0 := by
  intro hQ
  refine of_mvpoly_aeval_lem_32 _ hirr v ?_ f g hfg ?_ hl h_step_17229
  · rw [aeval_eq_of_mvpoly_lem_103]; exact aux_sym_6589
  · rw [← algebraMap_int_eq, aeval_map_algebraMap]
    simp_rw [hpq]
    exact mvpoly_aeval_eq_zero_of_poly_lem_2 G e he p q hQ

theorem poly_aeval_le_of_mvpoly_lem_4 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G.totalDegree ≤ e)
    (f : Fin 3 → Polynomial ℚ) (hf : ∀ j, (f j).natDegree ≤ 1) : (aeval f G).natDegree ≤ e := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast (algebraMap ℤ (Polynomial ℚ)), Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hf j))).trans ?_)
  refine le_trans ?_ ((le_totalDegree hd).trans hG)
  rw [Finsupp.sum]

theorem poly_finset_ne_zero_lem_3 (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ B : Finset ℤ, B.card ≤ Q.natDegree ∧ ∀ al : ℤ, al ∉ B → Q.eval (al : ℚ) ≠ 0 := by
  refine ⟨Q.roots.toFinset.image Int.floor, ?_, fun al aux_sym_8854 h0 => aux_sym_8854 ?_⟩
  · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' Q))
  · refine Finset.mem_image.mpr ⟨al, ?_, Int.floor_intCast al⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h0

theorem poly_lem_178 (P : Polynomial ℚ) (c : ℚ) (hc : c ≠ 0) : IsCoprime P (Polynomial.C c) :=
  ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
    Polynomial.C_1]⟩

theorem poly_of_eval_lem_2 (P : Polynomial ℚ) (u w : ℚ) (hw : w ≠ 0) (h : P.eval (-u / w) ≠ 0) :
    IsCoprime P (Polynomial.C u + Polynomial.C w * Polynomial.X) := by
  have hw' : w * (-u / w) = -u := by field_simp
  have he : Polynomial.C u + Polynomial.C w * Polynomial.X =
      Polynomial.C w * (Polynomial.X - Polynomial.C (-u / w)) := by
    rw [mul_sub, ← Polynomial.C_mul, hw', Polynomial.C_neg]
    ring
  rw [he]
  refine IsCoprime.mul_right (poly_lem_178 P w hw) ?_
  refine ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
  rw [Polynomial.dvd_iff_isRoot]
  exact h

theorem poly_aeval_ne_zero_of_mvpoly_lem (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (i : Fin 4) (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0)
    (u w : ℤ → ℚ) (hw : ∀ al, w al ≠ 0)
    (aux_sym_8385 : ∀ al : ℤ, aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X i =
      Polynomial.C (u al) + Polynomial.C (w al) * Polynomial.X)
    (aux_sym_2202 : ∀ (al : ℤ) (j : Fin 3), Polynomial.eval (-u al / w al)
      (![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] j) = p j + q j * al) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X i) := by
  refine ⟨_, hQ, poly_aeval_le_of_mvpoly_lem_4 G e he.totalDegree_le _ fun j => ?_, fun al aux_sym_8854 => ?_⟩
  · rw [add_comm]
    exact Polynomial.natDegree_linear_le
  · rw [aux_sym_8385]
    refine poly_of_eval_lem_2 _ _ _ (hw al) ?_
    rw [← Polynomial.coe_evalRingHom, aeval_eq_of_mvpoly_ring_hom_lem_32]
    rw [← Polynomial.coe_evalRingHom, aeval_eq_of_mvpoly_ring_hom_lem_32] at aux_sym_8854
    convert aux_sym_8854 using 3
    funext j
    rw [Polynomial.coe_evalRingHom, aux_sym_2202]
    simp

theorem poly_aeval_ne_zero_of_mvpoly_lem_7 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (aux_sym_6589 : aeval v G = 0) (aux_sym_3543 : v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X 2) := by
  refine poly_aeval_ne_zero_of_mvpoly_lem G e he x0 x1 2 ![0, 1, 0] ![-1, 0, 0] ?_ (fun _ => 0) (fun _ => 1)
    (fun _ => one_ne_zero) (fun al => ?_) (fun al j => ?_)
  · refine poly_aeval_ne_zero_of_mvpoly_lem_6 G e hirr he v aux_sym_6589 _ _ ![-X 2, X 1, X 0] ![X 2, X 1, -X 0] (fun j => ?_)
      (fun j => ?_) (by simpa using aux_sym_3543) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [aux_sym_378, aux_sym_3851] <;> ring)
  · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem poly_aeval_ne_zero_of_mvpoly_lem_2 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (aux_sym_6589 : aeval v G = 0) (hv1 : v 1 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X 1) := by
  by_cases hx : x1 = 0
  · refine ⟨1, one_ne_zero, by simp, fun al _ => ?_⟩
    have : aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X 1 = Polynomial.C (1 : ℚ) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [aux_sym_378, aux_sym_3851] <;> ring)
    rw [this]
    exact poly_lem_178 _ 1 one_ne_zero
  · have hx' : (x1 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine poly_aeval_ne_zero_of_mvpoly_lem G e he x0       x1 1 ![-(x0 : ℚ) / x1, 0, -1 / x1] ![-1, 0, 0] ?_
      (fun _ => 1) (fun _ => x1) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine poly_aeval_ne_zero_of_mvpoly_lem_6 G e hirr      he v aux_sym_6589 _ _
        ![C (-(x0 : ℚ) / x1) * X 1 - X 2, X 0, C (-1 / (x1 : ℚ)) * X 1]
        ![X 1, C (-(x1 : ℚ)) * X 2, C (x0 : ℚ) * X 2 - X 0] (fun j => ?_) (fun j => ?_)
        (by simpa using hv1) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [aux_sym_378, aux_sym_3851] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem poly_aeval_ne_zero_of_mvpoly_lem_3 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (aux_sym_6589 : aeval v G = 0) (aux_sym_10642 : v 0 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X 0) := by
  by_cases hx : x0 = 0
  · refine ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using he1, fun al aux_sym_8854 => ?_⟩
    have : aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X 0 = Polynomial.C (-(al : ℚ)) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [aux_sym_378, aux_sym_3851] <;> ring)
    rw [this]
    exact poly_lem_178 _ _ (by simpa using aux_sym_8854)
  · have hx' : (x0 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine poly_aeval_ne_zero_of_mvpoly_lem G e he x0       x1 0 ![0, 1, 0] ![0, (x1 : ℚ) / x0, 1 / x0] ?_
      (fun al => -(al : ℚ)) (fun _ => x0) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine poly_aeval_ne_zero_of_mvpoly_lem_6 G e hirr      he v aux_sym_6589 _ _
        ![X 0, X 1 + C ((x1 : ℚ) / x0) * X 2, C (1 / (x0 : ℚ)) * X 2]
        ![X 0, X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2] (fun j => ?_) (fun j => ?_)
        (by simpa using aux_sym_10642) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [aux_sym_378, aux_sym_3851] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem poly_aeval_ne_zero_of_mvpoly_lem_4 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (v : Fin 3 → K) (aux_sym_6589 : aeval v G = 0)
    (h_step_38136 : v 0 + v 1 + v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X 3) := by
  have hm : ((x0 : ℚ) + x1 + 1) ≠ 0 := by
    have : (0 : ℚ) ≤ x0 := by exact_mod_cast h0
    have : (0 : ℚ) ≤ x1 := by exact_mod_cast h1
    linarith
  have hm' : -((x0 : ℚ) + x1 + 1) ≠ 0 := neg_ne_zero.mpr hm
  refine poly_aeval_ne_zero_of_mvpoly_lem G e he x0 x1 3
    ![-(x0 : ℚ) / (x0 + x1 + 1), 1 - x1 / (x0 + x1 + 1), -1 / (x0 + x1 + 1)]
    ![(x0 : ℚ) / (x0 + x1 + 1) - 1, x1 / (x0 + x1 + 1), 1 / (x0 + x1 + 1)] ?_
    (fun al => (al : ℚ) - 1) (fun _ => -((x0 : ℚ) + x1 + 1)) (fun _ => hm') (fun al => ?_)
    (fun al j => ?_)
  · refine poly_aeval_ne_zero_of_mvpoly_lem_6 G e hirr he v aux_sym_6589 _ _
      ![X 0 + C (-(x0 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x0 : ℚ) / (x0 + x1 + 1) - 1) * X 2,
        C (1 - (x1 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x1 : ℚ) / (x0 + x1 + 1)) * X 2,
        C (-1 / ((x0 : ℚ) + x1 + 1)) * X 1 + C (1 / ((x0 : ℚ) + x1 + 1)) * X 2]
      ![X 0 + X 1 + X 2, X 1 - C (x1 : ℚ) * X 2, X 1 + C ((x0 : ℚ) + 1) * X 2]
      (fun j => ?_) (fun j => ?_) (by simpa using h_step_38136) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [aux_sym_378, aux_sym_3851] <;> ring)
  · rw [neg_div_neg_eq]
    fin_cases j <;> (simp <;> field_simp <;> ring)

theorem finset_card_ne_zero_of_mvpoly_lem {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) (s : Fin 4 → K)
    (hs : auxDef_210 s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 1 ∧ ∀ al : ℤ, al ∉ B →
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 := by
  set Q : Polynomial K := Polynomial.C (s 1 - x1 * s 2) * Polynomial.X +
    Polynomial.C (s 0 - x0 * s 2) with h_step_49587
  have hQ : Q ≠ 0 := by
    intro hQ
    have ha := congrArg (Polynomial.eval 0) hQ
    have hb := congrArg (Polynomial.eval 1) hQ
    simp only [h_step_49587, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at ha hb
    rw [ha, add_zero] at hb
    have hs0 : s 0 = x0 * s 2 := by linear_combination ha
    have hs1 : s 1 = x1 * s 2 := by linear_combination hb
    have key : aeval (Fin.init s) G = s 2 ^ e * ((eval ![x0, x1, 1] G : ℤ) : K) := by
      rw [aeval_eval_eq_of_mvpoly_lem_6, ← aeval_eq_of_mvpoly_lem_164 G e he]
      refine congrArg (fun w => aeval w G) (funext fun j => ?_)
      fin_cases j <;> (simp [Fin.init, hs0, hs1]; try ring)
    have h2 : s 2 ≠ 0 := hs.2.1 2
    have hc' : ((eval ![x0, x1, 1] G : ℤ) : K) ≠ 0 := by exact_mod_cast hc
    rw [hsG] at key
    exact mul_ne_zero (pow_ne_zero _ h2) hc' key.symm
  refine ⟨Q.roots.toFinset.preimage (fun a : ℤ => (a : K)) Int.cast_injective.injOn, ?_,
    fun al aux_sym_8854 h => aux_sym_8854 ?_⟩
  · refine (Finset.card_le_card_of_injOn (fun a : ℤ => (a : K)) (fun a ha => ?_)
      Int.cast_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' Q).trans ?_))
    · simpa using ha
    · rw [h_step_49587]
      exact Polynomial.natDegree_linear_le
  · rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
      Polynomial.IsRoot.def]
    simp only [h_step_49587, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    linear_combination h

theorem poly_finset_ne_zero_of_mvpoly_lem_2 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : auxDef_210 s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 4 * e + 1 ∧ ∀ al ∉ B,
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      ∀ i, IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X i) := by
  have aux_sym_6589 : aeval (Fin.init s) G = 0 := hsG
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  have hq : ∀ i, s i ≠ 0 := hs.2.1
  have hq3 : s 0 + s 1 + s 2 ≠ 0 := by
    rw [show s 0 + s 1 + s 2 = -s 3 by linear_combination hsum]
    exact neg_ne_zero.mpr (hq 3)
  obtain ⟨aux_sym_9057, h_step_16121, hb⟩ := finset_card_ne_zero_of_mvpoly_lem G e he x0 x1 hc s hs hsG
  obtain ⟨aux_sym_9284, h_step_17208, aux_sym_6653, hr0⟩ :=
    poly_aeval_ne_zero_of_mvpoly_lem_3 G e hirr he he1 x0 x1 _ aux_sym_6589 (by simpa [Fin.init] using hq 0)
  obtain ⟨aux_sym_4884, h_step_8187, aux_sym_1538, hr1⟩ :=
    poly_aeval_ne_zero_of_mvpoly_lem_2 G e hirr he x0 x1 _ aux_sym_6589 (by simpa [Fin.init] using hq 1)
  obtain ⟨aux_sym_6486, h_step_21208, aux_sym_5488, aux_sym_4352⟩ :=
    poly_aeval_ne_zero_of_mvpoly_lem_7 G e hirr he x0 x1 _ aux_sym_6589 (by simpa [Fin.init] using hq 2)
  obtain ⟨aux_sym_10036, h_step_48140, h_step_56180, h_step_19514⟩ :=
    poly_aeval_ne_zero_of_mvpoly_lem_4 G e hirr he x0 x1 h0 h1 _ aux_sym_6589 (by simpa [Fin.init] using hq3)
  obtain ⟨aux_sym_9577, hB0, h_step_35633⟩ := poly_finset_ne_zero_lem_3 aux_sym_9284 h_step_17208
  obtain ⟨aux_sym_10729, hB1, h_step_46224⟩ := poly_finset_ne_zero_lem_3 aux_sym_4884 h_step_8187
  obtain ⟨aux_sym_7296, aux_sym_4104, h_step_50471⟩ := poly_finset_ne_zero_lem_3 aux_sym_6486 h_step_21208
  obtain ⟨aux_sym_1455, aux_sym_8842, h_step_2842⟩ := poly_finset_ne_zero_lem_3 aux_sym_10036 h_step_48140
  refine ⟨aux_sym_9057 ∪ aux_sym_9577 ∪ aux_sym_10729 ∪ aux_sym_7296 ∪ aux_sym_1455, ?_, fun al aux_sym_8854 => ?_⟩
  · have := Finset.card_union_le (aux_sym_9057 ∪ aux_sym_9577 ∪ aux_sym_10729 ∪ aux_sym_7296) aux_sym_1455
    have := Finset.card_union_le (aux_sym_9057 ∪ aux_sym_9577 ∪ aux_sym_10729) aux_sym_7296
    have := Finset.card_union_le (aux_sym_9057 ∪ aux_sym_9577) aux_sym_10729
    have := Finset.card_union_le aux_sym_9057 aux_sym_9577
    omega
  · simp only [Finset.mem_union, not_or] at aux_sym_8854
    obtain ⟨⟨⟨⟨hab, ha0⟩, aux_sym_4153⟩, aux_sym_2090⟩, aux_sym_8664⟩ := aux_sym_8854
    refine ⟨hb al hab, fun i => ?_⟩
    fin_cases i
    · exact hr0 al (h_step_35633 al ha0)
    · exact hr1 al (h_step_46224 al aux_sym_4153)
    · exact aux_sym_4352 al (h_step_50471 al aux_sym_2090)
    · exact h_step_19514 al (h_step_2842 al aux_sym_8664)

theorem mvpoly_poly_ne_zero_of_aeval_lem {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : auxDef_210 s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ al : ℤ, 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2 ∧ s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      (top (mvpolyAevalDef_51 G al x0 x1)).natDegree = (mvpolyAevalDef_51 G al x0 x1).totalDegree ∧
      (top (mvpolyAevalDef_51 G al x0 x1)).Separable ∧
      ∀ i, IsCoprime (top (mvpolyAevalDef_51 G al x0 x1)) (aux_sym_378 (aux_sym_3851 al x0 x1) 0 1 Polynomial.X i) := by
  obtain ⟨h_step_22501, h_step_38688, h_step_18866, h_step_1446, hspec⟩ := poly_coeff_le_of_mvpoly_lem_3 G e hirr he he1 x0 x1 hc
  have hc' : ((eval ![x0, x1, 1] G : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨aux_sym_10561, hBI, h_step_56165⟩ := poly_finset_le_of_coeff_lem _ e _ hc' h_step_22501 h_step_38688 he1 h_step_18866 h_step_1446
  obtain ⟨h_step_53115, h_step_29197, h_step_10672⟩ := poly_finset_ne_zero_of_mvpoly_lem_2 G e hirr he he1 x0 x1 h0 h1 hc s hs hsG
  set T : Finset ℤ := Finset.Icc 0 (3 * ((e : ℤ) + 1) ^ 2) with hT
  set S : Finset ℤ := Finset.filter (fun a : ℤ => ((a : ℤ) : ℚ) ∈ aux_sym_10561) T with hS
  set aux_sym_9380 : Finset ℤ := h_step_53115 ∪ S with h_step_54407
  have h_step_5932 : S.card ≤ aux_sym_10561.card :=
    Finset.card_le_card_of_injOn (fun a : ℤ => (a : ℚ))
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ b _ h => by simpa using h)
  have h_step_43729 : aux_sym_9380.card ≤ 4 * e + 1 + 2 * e ^ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add h_step_29197 (h_step_5932.trans hBI))
  have h_step_13241 : T.card = 3 * (e + 1) ^ 2 + 1 := by
    rw [hT, Int.card_Icc]
    have : (3 * ((e : ℤ) + 1) ^ 2 + 1 - 0) = ((3 * (e + 1) ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hlt : aux_sym_9380.card < T.card := by
    rw [h_step_13241]
    nlinarith
  obtain ⟨al, h_step_23636, h_step_7864⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have aux_sym_5952 : al ∉ h_step_53115 := fun h => h_step_7864 (Finset.mem_union_left _ h)
  have hI : (al : ℚ) ∉ aux_sym_10561 := fun h =>
    h_step_7864 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h_step_23636, h⟩))
  obtain ⟨h_step_10728, h_step_33311⟩ := Finset.mem_Icc.mp h_step_23636
  obtain ⟨h_step_5335, htop, aux_sym_1276⟩ := mvpoly_poly_eq_of_eval_lem G e he al x0 x1 hc
  obtain ⟨hb, hcop⟩ := h_step_10672 al aux_sym_5952
  refine ⟨al, h_step_10728, h_step_33311, hb, ?_, ?_, ?_⟩
  · rw [htop, aux_sym_1276, h_step_5335]
  · rw [htop, ← hspec al]
    exact h_step_56165 _ hI
  · intro i
    rw [htop]
    exact hcop i

theorem mvpoly_aeval_lem_10 (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℤ) :
    (aeval ![1, X 0, X 1] (monomial (finsuppDef_29 d a) c) : MvPolynomial (Fin 2) ℤ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [finsuppDef_29, algebraMap_eq]

def aux_sym_5556 (H : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ a ∈ H.support, monomial (finsuppDef_29 H.totalDegree a) (H.coeff a)

theorem mvpoly_lem_290 (H : MvPolynomial (Fin 2) ℤ) : (aux_sym_5556 H).IsHomogeneous H.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
  refine aux_eq_lem_9718 _ _ ?_
  have h := le_totalDegree ha
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem mvpoly_aeval_eq_lem_26 (H : MvPolynomial (Fin 2) ℤ) :
    (aeval ![1, X 0, X 1] (aux_sym_5556 H) : MvPolynomial (Fin 2) ℤ) = H := by
  rw [aux_sym_5556, map_sum]
  simp_rw [mvpoly_aeval_lem_10]
  exact (as_sum H).symm

theorem le_of_mvpoly_lem_140 (H : MvPolynomial (Fin 2) ℤ) : aux_decl_269 (aux_sym_5556 H) ≤ aux_decl_269 H := by
  refine (sum_le_of_finset_lem_11 _ _).trans (le_of_eq ?_)
  simp_rw [aux_lem_2979]
  rfl

theorem aeval_eq_zero_of_mvpoly_lem_24 {K : Type} [Field K] (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → K)
    (hs0 : s 0 ≠ 0) (hz : aeval ![s 1 / s 0, s 2 / s 0] H = 0) :
    aeval (Fin.init s) (aux_sym_5556 H) = 0 := by
  have h1 : aeval ![s 1 / s 0, s 2 / s 0]
      (aeval ![1, X 0, X 1] (aux_sym_5556 H) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [mvpoly_aeval_eq_lem_26]; exact hz
  rw [comp_aeval_apply] at h1
  have h2 : aeval (Fin.init s) (aux_sym_5556 H) = s 0 ^ H.totalDegree *
      aeval (fun j => aeval ![s 1 / s 0, s 2 / s 0]
        ((![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℤ) j)) (aux_sym_5556 H) := by
    rw [← aeval_eq_of_mvpoly_lem_164 _ _ (mvpoly_lem_290 H)]
    refine congrArg (fun w => aeval w (aux_sym_5556 H)) (funext fun j => ?_)
    fin_cases j <;> simp [Fin.init] <;> field_simp
  rw [h2, h1, mul_zero]

end aux_sym_8647

theorem aux_sym_8647 : AuxNs972 := by
  intro F _ _ m H s hH hb hz hs
  have hs0 : s 0 ≠ 0 := hs.2.1 0
  have h_step_41509 : aux_sym_8647.aux_sym_5556 H ≠ 0 := by
    intro h0
    apply hH
    rw [← aux_sym_8647.mvpoly_aeval_eq_lem_26 H, h0, map_zero]
  have h_step_4260 : aux_sym_388 m (aux_sym_8647.aux_sym_5556 H) :=
    ⟨(aux_sym_8647.mvpoly_lem_290 H).totalDegree_le.trans hb.1,
      (aux_sym_8647.le_of_mvpoly_lem_140 H).trans hb.2⟩
  obtain ⟨G, e, hirr, he, he1, hem, h_step_22058, aux_sym_2961⟩ := aux_sym_8647.aux_sym_37 m H.totalDegree
    (aux_sym_8647.aux_sym_5556 H) (Fin.init s) h_step_41509 (aux_sym_8647.mvpoly_lem_290 H) h_step_4260
    (aux_sym_8647.aeval_eq_zero_of_mvpoly_lem_24 H s hs0 hz)
  have h_step_41509 : G ≠ 0 := by rintro rfl; simp at hirr
  obtain ⟨x0, x1, h0, h_step_19109, h1, h_step_17385, hc⟩ := aux_sym_8647.aux_decl_415 G e h_step_41509 he
  obtain ⟨al, h_step_10728, hale, aux_sym_989, aux_sym_8921, hsep, hcop⟩ :=
    aux_sym_8647.mvpoly_poly_ne_zero_of_aeval_lem G e hirr he he1 x0 x1 h0 h1 hc s hs h_step_22058
  obtain ⟨hsum, h_step_1037, aux_sym_2202, aux_sym_6647⟩ := aux_sym_8647.aux_decl_186 G e he al x0 x1 s hs h_step_22058 aux_sym_989
  obtain ⟨aux_sym_2965, hcz⟩ := aux_sym_8647.size m e G he hem aux_sym_2961 al x0 x1 ⟨h_step_10728, hale⟩ ⟨h0, h_step_19109, h1, h_step_17385⟩
  exact ⟨aux_sym_8647.mvpolyAevalDef_51 G al x0 x1, aux_sym_8647.aux_sym_3851 al x0 x1,
    s 0 - x0 * s 2 + al * (s 1 - x1 * s 2),
    (s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
    s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)), ⟨⟨aux_sym_2965, hcz⟩,
    aux_sym_8647.of_mvpoly_eval_lem_4 G e hirr he he1 al x0 x1 hc, ⟨aux_sym_8921, hsep, hcop⟩, hsum, h_step_1037,
    ⟨hs, aux_sym_2202, aux_sym_6647⟩⟩⟩

end aux_sym_5167.aux_sym_6426.Field
