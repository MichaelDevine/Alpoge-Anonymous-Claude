import Proofs.AbelianHeights.AbelianHeightsNs16DefsAbelianHeightsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def matrix_linear_eq_of_mvpoly_poly_lem_12 (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem abelian_heights_eq_of_nat_deg_lem_10 (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    matrix_linear_eq_of_mvpoly_poly_lem_12 n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem coeff_eq_lem_224 (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    matrix_linear_eq_of_mvpoly_poly_lem_12 n A v = A.coeff n * v 0 ^ n := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.sum_eq_single n]
  · simp
  · intro t ht core_arithmetic_eq_lem_4152
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem abelian_heights_eq_of_nat_deg_lem_2 (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : matrix_linear_eq_of_mvpoly_poly_lem_12 (n + m) (A * B) v = matrix_linear_eq_of_mvpoly_poly_lem_12 n A v * matrix_linear_eq_of_mvpoly_poly_lem_12 m B v := by
  by_cases h1 : v 1 = 0
  · rw [coeff_eq_lem_224 _ _ _ h1, coeff_eq_lem_224 _ _ _ h1, coeff_eq_lem_224 _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [abelian_heights_eq_of_nat_deg_lem_10 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, abelian_heights_eq_of_nat_deg_lem_10 _ _ hA _ h1,
      abelian_heights_eq_of_nat_deg_lem_10 _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem abelian_heights_eq_lem_78 (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : matrix_linear_eq_of_mvpoly_poly_lem_12 n (A + B) v = matrix_linear_eq_of_mvpoly_poly_lem_12 n A v + matrix_linear_eq_of_mvpoly_poly_lem_12 n B v := by
  simp [matrix_linear_eq_of_mvpoly_poly_lem_12, add_mul, Finset.sum_add_distrib]

theorem abelian_heights_eq_lem_1968 (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : matrix_linear_eq_of_mvpoly_poly_lem_12 n (C a * A) v = a * matrix_linear_eq_of_mvpoly_poly_lem_12 n A v := by
  simp [matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.mul_sum, mul_assoc]

theorem coeff_eq_lem_252 (n : ℕ) (v : Fin 2 → K) : matrix_linear_eq_of_mvpoly_poly_lem_12 n (X ^ n) v = v 0 ^ n := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.sum_eq_single n]
  · simp
  · intro t _ core_arithmetic_eq_lem_4152; simp [coeff_X_pow, core_arithmetic_eq_lem_4152]
  · intro h; simp at h

theorem coeff_eq_lem_524 (n : ℕ) (v : Fin 2 → K) : matrix_linear_eq_of_mvpoly_poly_lem_12 n (1 : K[X]) v = v 1 ^ n := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.sum_eq_single 0]
  · simp
  · intro t _ matrix_linear_exists_lem_1318; simp [coeff_one, matrix_linear_exists_lem_1318]
  · intro h; simp at h

def abelianHeightsDef_288 (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem abelian_heights_ne_zero_lem_364 (n : ℕ) {v : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) : abelianHeightsDef_288 n v ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev abelianHeightsDef_674 (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev PolynomialRingsNs1582 (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def core_arithmetic_exists_lem_32 (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : PolynomialRingsNs1582 n) : abelianHeightsDef_674 n → K
  | none => if (i.2 : ℕ) = core_arithmetic_exists_lem_32 n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def PolynomialRingsNs402 (n : ℕ) (c : abelianHeightsDef_674 n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem coeff_eq_lem_48 (n : ℕ) (c : abelianHeightsDef_674 n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (PolynomialRingsNs402 n c k j).coeff t = c (some (k, j, t)) := by
  simp [PolynomialRingsNs402, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem coeff_nat_deg_sum_le_lem (n : ℕ) (c : abelianHeightsDef_674 n → K) (k j : Fin 2) : (PolynomialRingsNs402 n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_sum_eq_lem_40 (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : abelianHeightsDef_674 n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, PolynomialRingsNs402 n c k j * P j).coeff e + (if (e : ℕ) = core_arithmetic_exists_lem_32 n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, PolynomialRingsNs402, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem sum_eq_zero_of_nat_deg_lem (n : ℕ) (P : Fin 2 → K[X]) (IsPolyCoeffNatDegLePred6 : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : abelianHeightsDef_674 n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, PolynomialRingsNs402 n c k j * P j + C (c₀ * c none) * X ^ core_arithmetic_exists_lem_32 n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [coeff_sum_eq_lem_40] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, PolynomialRingsNs402 n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (coeff_nat_deg_sum_le_lem n c k j) (IsPolyCoeffNatDegLePred6 j))
    have h1 : (∑ j, PolynomialRingsNs402 n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ core_arithmetic_exists_lem_32 n k := by unfold core_arithmetic_exists_lem_32; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem abelian_heights_ne_zero_of_coprime_coeff_lem (n : ℕ) (P : Fin 2 → K[X]) (IsPolyCoeffNatDegLePred6 : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : abelianHeightsDef_674 n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, PolynomialRingsNs402 n c k j = 0 := by
    intro k
    have e := sum_eq_zero_of_nat_deg_lem n P IsPolyCoeffNatDegLePred6 c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (PolynomialRingsNs402 n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (coeff_nat_deg_sum_le_lem n c k j)
    rcases htop with h | h
    · have h_eq_hyp_4996 : (P 0).natDegree = n + 1 := le_antisymm (IsPolyCoeffNatDegLePred6 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : PolynomialRingsNs402 n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_eq_hyp_4996]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(PolynomialRingsNs402 n c k 0), by linear_combination e⟩
      have h_deriv_hyp_28 : PolynomialRingsNs402 n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨h_deriv_hyp_28, h1⟩
    · have h_eq_hyp_4996 : (P 1).natDegree = n + 1 := le_antisymm (IsPolyCoeffNatDegLePred6 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have h_deriv_hyp_28 : PolynomialRingsNs402 n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [h_eq_hyp_4996]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(PolynomialRingsNs402 n c k 1), by linear_combination e⟩
      have h1 : PolynomialRingsNs402 n c k 1 = 0 := by
        rw [h_deriv_hyp_28, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨h_deriv_hyp_28, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [coeff_eq_lem_48] using this

theorem convex_measure_eq_lem_6736 {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem log_height_le_lem (n : ℕ) {v : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    logHeight (abelianHeightsDef_288 n v) ≤ n * logHeight v := by
  have h_exists_hyp_210 := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => core_arithmetic_eq_lem_15176)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_exists_hyp_210
  rw [← h_exists_hyp_210]
  have : abelianHeightsDef_288 n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, abelianHeightsDef_288]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem log_height_le_lem_52 {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem sum_le_lem_4 (h4 : AbelianHeightsNs16.PolynomialRingsNs1868) (h0 : AbelianHeightsNs16.MatrixLinearNs14) (n : ℕ) (f : AbelianHeightsNs180 K (n + 1)) (v : Fin 2 → K)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.arithmeticAction v) := by
  obtain ⟨hP, hQ, hcop, htop, h_step_hyp_40776, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set coreArithmeticDef_800 := mvpolyPolyDef_92 (n + 1) ![f.F, f.G] with h_mem_hyp_452
  set J := logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] with matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![AbelianHeightsNs16.mvpolyPolyIdealDef_66 f.F, AbelianHeightsNs16.mvpolyPolyIdealDef_66 f.G] with h_eq_hyp_7050
  have IsPolyCoeffNatDegLePred6 : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = coreArithmeticDef_800 (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (h_step_hyp_40776 k).1.symm, fun k => (h_step_hyp_40776 k).2.symm⟩
  have h_step_hyp_15226 : ∀ j, matrix_linear_eq_of_mvpoly_poly_lem_12 (n + 1) (PP j) v = f.arithmeticAction v j := by
    intro j
    rw [hact, matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, coreArithmeticDef_800 p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := coreArithmeticDef_800 p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine log_height_le_lem_52 coreArithmeticDef_800 _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((IsPolyCoeffNatDegLePred6 j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (PolynomialRingsNs1582 n) < Fintype.card (abelianHeightsDef_674 n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := convex_measure_eq_lem_6736 (row n PP c₀) hcard
  obtain ⟨c', h_poly_hyp_90, hc', h_step_hyp_23200⟩ := h4 K (PolynomialRingsNs1582 n) (abelianHeightsDef_674 n) (row n PP c₀) J c h_lt_hyp_1466 hrows hc0 hc
  have hR : c' none ≠ 0 := abelian_heights_ne_zero_of_coprime_coeff_lem n PP IsPolyCoeffNatDegLePred6 hcop htop c₀ c' h_poly_hyp_90 hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have coreArithmeticDef_2274 : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * abelianHeightsDef_288 n v t) * f.arithmeticAction v j := by
    intro k
    have hk := sum_eq_zero_of_nat_deg_lem n PP IsPolyCoeffNatDegLePred6 c₀ c' hc' k
    have hk' : ∑ j, PolynomialRingsNs402 n c' k j * PP j = C r * X ^ core_arithmetic_exists_lem_32 n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => matrix_linear_eq_of_mvpoly_poly_lem_12 (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, abelian_heights_eq_lem_78, abelian_heights_eq_lem_1968] at h1
    rw [abelian_heights_eq_of_nat_deg_lem_2 n (n + 1) _ _ (coeff_nat_deg_sum_le_lem n c' k 0) (IsPolyCoeffNatDegLePred6 0), abelian_heights_eq_of_nat_deg_lem_2 n (n + 1) _ _ (coeff_nat_deg_sum_le_lem n c' k 1) (IsPolyCoeffNatDegLePred6 1),
      h_step_hyp_15226, h_step_hyp_15226] at h1
    have hX : matrix_linear_eq_of_mvpoly_poly_lem_12 (n + (n + 1)) (X ^ core_arithmetic_exists_lem_32 n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [core_arithmetic_exists_lem_32, coeff_eq_lem_252], by simp [core_arithmetic_exists_lem_32, coeff_eq_lem_524]⟩
    have hA : ∀ j, matrix_linear_eq_of_mvpoly_poly_lem_12 n (PolynomialRingsNs402 n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * abelianHeightsDef_288 n v t := by
      intro j; rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Finset.sum_range]; simp only [coeff_eq_lem_48, abelianHeightsDef_288]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → abelianHeightsDef_674 n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => abelianHeightsDef_288 n v q.1 * f.arithmeticAction v q.2
  have h_eq_hyp_9734 : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, coreArithmeticDef_2274 k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have matrixLinearDef_1242 := logHeight_linearMap_apply_le A z
  rw [h_eq_hyp_9734, logHeight_pow, NumberField.totalWeight_eq_finrank] at matrixLinearDef_1242
  have h_step_hyp_20170 : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (abelianHeightsDef_288 n v) + logHeight (f.arithmeticAction v) :=
    logHeight_fun_mul_eq (abelian_heights_ne_zero_lem_364 n core_arithmetic_eq_lem_15176) (hnz v core_arithmetic_eq_lem_15176)
  have hm := log_height_le_lem n core_arithmetic_eq_lem_15176
  have h_card_eq_hyp_72 : (Fintype.card (abelianHeightsDef_674 n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_mem_hyp_2698 : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [h_card_eq_hyp_72] at h_step_hyp_23200
  rw [h_mem_hyp_2698, hz] at matrixLinearDef_1242
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem IsAbsPropPred (h0 : AbelianHeightsNs16.MatrixLinearNs14) (n : ℕ) (f : AbelianHeightsNs180 K (n + 1)) (v : Fin 2 → K) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    logHeight (f.arithmeticAction v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.arithmeticAction v = fun j => ∑ k, mvpolyPolyDef_92 (n + 1) ![f.F, f.G] (j, k) * abelianHeightsDef_288 (n + 1) v k :=
    funext fun j => hact v j
  have matrixLinearDef_1242 := logHeight_linearMap_apply_le (mvpolyPolyDef_92 (n + 1) ![f.F, f.G]) (abelianHeightsDef_288 (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at matrixLinearDef_1242
  have hm := log_height_le_lem (n + 1) core_arithmetic_eq_lem_15176
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at matrixLinearDef_1242
  push_cast at hm
  unfold logHeightMvpolyPolyDef
  linarith

theorem IsCoreArithmeticEqPred1496 (h4 : AbelianHeightsNs16.PolynomialRingsNs1868) (h0 : AbelianHeightsNs16.MatrixLinearNs14) : AbelianHeightsNs16.CoreArithmeticNs180 := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v core_arithmetic_eq_lem_15176
  have hL := sum_le_lem_4 h4 h0 n f v core_arithmetic_eq_lem_15176
  have hU := IsAbsPropPred h0 n f v core_arithmetic_eq_lem_15176
  have h_lt_hyp_1466 : 0 ≤ logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_finrank_log_le_lem_8 : AbelianHeightsNs16.matrix_linear_le_lem_4 f = finrank ℚ K + logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] := rfl
  have val_fld_1682 : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := by positivity
  rw [log_height_finrank_log_le_lem_8, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_le_lem_1142, mul_nonneg h_lt_hyp_1466 core_arithmetic_le_lem_1142, mul_nonneg core_arithmetic_exists_lem_828 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142),
      mul_nonneg h_lt_hyp_1466 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142), mul_le_mul_of_nonneg_left val_fld_1682 core_arithmetic_exists_lem_828]
  · nlinarith [mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_le_lem_1142, mul_nonneg h_lt_hyp_1466 core_arithmetic_le_lem_1142, mul_nonneg core_arithmetic_exists_lem_828 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142),
      mul_nonneg h_lt_hyp_1466 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142), mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 core_arithmetic_exists_lem_828]

end Main
end MatrixLinearNs184.M
