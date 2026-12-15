import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334MonoPart3
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixAbs4

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

private theorem exp_norm_le_of_matrix_lem_20 (h : (Ω.map im).PosDef) (b : MatrixStruct42 (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (IsIdealCardAbsExistsPred b l)).prod * (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := exp_norm_abs_le_lem_20 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖IsIdealCardAbsExistsPred b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, diff_exp_norm_eq_lem, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by
    positivity)).trans_eq
    (by ring)

private theorem sum_eq_lem_1484 (z : Fin g → ℂ) (b : CoreArithmeticStruct10 (Fin g) M) :
    matrixDef_362 M Ω z b =
    coreArithmeticDef_2526 b * ∑' l, wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ z)) * term Ω
      (matrixDef_680 b) l := by
  rw [matrixDef_362, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = IsIdealCardAbsExistsPred (matrixDef_680 b) l := by
    funext j; simp [IsIdealCardAbsExistsPred, matrixDef_680]
  have e' : 2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = matrixDef_856 (matrixDef_680 b).1 ⬝ᵥ matrixDef_856
      (matrixDef_680 b).2 +
      2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (matrixDef_680 b).1 i) ⬝ᵥ matrixDef_856 (matrixDef_680 b).2 := by
    simp only [dotProduct, IsIdealCardAbsExistsPred, matrixDef_856, matrixDef_680, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [coreArithmeticDef_2526, term, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, wittSubspaceDef_304]
  congr 1
  linear_combination Real.pi * I * e'

private theorem has_deriv_sum_eq_of_matrix_lem_2 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : CoreArithmeticStruct10 (Fin g) M) : HasDerivAt (fun s : ℂ => matrixDef_362 M (Ω + s • D) (z + s • w) b)
      (coreArithmeticDef_2526 b * (Real.pi * I * ∑' l,
        (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred (matrixDef_680 b) l + 2 *
        (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ w)) *
        (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ z)) * term Ω (matrixDef_680 b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_20 h (matrixDef_680 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (matrixDef_680 b) l =
      wittSubspaceDef_304 (s * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred (matrixDef_680 b) l + 2 *
        (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ w))) *
        (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ z)) * term Ω
          (matrixDef_680 b) l) := by
    simp only [term, ← matrix_linear_eq_lem_13108, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [sum_eq_lem_1484, e]
  refine (has_deriv_sum_eq_of_norm_lem_2 (lt_min one_pos (div_pos hε h0))
    (exp_abs_sum_eq_lem_6.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem deriv_eq_lem_880 (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : CoreArithmeticStruct10 (Fin g) M) (e : Bool)
    (p : matrixDef_580 g) :
      deriv (fun s : ℂ => matrixDef_362 M (Ω + s • matrixDef_632 p) z b) 0 / (2 * Real.pi * I) =
      coreArithmeticDef_2526 b * matrixDef_430 e Ω z (matrixDef_680 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ matrixDef_632 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [matrixDef_632, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (has_deriv_sum_eq_of_matrix_lem_2 h (matrixDef_632 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, matrixDef_430, matrixAbsDef_4]
  field_simp

theorem norm_eq_lem_302 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : MatrixStruct42 (Fin g)) (t : PolynomialRingsStruct196 g) :
    Summable fun l =>
      ‖matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) t * (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (IsIdealCardAbsExistsPred b l)).prod * (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_20 h b m ‖z‖
    exact (exp_abs_sum_eq_lem_6.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [matrixAbsDef_4, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [matrixAbsDef_4, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [matrixAbsDef_4]
    · simpa [matrixAbsDef_4] using key [j]
  · simpa [matrixAbsDef_4] using key [p.1.1, p.1.2]

theorem matrix_linear_eq_lem_8868 (e : Bool) (z : Fin g → ℂ) (b : MatrixStruct42 (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixDef_430 e Ω z (b + wittSubspaceDef_170 l) = wittSubspaceDef_304 ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 b
      (wittSubspaceDef_170 l)) • matrixDef_430 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, matrixDef_430, matrixDef_430, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    matrixAbsDef_4 e (IsIdealCardAbsExistsPred b n) t * (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : IsIdealCardAbsExistsPred (b + wittSubspaceDef_170 l) n = IsIdealCardAbsExistsPred b (n + l.1) := by
    funext i; simp [IsIdealCardAbsExistsPred, wittSubspaceDef_170]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + wittSubspaceDef_170 l).1 i) ⬝ᵥ matrixDef_856
    (b + wittSubspaceDef_170 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 b (wittSubspaceDef_170 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ matrixDef_856 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, wittSubspaceDef_82, matrixDef_856, wittSubspaceDef_170, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, matrix_linear_eq_lem_13108 _ (2 * _),
    sum_prod_mem_lem_124, mul_one,
    add_left_comm, matrix_linear_eq_lem_13108]
  ring

theorem matrix_linear_eq_lem_1226 (h : ComplexAnalyticNs12 P.1) (b : CoreArithmeticStruct10 (Fin g) M) :
    derivAbsDef_20 M P (.inl b) = coreArithmeticDef_2526 b • matrixDef_430 false P.1 0 (matrixDef_680 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [derivAbsDef_20, derivAbsDef_14, matrixDef_430, matrixAbsDef_4, matrixDef_668, sum_eq_lem_1484]
  · simp [derivAbsDef_20, derivAbsDef_14, matrixDef_430, matrixAbsDef_4]
  · exact deriv_eq_lem_880 h.2 0 b false p

theorem matrix_linear_eq_lem_2634 (h : ComplexAnalyticNs12 P.1) (b : CoreArithmeticStruct10 (Fin g) M) :
    derivAbsDef_20 M P (.inr b) = coreArithmeticDef_2526 b • matrixDef_430 true P.1 P.2 (matrixDef_680 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [derivAbsDef_20, derivAbsDef_14, matrixDef_430, matrixAbsDef_4, sum_eq_lem_1484]
  · have h1 := (has_deriv_sum_eq_of_matrix_lem_2 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [derivAbsDef_20, derivAbsDef_14, Sum.elim_inr, h1, matrixDef_430, matrixAbsDef_4, ite_true]
    field_simp
  · exact deriv_eq_lem_880 h.2 P.2 b true p

theorem has_deriv_sum_eq_lem_12 (h : ComplexAnalyticNs12 P.1) (b : CoreArithmeticStruct10 (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => matrixDef_362 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, derivAbsDef_20 M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := has_deriv_sum_eq_of_matrix_lem_2 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (norm_eq_lem_302 h.2 true P.2 (matrixDef_680 b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ w *
    (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ P.2)) * term P.1 (matrixDef_680 b) l) =
      ∑ j, matrixDef_430 true P.1 P.2 (matrixDef_680 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [matrixAbsDef_4, ite_true]; ring
  simp only [h3, matrix_linear_eq_lem_2634 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g M : ℕ}

private noncomputable def IsDegLePred2 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (combinatoricsGraphDef_18 v) fun i => (v i + k).natAbs ^ 2)

private theorem deg_le_lem_72 (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (IsDegLePred2 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem core_arithmetic_eq_lem_7554 (e : Bool) (b : CoreArithmeticStruct10 (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * IsIdealCardAbsExistsPred (matrixDef_680 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
      (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ if e then (coreArithmeticDef_1602 M ξ).2 else 0)) *
        term (coreArithmeticDef_1602 M ξ).1 (matrixDef_680 b) l) =
      wittSubspaceDef_304 ((fun i => 2 * (l i : ℂ) + (matrixDef_680 b).1 i) ⬝ᵥ matrixDef_856
        (matrixDef_680 b).2) *
        sumDef_510 (IsDegLePred2 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, IsDegLePred2 k v s * ξ s =
      IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ matrixSumDef M (ξ ∘ .inl) *ᵥ IsIdealCardAbsExistsPred
        (matrixDef_680 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, sum_eq_lem_772 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ (coreArithmeticDef_1602 M ξ).1 *ᵥ IsIdealCardAbsExistsPred
    (matrixDef_680 b) l =
      IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ matrixSumDef M (ξ ∘ .inl) *ᵥ IsIdealCardAbsExistsPred
        (matrixDef_680 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [coreArithmeticDef_1602, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, sumDef_510, sumDef_510, h1]
  cases e with
  | false =>
    simp only [wittSubspaceDef_304, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ (coreArithmeticDef_1602 M ξ).2) + ∑ s,
          coreArithmeticDef_618 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, coreArithmeticDef_618, coreArithmeticDef_1602, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [wittSubspaceDef_304, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem abs_eq_lem_1550 (e : Bool) (b : CoreArithmeticStruct10 (Fin g) M) (t : PolynomialRingsStruct196 g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * matrixAbsDef_4 e x t = p v) :
    CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1} (A + 2 * g) fun ξ =>
      (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
        (c * matrixDef_430 e (coreArithmeticDef_1602 M ξ).1 (if e then (coreArithmeticDef_1602 M ξ).2 else 0)
          (matrixDef_680 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have core_arithmetic_eq_lem_15176 : ∀ l i, (M : ℂ) * IsIdealCardAbsExistsPred (matrixDef_680 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [IsIdealCardAbsExistsPred, matrixDef_680, v]
    push_cast
    field_simp
  have h_abs_hyp_36 : ∀ ξ l,
    p (v l) * wittSubspaceDef_304 ((fun i => 2 * (l i : ℂ) + (matrixDef_680 b).1 i) ⬝ᵥ matrixDef_856
    (matrixDef_680 b).2) *
      sumDef_510 (IsDegLePred2 (if e then M else 0) (v l)) ξ =
      (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
        (c * (matrixAbsDef_4 e (IsIdealCardAbsExistsPred (matrixDef_680 b) l) t *
        (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred (matrixDef_680 b) l ⬝ᵥ if e then (coreArithmeticDef_1602 M ξ).2 else 0)) *
          term (coreArithmeticDef_1602 M ξ).1 (matrixDef_680 b) l))) := fun ξ l => by
    rw [mul_assoc, ← core_arithmetic_eq_lem_7554 e b (core_arithmetic_eq_lem_15176 l), ← hw _ _ (core_arithmetic_eq_lem_15176 l)]
    ring
  simp only [matrixDef_430, ← tsum_mul_left, ← h_abs_hyp_36]
  refine sum_eq_of_card_deg_lem (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((CombinatoricsGraphNs712.combinatorics_graph_eq_lem_22 (p (v l))).mul (.combinatorics_graph_eq_lem_1572 (combinatorics_graph_eq_lem_3796 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (deg_le_lem_72 _ (v l)))
  · obtain ⟨s, hs, hl⟩ := card_le_lem_1106 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ deg_le_lem_72 _ (v l) i⟩
  · simp only [h_abs_hyp_36]
    exact ((norm_eq_lem_302 hξ.2 e _ (matrixDef_680 b) t).of_norm.mul_left _).mul_left
      _

private theorem CoreArithmeticNs1942.abs_eq_lem_800 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M)
    (r : PolynomialRingsStruct48 g M)
    (t : PolynomialRingsStruct196 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * matrixAbsDef_4 r.isRight x t = p v) :
    CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
        (c * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.combinatorics_graph_eq_lem_258 r⟩
  have h2 (b : CoreArithmeticStruct10 (Fin g) M) : IsOfFinOrder (coreArithmeticDef_2526 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, abs_ne_zero_lem_282 b⟩
  cases r with
  | inl b =>
    refine (((abs_eq_lem_1550 false (s.left b) t hp hw).combinatorics_graph_eq_lem_8 (h2 (s.left b))).combinatorics_graph_eq_lem_8
      h1).congr
      fun ξ hξ => ?_
    simp only [polynomial_rings_eq_lem_4394, Sum.map_inl, matrix_linear_eq_lem_1226 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((abs_eq_lem_1550 true (s.right b) t hp hw).combinatorics_graph_eq_lem_8 (h2 (s.right b))).combinatorics_graph_eq_lem_8
      h1).congr
      fun ξ hξ => ?_
    simp only [polynomial_rings_eq_lem_4394, Sum.map_inr, matrix_linear_eq_lem_2634 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem CoreArithmeticNs1942.abs_eq_lem_94 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M)
    (r : PolynomialRingsStruct48 g M) (e : Bool) :
    CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r
        (.inl (.inl e)) := by
  have key := s.abs_eq_lem_800 hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [matrixAbsDef_4]
  simpa only [one_mul, zero_add] using key

private theorem CoreArithmeticNs1942.abs_eq_lem_1562 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M)
    (r : PolynomialRingsStruct48 g M)
    (t : PolynomialRingsStruct196 g) :
      CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
        (M ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.abs_eq_lem_800 hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [matrixAbsDef_4]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.abs_eq_lem_800 hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [matrixAbsDef_4]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.abs_eq_lem_800 hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [matrixAbsDef_4, Int.cast_mul, ← h]
      ring

theorem CoreArithmeticNs1942.card_abs_eq_lem_20 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → PolynomialRingsStruct48 g M) (u : ι → PolynomialRingsStruct196 g) :
    CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      sumDef_510 (coreArithmeticDef_618 g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)).det ^ 4) := by
  have diff_det_eq_of_matrix_lem_6 := CombinatoricsGraphNs868.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ
    else 1) * (M ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j))) fun i j =>
      s.abs_eq_lem_1562 hM (f i) (u j)
  refine (diff_det_eq_of_matrix_lem_6.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end CoreArithmeticNs2522

end
