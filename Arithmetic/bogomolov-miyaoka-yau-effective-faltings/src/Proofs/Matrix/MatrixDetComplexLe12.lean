import Proofs.MvPolynomial.MvpolyMatrixDet137
import Proofs.Convex.ConvexMatrixDetEq2

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

private theorem matrix_complex_le_of_list_lem (h : (Ω.map im).PosDef) (b : auxDef_5114 (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (aux_sym_4232 b l)).prod * (complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := norm_le_lem_176 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖aux_sym_4232 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, norm_exp_eq_of_complex_lem_7, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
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

private theorem aux_lem_18598 (z : Fin g → ℂ) (b : auxDef_246 (Fin g) M) :
    aux_sym_3667 M Ω z b =
    complexDef_561 b * ∑' l, complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ z)) * term Ω
      (auxDef_9866 b) l := by
  rw [aux_sym_3667, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = aux_sym_4232 (auxDef_9866 b) l := by
    funext j; simp [aux_sym_4232, auxDef_9866]
  have e' : 2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = complexDef_592 (auxDef_9866 b).1 ⬝ᵥ complexDef_592
      (auxDef_9866 b).2 +
      2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (auxDef_9866 b).1 i) ⬝ᵥ complexDef_592 (auxDef_9866 b).2 := by
    simp only [dotProduct, aux_sym_4232, complexDef_592, auxDef_9866, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [complexDef_561, term, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, complexExpDef_7]
  congr 1
  linear_combination Real.pi * I * e'

private theorem complex_deriv_of_matrix_lem_16 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : auxDef_246 (Fin g) M) : HasDerivAt (fun s : ℂ => aux_sym_3667 M (Ω + s • D) (z + s • w) b)
      (complexDef_561 b * (Real.pi * I * ∑' l,
        (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ D *ᵥ aux_sym_4232 (auxDef_9866 b) l + 2 *
        (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ w)) *
        (complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ z)) * term Ω (auxDef_9866 b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_of_list_lem h (auxDef_9866 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (auxDef_9866 b) l =
      complexExpDef_7 (s * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ D *ᵥ aux_sym_4232 (auxDef_9866 b) l + 2 *
        (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ w))) *
        (complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ z)) * term Ω
          (auxDef_9866 b) l) := by
    simp only [term, ← eq_of_complex_lem_1045, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [aux_lem_18598, e]
  refine (deriv_sum_of_complex_lem_5 (lt_min one_pos (div_pos hε h0))
    (exp_sum_lem_4.mul_left K) fun l s hs => ?_).const_mul _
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

private theorem complex_deriv_lem_212 (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : auxDef_246 (Fin g) M) (e : Bool)
    (p : auxDef_8359 g) :
      deriv (fun s : ℂ => aux_sym_3667 M (Ω + s • matrixComplexDef_129 p) z b) 0 / (2 * Real.pi * I) =
      complexDef_561 b * matrixComplexSumDef_10 e Ω z (auxDef_9866 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ matrixComplexDef_129 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [matrixComplexDef_129, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (complex_deriv_of_matrix_lem_16 h (matrixComplexDef_129 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, matrixComplexSumDef_10, aux_sym_5662]
  field_simp

theorem norm_of_complex_lem_15 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : auxDef_5114 (Fin g)) (t : auxDef_6132 g) :
    Summable fun l =>
      ‖aux_sym_5662 e (aux_sym_4232 b l) t * (complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (aux_sym_4232 b l)).prod * (complexExpDef_7 (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_of_list_lem h b m ‖z‖
    exact (exp_sum_lem_4.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [aux_sym_5662, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [aux_sym_5662, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [aux_sym_5662]
    · simpa [aux_sym_5662] using key [j]
  · simpa [aux_sym_5662] using key [p.1.1, p.1.2]

theorem eq_of_complex_lem_675 (e : Bool) (z : Fin g → ℂ) (b : auxDef_5114 (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexSumDef_10 e Ω z (b + aux_sym_1429 l) = complexExpDef_7 ((l.1 ⬝ᵥ l.2 : ℤ) + auxDef_850 b
      (aux_sym_1429 l)) • matrixComplexSumDef_10 e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10, matrixComplexSumDef_10, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    aux_sym_5662 e (aux_sym_4232 b n) t * (complexExpDef_7 (2 * (aux_sym_4232 b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : aux_sym_4232 (b + aux_sym_1429 l) n = aux_sym_4232 b (n + l.1) := by
    funext i; simp [aux_sym_4232, aux_sym_1429]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + aux_sym_1429 l).1 i) ⬝ᵥ complexDef_592
    (b + aux_sym_1429 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + auxDef_850 b (aux_sym_1429 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ complexDef_592 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, auxDef_850, complexDef_592, aux_sym_1429, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, eq_of_complex_lem_1045 _ (2 * _),
    aux_eq_lem_8318, mul_one,
    add_left_comm, eq_of_complex_lem_1045]
  ring

theorem aux_eq_lem_1515 (h : AuxNs628 P.1) (b : auxDef_246 (Fin g) M) :
    complexDerivDef_40 M P (.inl b) = complexDef_561 b • matrixComplexSumDef_10 false P.1 0 (auxDef_9866 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [complexDerivDef_40, complexDef_294, matrixComplexSumDef_10, aux_sym_5662, matrixComplexDef_138, aux_lem_18598]
  · simp [complexDerivDef_40, complexDef_294, matrixComplexSumDef_10, aux_sym_5662]
  · exact complex_deriv_lem_212 h.2 0 b false p

theorem aux_eq_lem_3299 (h : AuxNs628 P.1) (b : auxDef_246 (Fin g) M) :
    complexDerivDef_40 M P (.inr b) = complexDef_561 b • matrixComplexSumDef_10 true P.1 P.2 (auxDef_9866 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [complexDerivDef_40, complexDef_294, matrixComplexSumDef_10, aux_sym_5662, aux_lem_18598]
  · have h1 := (complex_deriv_of_matrix_lem_16 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [complexDerivDef_40, complexDef_294, Sum.elim_inr, h1, matrixComplexSumDef_10, aux_sym_5662, ite_true]
    field_simp
  · exact complex_deriv_lem_212 h.2 P.2 b true p

theorem complex_deriv_lem_203 (h : AuxNs628 P.1) (b : auxDef_246 (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => aux_sym_3667 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, complexDerivDef_40 M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := complex_deriv_of_matrix_lem_16 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (norm_of_complex_lem_15 h.2 true P.2 (auxDef_9866 b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ w *
    (complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ P.2)) * term P.1 (auxDef_9866 b) l) =
      ∑ j, matrixComplexSumDef_10 true P.1 P.2 (auxDef_9866 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [aux_sym_5662, ite_true]; ring
  simp only [h3, aux_eq_lem_3299 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

variable {g M : ℕ}

private noncomputable def finsuppDef_41 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (aux_sym_203 v) fun i => (v i + k).natAbs ^ 2)

private theorem aux_le_lem_9545 (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (finsuppDef_41 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem complex_lem_120 (e : Bool) (b : auxDef_246 (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * aux_sym_4232 (auxDef_9866 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
      (complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ if e then (complexDef_338 M ξ).2 else 0)) *
        term (complexDef_338 M ξ).1 (auxDef_9866 b) l) =
      complexExpDef_7 ((fun i => 2 * (l i : ℂ) + (auxDef_9866 b).1 i) ⬝ᵥ complexDef_592
        (auxDef_9866 b).2) *
        auxDef_10911 (finsuppDef_41 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, finsuppDef_41 k v s * ξ s =
      aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ aux_decl_145 M (ξ ∘ .inl) *ᵥ aux_sym_4232
        (auxDef_9866 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, sum_eq_of_complex_lem_27 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ (complexDef_338 M ξ).1 *ᵥ aux_sym_4232
    (auxDef_9866 b) l =
      aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ aux_decl_145 M (ξ ∘ .inl) *ᵥ aux_sym_4232
        (auxDef_9866 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [complexDef_338, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, auxDef_10911, auxDef_10911, h1]
  cases e with
  | false =>
    simp only [complexExpDef_7, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ (complexDef_338 M ξ).2) + ∑ s,
          finsuppDef_9 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, finsuppDef_9, complexDef_338, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [complexExpDef_7, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem of_complex_lem_966 (e : Bool) (b : auxDef_246 (Fin g) M) (t : auxDef_6132 g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * aux_sym_5662 e x t = p v) :
    AuxNs5558 {ξ | AuxNs628 (complexDef_338 M ξ).1} (A + 2 * g) fun ξ =>
      (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
        (c * matrixComplexSumDef_10 e (complexDef_338 M ξ).1 (if e then (complexDef_338 M ξ).2 else 0)
          (auxDef_9866 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have aux_sym_6589 : ∀ l i, (M : ℂ) * aux_sym_4232 (auxDef_9866 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [aux_sym_4232, auxDef_9866, v]
    push_cast
    field_simp
  have h_step_12338 : ∀ ξ l,
    p (v l) * complexExpDef_7 ((fun i => 2 * (l i : ℂ) + (auxDef_9866 b).1 i) ⬝ᵥ complexDef_592
    (auxDef_9866 b).2) *
      auxDef_10911 (finsuppDef_41 (if e then M else 0) (v l)) ξ =
      (if e then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
        (c * (aux_sym_5662 e (aux_sym_4232 (auxDef_9866 b) l) t *
        (complexExpDef_7 (2 * (aux_sym_4232 (auxDef_9866 b) l ⬝ᵥ if e then (complexDef_338 M ξ).2 else 0)) *
          term (complexDef_338 M ξ).1 (auxDef_9866 b) l))) := fun ξ l => by
    rw [mul_assoc, ← complex_lem_120 e b (aux_sym_6589 l), ← hw _ _ (aux_sym_6589 l)]
    ring
  simp only [matrixComplexSumDef_10, ← tsum_mul_left, ← h_step_12338]
  refine sum_of_complex_finset_lem (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((AuxNs4501.aux_lem_279 (p (v l))).mul (.aux_lem_8850 (aux_lem_20321 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (aux_le_lem_9545 _ (v l)))
  · obtain ⟨s, hs, hl⟩ := finset_card_le_lem_83 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ aux_le_lem_9545 _ (v l) i⟩
  · simp only [h_step_12338]
    exact ((norm_of_complex_lem_15 hξ.2 e _ (auxDef_9866 b) t).of_norm.mul_left _).mul_left
      _

private theorem AuxNs3304.of_complex_lem_465 (hM : M ≠ 0) (s : AuxNs3304 g M)
    (r : auxDef_1138 g M)
    (t : auxDef_6132 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * aux_sym_5662 r.isRight x t = p v) :
    AuxNs5558 {ξ | AuxNs628 (complexDef_338 M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
        (c * s.aux_sym_6674 (complexDef_338 M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.aux_sym_757 r⟩
  have h2 (b : auxDef_246 (Fin g) M) : IsOfFinOrder (complexDef_561 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, aux_eq_lem_14490 b⟩
  cases r with
  | inl b =>
    refine (((of_complex_lem_966 false (s.left b) t hp hw).aux_lem_195 (h2 (s.left b))).aux_lem_195
      h1).congr
      fun ξ hξ => ?_
    simp only [aux_sym_6674, Sum.map_inl, aux_eq_lem_1515 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((of_complex_lem_966 true (s.right b) t hp hw).aux_lem_195 (h2 (s.right b))).aux_lem_195
      h1).congr
      fun ξ hξ => ?_
    simp only [aux_sym_6674, Sum.map_inr, aux_eq_lem_3299 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem AuxNs3304.aux_lem_1776 (hM : M ≠ 0) (s : AuxNs3304 g M)
    (r : auxDef_1138 g M) (e : Bool) :
    AuxNs5558 {ξ | AuxNs628 (complexDef_338 M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) * s.aux_sym_6674 (complexDef_338 M ξ) r
        (.inl (.inl e)) := by
  have key := s.of_complex_lem_465 hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [aux_sym_5662]
  simpa only [one_mul, zero_add] using key

private theorem AuxNs3304.aux_lem_33408 (hM : M ≠ 0) (s : AuxNs3304 g M)
    (r : auxDef_1138 g M)
    (t : auxDef_6132 g) :
      AuxNs5558 {ξ | AuxNs628 (complexDef_338 M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then auxDef_10911 (finsuppDef_9 g M) ξ else 1) *
        (M ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.of_complex_lem_465 hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [aux_sym_5662]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.of_complex_lem_465 hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [aux_sym_5662]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.of_complex_lem_465 hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [aux_sym_5662, Int.cast_mul, ← h]
      ring

theorem AuxNs3304.det_finset_lem (hM : M ≠ 0) (s : AuxNs3304 g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → auxDef_1138 g M) (u : ι → auxDef_6132 g) :
    AuxNs5558 {ξ | AuxNs628 (complexDef_338 M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      auxDef_10911 (finsuppDef_9 g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)).det ^ 4) := by
  have aux_sym_6395 := AuxNs5558.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then auxDef_10911 (finsuppDef_9 g M) ξ
    else 1) * (M ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j))) fun i j =>
      s.aux_lem_33408 hM (f i) (u j)
  refine (aux_sym_6395.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end AuxNs4304

end
