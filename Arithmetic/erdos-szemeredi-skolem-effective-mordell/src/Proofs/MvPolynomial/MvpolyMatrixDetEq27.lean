import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.Matrix.MatrixDetComplex18
import Proofs.Matrix.MatrixComplexFinset3
import Proofs.Matrix.MatrixComplexNormEqZero3
import Proofs.Matrix.MatrixComplexNorm5

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2944

open MvPolynomial Matrix aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6656 AuxNs4304 AuxNs2315 AuxNs2092.K
open scoped Nat

variable {g M : ℕ}

theorem sum_eq_of_matrix_complex_lem_29 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    matrixComplexMultisetDef_6 s M τ 0 c = ex (aux_sym_822 (aux_sym_283 c).1 ⬝ᵥ aux_sym_822 (aux_sym_283 c).2) *
      ∑' l, (s.map fun j => aux_sym_4232 (aux_sym_283 c) l j).prod * term τ (aux_sym_283 c) l := by
  rw [matrixComplexMultisetDef_6, matrixComplexMultisetDef_5, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hu : (fun j => (((l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = aux_sym_4232 (aux_sym_283 c) l := by
    funext j
    simp [aux_sym_4232, aux_sym_283]
  have h1 : auxDef_3497 s (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) =
      (s.map fun j => aux_sym_4232 (aux_sym_283 c) l j).prod := by
    rw [auxDef_3497, ← hu]
  have h2 : aux_sym_8395 τ (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) = ex (aux_sym_822 (aux_sym_283 c).1 ⬝ᵥ aux_sym_822 (aux_sym_283 c).2) * term τ (aux_sym_283 c) l := by
    rw [aux_sym_8395, hu, term, ex, ex, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, aux_sym_4232, aux_sym_283, aux_sym_822, Pi.zero_apply, zero_add, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h1, h2]
  ring

theorem aux_lem_18887 (c : aux_sym_10374 g M) : IsOfFinOrder (ex (aux_sym_822 (aux_sym_283 c).1 ⬝ᵥ aux_sym_822 (aux_sym_283 c).2)) := by
  have h := aux_lem_20321 c 0
  convert h using 3
  funext i
  simp [aux_sym_822]

theorem complex_card_lem_12 (s : Multiset (Fin g)) (c : aux_sym_10374 g M) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (Multiset.card s + 2 * g) fun ξ =>
      (M : ℂ) ^ Multiset.card s * matrixComplexMultisetDef_6 s M (aux_decl_145 M ξ) 0 c := by
  have key := sum_of_complex_lem_14 (A := Multiset.card s) c (p := fun v => (s.map v).prod)
    (w := fun l => (s.map fun j => (M : ℂ) * aux_sym_4232 (aux_sym_283 c) l j).prod) (fun v n h => ?_) (fun v l h => ?_)
    fun Ω h => ?_
  · refine (key.aux_lem_195 (aux_lem_18887 c)).congr fun ξ _ => ?_
    rw [sum_eq_of_matrix_complex_lem_29]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc, tsum_mul_left]
    ring
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul, Multiset.card_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul ih ((h a).trans (Nat.le_add_right n 2))
  · rw [Int.cast_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [h j])
  · refine ((norm_prod_of_list_lem h.2 (aux_sym_283 c) s.toList).of_norm.mul_left ((M : ℂ) ^ Multiset.card s)).congr
      fun l => ?_
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    ring

theorem norm_card_le_of_complex_lem_2 {ι : Type} {s : Multiset ι} {f : ι → ℂ} {T : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ T) :
    ‖(s.map f).prod‖ ≤ T ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun i hi => h i (Multiset.mem_cons_of_mem hi)) (norm_nonneg _)
      ((norm_nonneg _).trans ha)

theorem complex_card_lem_2 (s : Multiset (Fin g)) :
    AuxNs4801 fun x : Fin g → ℝ => (((Multiset.card s : ℕ) : ℂ) ^ Multiset.card s)⁻¹ *
      (s.map fun j => ((x j : ℝ) : ℂ)).prod := by
  intro x
  set k := Multiset.card s
  set T := ∑ i, |x i|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖(s.map fun j => ((x j : ℝ) : ℂ)).prod‖ ≤ T ^ k := norm_card_le_of_complex_lem_2 fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  have aux_sym_6142 : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · positivity
  have h2 : T ^ k ≤ (k : ℝ) ^ k * Real.exp T := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0] using Real.one_le_exp hT
    · have hk : (0 : ℝ) < k := by exact_mod_cast h0
      have h3 : T / k ≤ Real.exp (T / k) := by linarith [Real.add_one_le_exp (T / k)]
      calc T ^ k = (k : ℝ) ^ k * (T / k) ^ k := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
        _ ≤ (k : ℝ) ^ k * Real.exp (T / k) ^ k := by gcongr
        _ = (k : ℝ) ^ k * Real.exp T := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk.ne']
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ aux_sym_6142]
  exact h1.trans h2

theorem norm_card_le_of_matrix_lem_4 {K : ℕ} (hK : 0 < K) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : AuxNs734 (1 / (K : ℝ)) Ω) :
    ‖matrixComplexMultisetDef_6 s M Ω 0 c‖ ≤ (Multiset.card s : ℝ) ^ Multiset.card s * 12 ^ (K * g) := by
  set k := Multiset.card s
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hA : AuxNs4698 K Ω := fun x => by
    have h := mul_le_mul_of_nonneg_left (h_step_54887 x) hK'.le
    rw [← mul_assoc, mul_one_div_cancel hK'.ne', one_mul] at h
    have e : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [e]
    exact h
  have hm : ∀ l : Fin g → ℤ, (0 : ℝ) ≤ matrixComplexDef_105 Ω fun i => (aux_sym_283 c).1 i + l i := fun l => by
    refine le_trans ?_ (h_step_54887 fun i => (aux_sym_283 c).1 i + l i)
    refine mul_nonneg (by positivity) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb := hA.norm_le_lem_176 (complex_card_lem_2 s) (aux_sym_283 c) hm
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, Fintype.card_fin] at hb
  have hk : ((k : ℂ)) ^ k ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (by exact_mod_cast h0.ne')
  have e : matrixComplexMultisetDef_6 s M Ω 0 c = ex (aux_sym_822 (aux_sym_283 c).1 ⬝ᵥ aux_sym_822 (aux_sym_283 c).2) * (((k : ℂ)) ^ k *
      auxDef_249 Ω (aux_sym_283 c) fun x => (((k : ℕ) : ℂ) ^ k)⁻¹ * (s.map fun j => ((x j : ℝ) : ℂ)).prod) := by
    rw [sum_eq_of_matrix_complex_lem_29, sum_eq_of_complex_lem_68]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [aux_sym_4232])
  have h0 : ‖ex (aux_sym_822 (aux_sym_283 c).1 ⬝ᵥ aux_sym_822 (aux_sym_283 c).2)‖ = 1 := by simp [norm_exp_eq_of_complex_lem_12, complex_eq_lem_224]
  rw [e, norm_mul, h0, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem det_norm_le_lem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ n ! * B ^ n := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hp : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin n, B := by gcongr with i; exact h _ _
      _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_step_12338 : ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rw [one_smul]
      exact hp σ
    · rw [Units.neg_smul, one_smul, norm_neg]
      exact hp σ
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n :=
        Finset.sum_le_sum fun σ _ => h_step_12338 σ
    _ = n ! * B ^ n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def matrixComplexDef_121 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → auxDef_3815 g M) × Fin g) (l : Fin g) : ℂ :=
  (of fun i j => matrixComplexDef τ (q.1 i) j)ᵀ.adjugate q.2 l

theorem sum_eq_of_matrix_complex_lem_19 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → auxDef_3815 g M) × Fin g) :
    mvpolyMatrixDetDef_12 τ q = ∑ l, C (matrixComplexDef_121 τ q l) * X l := by
  set A : Matrix (Fin g) (Fin g) ℂ := of fun i j => matrixComplexDef τ (q.1 i) j
  have hB : (of fun i l => C (matrixComplexDef τ (q.1 i) l) : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ)) =
      ((C : ℂ →+* MvPolynomial (Fin g) ℂ).mapMatrix Aᵀ)ᵀ := rfl
  rw [mvpolyMatrixDetDef_12, hB, updateRow_transpose, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
    ← RingHom.map_adjugate]
  rfl

theorem det_complex_of_matrix_lem_4 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → auxDef_3815 g M) × Fin g)
    (l : Fin g) : (M : ℂ) ^ (g - 1) * matrixComplexDef_121 τ q l =
      (((M : ℂ) • (of fun i j => matrixComplexDef τ (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1)).det := by
  rw [← adjugate_apply, adjugate_smul, Fintype.card_fin]
  rfl

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2944
