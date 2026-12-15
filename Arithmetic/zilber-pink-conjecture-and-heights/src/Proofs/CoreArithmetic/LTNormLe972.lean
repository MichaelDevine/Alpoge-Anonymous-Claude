import Proofs.CoreArithmetic.LTLinIndepExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix Finset PureShimura.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {u v p q : ι → ℤ} {P : (ι → ℤ) → Prop}

variable (M) in
def norm_le_lem_972 (i : ι) (v : ι → ℤ) : ι → ℤ := v - Pi.single i ((v ᵥ* M) i)
theorem matrix_linear_eq_zero_lem_142 (i : ι) : ComplexAnalyticNs2 M (Pi.single i 1) := ⟨i, 0, .z, (sub_zero _).symm⟩
theorem core_arithmetic_eq_lem_22746 (i j : ι) (m : ι → ℤ) : Pi.single i 1 - (m + Pi.single j ((M i - m ᵥ* M) j)) = norm_le_lem_972 M j (Pi.single i 1 - m) := by
  rw [norm_le_lem_972, sub_vecMul, single_one_vecMul, sub_add_eq_sub_sub]; rfl
theorem core_arithmetic_eq_lem_682 (h : ComplexAnalyticNs2 M v) (j : ι) : ComplexAnalyticNs2 M (norm_le_lem_972 M j v) :=
  let ⟨i, m, o, e⟩ := h; ⟨i, _, o.s m j, e ▸ (core_arithmetic_eq_lem_22746 i j m).symm⟩
theorem core_arithmetic_eq_lem_19530 (a : ∀ i, P (Pi.single i 1)) (c : ∀ v i, P v → P (norm_le_lem_972 M i v)) (h : ComplexAnalyticNs2 M v) : P v := by
  obtain ⟨i, m, o, rfl⟩ := h
  induction o with
  | z => exact (sub_zero (Pi.single i 1 : ι → ℤ)).symm ▸ a i
  | s m j _ ih => exact (core_arithmetic_eq_lem_22746 i j m).symm ▸ c _ j ih
theorem artin_galois_ne_zero_lem_318 (t : ∀ i, M i i = 2) (h : ComplexAnalyticNs2 M v) : ComplexAnalyticNs2 M (-v) := core_arithmetic_eq_lem_19530 (P := fun v => ComplexAnalyticNs2 M (-v))
  (fun i => by convert core_arithmetic_eq_lem_682 (matrix_linear_eq_zero_lem_142 (M := M) i) i using 1; ext j; by_cases q : j = i <;> simp [norm_le_lem_972, q, t])
  (fun v i k => by convert core_arithmetic_eq_lem_682 k i using 1; rw [norm_le_lem_972, norm_le_lem_972, neg_vecMul, Pi.neg_apply, Pi.single_neg]; abel) h
theorem core_arithmetic_lt_lem_808 (t : ∀ i, M i i = 2) (i : ι) : norm_le_lem_972 M i (norm_le_lem_972 M i v) = v := by
  ext j; by_cases q : j = i <;> simp [norm_le_lem_972, q, t, sub_vecMul]; ring
theorem core_arithmetic_eq_lem_22156 (i : ι) : norm_le_lem_972 M i v ⬝ᵥ p = v ⬝ᵥ p - (v ᵥ* M) i * p i := by rw [norm_le_lem_972, sub_dotProduct, single_dotProduct]
theorem abs_le_lem_1870 (h : IsAbsLePred64 M p) (i : ι) : |p i| ≤ 1 := by simpa using h _ (matrix_linear_eq_zero_lem_142 i)
theorem core_arithmetic_eq_lem_14336 (h : CombinatoricsGraphAlgNs M) (s : Mᵀ = M) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ι → R}
    (e : ∀ i j, (M i j : R) * d j = M j i * d i) (i j : ι) : d j = d i :=
  (h.con {j | d j = d i} ⟨i, rfl⟩ fun a k b z => (mul_left_cancel₀ (Int.cast_ne_zero.2 z)
    ((e a b).trans (congrArg (fun x : ℤ => (x : R) * d a) (congrFun₂ s a b)))).trans k).ge trivial
variable (M) in
structure ArtinGaloisNs1176 (N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ) : Prop where
  matrix_linear_le_lem_378 : CombinatoricsGraphAlgNs M
  sym : Mᵀ = M
  pos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v
  IsSubmoduleMatrixMatrixIffPred : ∀ p, ∃ (δ : ℤ) (v : ι → ℤ), 0 < δ ∧ M *ᵥ v = δ • p
  polynomialRingsDef_124 : ∀ p q, N p q = N q p
  IsMvpolyPolyCoeffNeZeroPred : ∀ v p, N (M *ᵥ v) p = (v ⬝ᵥ p : ℤ)
theorem core_arithmetic_exists_lem_578 (h : CombinatoricsGraphAlgNs M) (s : Mᵀ = M) : ∃ N, ArtinGaloisNs1176 M N := by
  obtain ⟨d, d1, d2⟩ := h.pos
  have mvpolyPolyIdealDef_138 : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v := fun v n => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 n
    have := d2.dotProduct_mulVec_pos n
    rw [show d = fun _ => d i from funext (core_arithmetic_eq_lem_14336 h s (fun a b => by simpa using d2.1.apply b a) i), ← mulVec_mulVec,
      diagonal_const_mulVec, mulVec_smul, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left (d1 i)).1 this
  have dt : M.det ≠ 0 := fun z => let ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 z; by simpa [e] using mvpolyPolyIdealDef_138 v n
  have cm : ∀ p q, p ⬝ᵥ adjugate M *ᵥ q = q ⬝ᵥ adjugate M *ᵥ p := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, adjugate_transpose, s, dotProduct_comm]
  refine ⟨LinearMap.mk₂ ℤ (fun p q => (p ⬝ᵥ adjugate M *ᵥ q : ℤ) / M.det) (by simp [add_div]) (fun c m n => by
    rw [smul_dotProduct]; simp [mul_div_assoc]) (by simp [mulVec_add, add_div]) (fun c m n => by
    rw [mulVec_smul, dotProduct_smul]; simp [mul_div_assoc]), h, s, mvpolyPolyIdealDef_138, fun p => ⟨_, M.det • adjugate M *ᵥ p,
    mul_self_pos.2 dt, by rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mul_smul]⟩,
    fun p q => congrArg (fun x : ℤ => (x : ℚ) / M.det) (cm p q), fun v p => ?_⟩
  rw [LinearMap.mk₂_apply, cm, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_comm, smul_eq_mul,
    Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 dt)]
variable (M) in
def IsPolynomialRingsExistsPred124 (a b : ℤ) : Prop := ∃ (θ : ι → ℤ) (Y : ι → ι → ℤ), θ ⬝ᵥ M *ᵥ θ = 2 ∧
  ∀ i, 1 ≤ θ i ∧ (θ i = 1 → M *ᵥ Y i = (12 : ℤ) • Pi.single i 1 ∧ a ≤ Y i i ∧ Y i i ≤ b)

namespace ArtinGaloisNs1176
variable {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} (h : ArtinGaloisNs1176 M N)
include h
theorem polynomial_rings_eq_lem_7108 (v : ι → ℤ) : v ᵥ* M = M *ᵥ v := by rw [← mulVec_transpose, h.sym]
theorem supp_coeff_eq_lem_16 (u v : ι → ℤ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by rw [dotProduct_mulVec, h.polynomial_rings_eq_lem_7108, dotProduct_comm]
theorem row (i : ι) : M *ᵥ Pi.single i 1 = M i := by rw [← h.polynomial_rings_eq_lem_7108, single_one_vecMul]; rfl
theorem core_arithmetic_ne_zero_lem_186 (v p : ι → ℤ) : N p (M *ᵥ v) = (v ⬝ᵥ p : ℤ) := (h.polynomialRingsDef_124 _ _).trans (h.IsMvpolyPolyCoeffNeZeroPred v p)
theorem core_arithmetic_lt_lem_222 (n : p ≠ 0) : 0 < N p p := by
  obtain ⟨δ, v, d, e⟩ := h.IsSubmoduleMatrixMatrixIffPred p
  have a := h.IsMvpolyPolyCoeffNeZeroPred v (M *ᵥ v)
  have b : (0 : ℚ) < (v ⬝ᵥ M *ᵥ v : ℤ) := Int.cast_pos.2 (h.pos v fun z => smul_ne_zero d.ne' n (by rw [← e, z, mulVec_zero]))
  rw [← a, e, map_smul, map_smul, LinearMap.smul_apply] at b
  exact (smul_pos_iff_of_pos_left d).1 ((smul_pos_iff_of_pos_left d).1 b)
theorem mvpoly_poly_eq_lem_20 (n : N p p ≤ 0) : p = 0 := by_contra fun z => (h.core_arithmetic_lt_lem_222 z).not_ge n
theorem polynomial_rings_eq_lem_2 (p : ι → ℤ) : 0 ≤ N p p := le_of_not_gt fun n => by simp [h.mvpoly_poly_eq_lem_20 n.le] at n
theorem cont_measurable_norm_eq_lem (a b : ℤ) (p q : ι → ℤ) : N (a • p + b • q) (a • p + b • q) = a ^ 2 * N p p + 2 * a * b * N p q + b ^ 2 * N q q := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.polynomialRingsDef_124 q p]
  simp only [zsmul_eq_mul]
  ring
theorem core_arithmetic_eq_lem_114 (a : v ⬝ᵥ M *ᵥ v = 2) : N (p - (v ⬝ᵥ p) • M *ᵥ v) (p - (v ⬝ᵥ p) • M *ᵥ v) = N p p := by
  have := h.cont_measurable_norm_eq_lem 1 (-(v ⬝ᵥ p)) p (M *ᵥ v)
  rw [one_smul, neg_smul, ← sub_eq_add_neg, h.IsMvpolyPolyCoeffNeZeroPred, h.core_arithmetic_ne_zero_lem_186, a] at this
  rw [this]; push_cast; ring
theorem complexAnalyticDef_42 (i : ι) : Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single i 1 = 2 := by rw [h.row, single_dotProduct, h.matrix_linear_le_lem_378.two, one_mul]
theorem core_arithmetic_eq_lem_21658 (i : ι) : v ⬝ᵥ (p - p i • M i) = norm_le_lem_972 M i v ⬝ᵥ p := by
  rw [core_arithmetic_eq_lem_22156, dotProduct_sub, dotProduct_smul, ← h.row, h.supp_coeff_eq_lem_16, single_dotProduct, h.polynomial_rings_eq_lem_7108, one_mul, smul_eq_mul, mul_comm]
theorem matrixMatrixDef_4 (i : ι) (u v : ι → ℤ) : norm_le_lem_972 M i u ⬝ᵥ M *ᵥ norm_le_lem_972 M i v = u ⬝ᵥ M *ᵥ v := by
  nth_rw 2 [← core_arithmetic_lt_lem_808 (v := u) h.matrix_linear_le_lem_378.two i]
  rw [← h.core_arithmetic_eq_lem_21658 (v := norm_le_lem_972 M i u), ← h.row, ← mulVec_smul, ← mulVec_sub, ← Pi.single_smul, smul_eq_mul, mul_one, ← h.polynomial_rings_eq_lem_7108 v]; rfl
theorem core_arithmetic_lt_lem_548 (r : ComplexAnalyticNs2 M v) : v ⬝ᵥ M *ᵥ v = 2 := core_arithmetic_eq_lem_19530 (P := fun v => v ⬝ᵥ M *ᵥ v = 2) h.complexAnalyticDef_42 (fun v i k => (h.matrixMatrixDef_4 i v v).trans k) r
theorem matrix_linear_eq_lem_7858 (n : N p p < 2) : IsAbsLePred64 M p := fun v r => by
  have := (h.polynomial_rings_eq_lem_2 _).trans_eq (h.cont_measurable_norm_eq_lem 2 (-(v ⬝ᵥ p)) p (M *ᵥ v))
  rw [h.IsMvpolyPolyCoeffNeZeroPred, h.core_arithmetic_ne_zero_lem_186, h.core_arithmetic_lt_lem_548 r] at this
  have k : (v ⬝ᵥ p) ^ 2 < 2 ^ 2 := by rify; qify at this; exact_mod_cast (by push_cast at this; linarith : ((v ⬝ᵥ p : ℤ) : ℚ) ^ 2 < 4)
  exact Int.lt_add_one_iff.1 (abs_lt_of_sq_lt_sq k zero_le_two)
theorem IsCoreArithmeticEqPred2 (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : 2 ≤ u ⬝ᵥ M *ᵥ v) : u = v := by_contra fun n => by
  have := h.pos _ (sub_ne_zero.2 n)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h.supp_coeff_eq_lem_16 v u] at this
  omega
theorem core_arithmetic_eq_lem_9458 (a : u ⬝ᵥ M *ᵥ u = 2) (b : v ⬝ᵥ M *ᵥ v = 2) (c : u ⬝ᵥ M *ᵥ v ≤ -2) : -u = v :=
  h.IsCoreArithmeticEqPred2 (by simpa [mulVec_neg] using a) b (by rw [neg_dotProduct]; omega)
theorem abs_sum_eq_lem (a : v ⬝ᵥ M *ᵥ v = 2) : ComplexAnalyticNs2 M v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (M *ᵥ v) i)
    (sum_const_zero.trans_lt (two_pos.trans_eq a.symm))
  by_cases q : 2 ≤ (M *ᵥ v) i
  · exact h.IsCoreArithmeticEqPred2 (h.complexAnalyticDef_42 i) a (by simpa using q) ▸ matrix_linear_eq_zero_lem_142 i
  by_cases q' : (M *ᵥ v) i ≤ -2
  · exact h.core_arithmetic_eq_lem_9458 (h.complexAnalyticDef_42 i) a (by simpa using q') ▸ artin_galois_ne_zero_lem_318 h.matrix_linear_le_lem_378.two (matrix_linear_eq_zero_lem_142 i)
  have l : (norm_le_lem_972 M i v i).natAbs < (v i).natAbs := by
    rw [norm_le_lem_972, Pi.sub_apply, Pi.single_eq_same, h.polynomial_rings_eq_lem_7108]
    obtain k | k | k : (M *ᵥ v) i = 1 ∨ (M *ᵥ v) i = 0 ∨ (M *ᵥ v) i = -1 := by omega
    all_goals rw [k] at p ⊢; omega
  refine core_arithmetic_lt_lem_808 (v := v) h.matrix_linear_le_lem_378.two i ▸ core_arithmetic_eq_lem_682 (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, l⟩) ((h.matrixMatrixDef_4 i v v).trans a) rfl) i
  by_cases k : j = i
  exacts [k ▸ l.le, by simp [norm_le_lem_972, k]]
theorem core_arithmetic_prop_lem_2778 (c : ∀ v i, P v → P (norm_le_lem_972 M i v)) {i : ι} (a : P (Pi.single i 1)) (r : ComplexAnalyticNs2 M v) : P v := by
  refine core_arithmetic_eq_lem_19530 (fun j => (h.matrix_linear_le_lem_378.con {j | P (Pi.single j 1)} ⟨i, a⟩ fun i a j z => ?_).ge trivial) c r
  by_cases d : i = j
  · exact d ▸ a
  have k : ∀ i j, i ≠ j → M i j ≤ -1 → M i j = -1 := fun i j d l => by_contra fun n => by
    simpa [d] using congrFun (h.core_arithmetic_eq_lem_9458 (h.complexAnalyticDef_42 i) (h.complexAnalyticDef_42 j) (by rw [h.supp_coeff_eq_lem_16, h.row, single_dotProduct]; omega)) i
  have := det_eq_lem_244 h.matrix_linear_le_lem_378 d z
  refine (congrArg P (funext fun l => ?_)).mp (c _ i (c _ j a))
  simp only [norm_le_lem_972, sub_vecMul, single_vecMul, Pi.sub_apply, Pi.smul_apply, row_apply, h.matrix_linear_le_lem_378.two, k i j d this.1,
    k j i (Ne.symm d) this.2, Pi.single_apply, smul_eq_mul]
  split_ifs <;> omega
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (c : ∀ p i, P (p - p i • M i) → P p) (a : ∀ p, IsAbsLePred64 M p → 0 ≤ p → P p) (m : IsAbsLePred64 M p) : P p := by
  obtain ⟨δ, ρ, d, e⟩ := h.IsSubmoduleMatrixMatrixIffPred 1
  induction k : (∑ i, |ρ i| - ρ ⬝ᵥ p).toNat using Nat.strong_induction_on generalizing p with | _ n ih => ?_
  by_cases z : 0 ≤ p
  · exact a p m z
  obtain ⟨i, l⟩ := not_forall.1 z
  have m' : IsAbsLePred64 M (p - p i • M i) := fun v r => h.core_arithmetic_eq_lem_21658 i ▸ m _ (core_arithmetic_eq_lem_682 r i)
  have b : ρ ⬝ᵥ (p - p i • M i) ≤ ∑ i, |ρ i| := sum_le_sum fun j _ => (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (abs_le_lem_1870 m' j)))
  refine c p i (ih _ ?_ m' rfl)
  have := mul_neg_of_pos_of_neg d (not_le.1 l)
  rw [h.core_arithmetic_eq_lem_21658, core_arithmetic_eq_lem_22156, h.polynomial_rings_eq_lem_7108, e, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at b ⊢
  omega
theorem ArtinGaloisStruct2 {a b : ℤ} (t : IsPolynomialRingsExistsPred124 M a b) (m : IsAbsLePred64 M p) : N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b := by
  obtain ⟨θ, Y, t1, t2⟩ := t
  refine h.matrix_linear_prop_of_mvpoly_poly_lem_2 (P := fun p => N p p = 0 ∨ a ≤ 12 * N p p ∧ 12 * N p p ≤ b) (fun p i k => ?_) (fun p m z => ?_) m
  · have := h.core_arithmetic_eq_lem_114 (p := p) (h.complexAnalyticDef_42 i)
    rw [single_dotProduct, one_mul, h.row] at this
    exact this ▸ k
  refine (em (p = 0)).imp (fun e => by simp [e]) fun n => ?_
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have l := (abs_le.1 (m θ (h.abs_sum_eq_lem t1))).2
  have g : ∀ j, p j ≤ θ j * p j := fun j => le_mul_of_one_le_left (z j) (t2 j).1
  have p1 : p i = 1 := (abs_le.1 (abs_le_lem_1870 m i)).2.antisymm ((z i).lt_of_ne' n)
  obtain rfl : p = Pi.single i 1 := funext fun j => by
    by_cases q : j = i
    · rw [q, p1, Pi.single_eq_same]
    · have := (add_le_sum (f := fun j => θ j * p j) (fun j _ => (z j).trans (g j)) (mem_univ j) (mem_univ i) q).trans l
      rw [Pi.single_eq_of_ne q]
      exact le_antisymm (by linarith [g i, g j]) (z j)
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := (t2 i).2 (le_antisymm (by simpa using l) (t2 i).1)
  have := h.IsMvpolyPolyCoeffNeZeroPred (Y i) (Pi.single i 1)
  rw [core_arithmetic_le_lem_1694, map_smul, LinearMap.smul_apply, zsmul_eq_mul, dotProduct_single, mul_one, Int.cast_ofNat] at this
  rw [this]; exact_mod_cast y2
theorem core_arithmetic_ne_zero_lem_84 (ϖ m : ι → ℤ) (i : ι) : ϖ - (m + Pi.single i ((ϖ - m ᵥ* M) i)) ᵥ* M = ϖ - m ᵥ* M - (ϖ - m ᵥ* M) i • M i := by
  rw [add_vecMul, single_vecMul, sub_add_eq_sub_sub]; rfl
theorem core_arithmetic_eq_lem_7544 (t : CoreArithmeticNs6 M q p) (n : p ≠ 0) : IsAbsLePred64 Mᵀ q := fun v r => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  simpa using h.core_arithmetic_prop_lem_2778 (P := fun v => ∀ m, AbsVariant M q m → |v ⬝ᵥ (q - m ᵥ* M)| ≤ 1) (i := i) (fun v j k m o => by
    rw [← h.core_arithmetic_eq_lem_21658, ← h.core_arithmetic_ne_zero_lem_84]; exact k _ (o.s m j)) (fun m o => by
    have a := t _ _ (o.s m i) o
    have b := t _ _ o (o.s m i)
    rw [add_sub_cancel_left, single_dotProduct] at a
    rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at b
    rw [single_dotProduct, one_mul]
    exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs n)).trans ((abs_mul _ _).symm.trans_le (abs_le'.2 ⟨a, b⟩)))
    (h.sym ▸ r) 0 .z
end ArtinGaloisNs1176

end PureShimura.LT
