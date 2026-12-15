import Proofs.MatrixLinear.CombinatoricsGraphNs12ArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix Finset MatrixLinearNs2200 MatrixLinearNs1520
open L (MatrixLinearNs2814 matrix_eq_lem_1910 matrix_linear_eq_lem_4996 matrix_linear_eq_lem_11984 matrix_linear_eq_zero_lem_1314 matrix_linear_eq_lem_2948 matrix_eq_lem_1636)

theorem abelian_heights_eq_lem_3072 {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (IsPolynomialRingsEqPred490 n K)} {R : MatrixLinearNs932 L T} {e p : CoreArithmeticNs1920 n K}
  {s x y : IsPolynomialRingsEqPred490 n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def val_iff_lem_8 (v : Val K) (y : IsPolynomialRingsEqPred490 n K) : ℝ := ⨆ i, v.ν (y i)
theorem complex_analytic_eq_lem_622 : 0 ≤ val_iff_lem_8 v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem matrix_linear_le_lem_1894 : ConvexMeasureSitesNs v (val_iff_lem_8 v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem witt_subspace_le_of_fin_place_lem_78 (h : ConvexMeasureSitesNs v r y) (p : 0 ≤ r) : val_iff_lem_8 v y ≤ r := Real.iSup_le h p
theorem complex_analytic_iff_lem_42 (c : K) : val_iff_lem_8 v (c • y) = v.ν c * val_iff_lem_8 v y := by
  simp only [val_iff_lem_8, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem fin_place_log_lt_lem (h : y ≠ 0) : 0 < val_iff_lem_8 v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (matrix_linear_le_lem_1894 i)
theorem matrix_le_lem_142 : val_iff_lem_8 v (ad L K x *ᵥ y) ≤ val_iff_lem_8 v x * val_iff_lem_8 v y := witt_subspace_le_of_fin_place_lem_78 (MatrixLinearNs2280.suppCoeffDef (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_le_lem_10 _ complex_analytic_eq_lem_622 fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (CoreArithmeticNs3380.core_arithmetic_iff_of_matrix_lem_24 (L.c k) i j)).trans (matrix_linear_le_lem_1894 k))) matrix_linear_le_lem_1894 complex_analytic_eq_lem_622 complex_analytic_eq_lem_622) (mul_nonneg complex_analytic_eq_lem_622 complex_analytic_eq_lem_622)
theorem core_arithmetic_eq_lem_11824 (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : val_iff_lem_8 v x * val_iff_lem_8 v y ≤ r := by
  rw [val_iff_lem_8, Real.iSup_mul_of_nonneg complex_analytic_eq_lem_622]
  exact Real.iSup_le (fun j => by rw [val_iff_lem_8, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem core_arithmetic_eq_lem_17296 (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ val_iff_lem_8 v s := le_of_mul_le_mul_right (by
  rw [← complex_analytic_iff_lem_42, ← ((R.norm_le_of_matrix_abs_lem_2 s m).2 k).1]; exact matrix_le_lem_142) (fin_place_log_lt_lem (R.matrix_linear_iff_of_submodule_lem_24 k).1)
theorem sum_le_lem_1310 {ι : Type} (S : Finset ι) {f : ι → IsPolynomialRingsEqPred490 n K} (p : 0 ≤ r) (h : ∀ i ∈ S, ConvexMeasureSitesNs v r (f i)) : ConvexMeasureSitesNs v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact sum_le_lem_10 _ p fun i m => h i m j
theorem sum_mem_lem_2190 (b : ∀ k, MatrixLinearNs2280 v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : ConvexMeasureSitesNs v t y) : ConvexMeasureSitesNs v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  sum_le_lem_866 (matrix_le_lem_144 h (le_mul_of_one_le_left q p)) (sum_le_lem_1310 _ (by positivity) fun k _ => (b k).suppCoeffDef h (by positivity) q)
theorem convex_measure_eq_lem_6468 (m : g ∈ G L K) (x y : IsPolynomialRingsEqPred490 n K) : (g.1 *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (MatrixLinearNs1282.submodule_iff_lem_66.1 m).1.matrix_linear_mem_lem_2370 g.mul_inv]
def MatrixLinearNs342 (W : Submodule K (IsPolynomialRingsEqPred490 n K)) (p : CoreArithmeticNs1920 n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem MatrixLinearNs342.val_lt_lem_128 (h : MatrixLinearNs342 W p) (m : g ∈ CoreArithmeticNs2534 L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := matrix_eq_lem_776 fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := matrix_eq_lem_776 fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), core_arithmetic_iff_lem_206]
  rw [(MatrixLinearNs1282.submodule_iff_lem_66.1 m.1).1.matrix_linear_eq_lem_11628 g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem MatrixLinearNs342.matrix_linear_le_of_matrix_lem_2 (h : MatrixLinearNs342 W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    matrix_eq_lem_776 fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [matrix_linear_eq_lem_4996, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem core_arithmetic_ne_zero_lem_632 (k : Fin R.m) (a b : IsPolynomialRingsEqPred490 n K) : (R.π (R.matrix_linear_eq_lem_8260 k) *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ b = a ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← matrix_linear_eq_lem_332, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem det_ne_zero_lem_164 (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (abelian_heights_eq_lem_6 (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => matrix_linear_eq_zero_lem_728 R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem core_arithmetic_eq_of_tendsto_lem (d : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine convex_measure_mem_lem_12 R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => submodule_le_lem_150 (not_lt.1 fun l => o (z _ fun x => ?_)) (IsMvpolyPolyLtPred R m (q k))
  · have := a _ (submodule_le_lem_150 le_rfl (polynomial_rings_lt_lem_158 R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (matrix_linear_eq_zero_lem_1518 R)).sum_comp, sum_congr rfl fun k _ => core_arithmetic_ne_zero_lem_632 k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := submodule_matrix_mem_lem_16 R (R.matrix_linear_eq_lem_8260 k) x
    rw [← core_arithmetic_ne_zero_lem_632, ← w]
    exact a _ (Submodule.smul_mem _ _ (submodule_le_lem_150 (j := -u k) (by omega) (IsMvpolyPolyLtPred R m (by rw [((R.norm_le_of_matrix_abs_lem_2 s m).2 k).2, q, Int.cast_neg]))))
def IsCoreArithmeticLePred110 (R : MatrixLinearNs932 L T) (k : Fin R.m) : K := R.z (R.matrix_linear_eq_lem_8260 k) ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ R.z k
omit [CharZero K] in
theorem IsNormNormLePred (k : Fin R.m) (y : IsPolynomialRingsEqPred490 n K) : R.c k ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = R.z (R.matrix_linear_eq_lem_8260 k) ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [MatrixLinearNs932.c, matrix_eq_lem_1636, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, neg_neg]
theorem matrix_linear_eq_lem_1854 (k : Fin R.m) (y : IsPolynomialRingsEqPred490 n K) : R.c k ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = IsCoreArithmeticLePred110 R k * (ad L K y * R.π k).trace := by
  have : IsCoreArithmeticLePred110 R k • R.π k = vecMulVec (R.z k) (R.z (R.matrix_linear_eq_lem_8260 k) ᵥ* matrix_linear_mem_lem_2370 L K) := matrix_eq_lem_776 fun w => by
    obtain ⟨c, q⟩ := submodule_matrix_mem_lem_16 R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.matrix_linear_iff_of_submodule_lem_24 (R.matrix_linear_eq_lem_8260 k)).2.1, core_arithmetic_ne_zero_lem_632, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, IsCoreArithmeticLePred110]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, IsNormNormLePred]
theorem absDef_20 (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((IsCoreArithmeticEqPred2 R k).symm.trans (a _ (convexMeasureDef_830 R k)))
theorem matrix_linear_eq_lem_7724 (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← coreArithmeticDef_2748, ← coreArithmeticDef_2748, ← coreArithmeticDef_2748, a _ (convexMeasureDef_830 R j)])
variable (h : PolynomialRingsNs2228 R e)
include h
theorem PolynomialRingsNs2228.MatrixLinearNs2338 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.matrix_linear_eq_lem_8260 β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.matrix_linear_eq_lem_8260 k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.matrix_linear_eq_lem_8260 β)
  · exact .inr (.inl ⟨rfl, by rw [(CombinatoricsGraphNs1064 β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.matrix_linear_eq_lem_8260 β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, matrix_linear_eq_zero_lem_1518])⟩)
theorem PolynomialRingsNs2228.prod_eq_lem_6 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := matrix_linear_eq_lem_7724 a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.MatrixLinearNs2338 w δ
  · exact (absDef_20 fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.MatrixLinearNs2338 w k
  any_goals omega
  exact (absDef_20 fun s m => by rw [a s m, ((R.norm_le_of_matrix_abs_lem_2 s m).2 β).2, neg_add_cancel]).elim
theorem PolynomialRingsNs2228.matrixLinearDef_10 (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (CombinatoricsGraphNs1064 β β).2, (R.co β).2.1] at a; omega
  have := h.prod_eq_lem_6 w d
  omega
theorem PolynomialRingsNs2228.sum_eq_of_mvpoly_poly_lem (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.matrix_linear_eq_lem_8260 β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.matrix_linear_eq_lem_8260 β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [IsDerivExistsPred14, h.matrixLinearDef_10 (k := k) (h.matrix_linear_eq_lem_8260 β w).1 (by rw [(CombinatoricsGraphNs1064 β k).1, h.prod_eq_lem_6 w a]; norm_num), mulVec_zero, add_zero, matrix_eq_lem_1910 (R.z _), matrix_linear_eq_lem_11984, neg_mulVec,
      ((R.norm_le_of_matrix_abs_lem_2 _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.prod_eq_lem_6 w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [IsDerivExistsPred14, ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).1, ((R.norm_le_of_matrix_abs_lem_2 s t).2 β).1, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.matrix_linear_iff_of_submodule_lem_24 k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := IsMvpolyPolyLtPred22 R fun s t => ⟨_, c s t⟩
  · exact (absDef_20 fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.norm_le_of_matrix_abs_lem_2 s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem PolynomialRingsNs2228.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.sum_eq_lem_20 w (convexMeasureDef_830 R k) (coreArithmeticDef_2748 R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.sum_eq_lem_20 w' (convexMeasureDef_830 R β) (coreArithmeticDef_2748 R β)))
  have m := (matrix_linear_le_lem_342 w).1
  have m' := (matrix_linear_le_lem_342 w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.MatrixLinearNs2338 w k
  · rfl
  · rw [(CombinatoricsGraphNs1064 β β).1, (CombinatoricsGraphNs1064 β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.matrix_linear_eq_lem_8260 k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem PolynomialRingsNs2228.IsCoreArithmeticLePred110 (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : IsCoreArithmeticLePred110 R β = IsCoreArithmeticLePred110 R k :=
  h.derivSumDef (CombinatoricsGraphNs12.IsCoreArithmeticLePred110 R · = CombinatoricsGraphNs12.IsCoreArithmeticLePred110 R k) w' rfl (fun β γ a b p q => h.matrixLinearDef_10 a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := matrix_linear_eq_lem_2948 (L := L) (R.c β) (R.c γ)
    rw [IsNormNormLePred, IsNormNormLePred, ((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R γ)).2 β).1, ((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R β)).2 γ).1, coreArithmeticDef_2748, coreArithmeticDef_2748, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem PolynomialRingsNs2228.TensorLiouvilleStruct26 {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.matrix_linear_eq_lem_8260 k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.matrix_linear_eq_lem_8260 k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.norm_le_lem_972 w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← coreArithmeticDef_2748, a j _ (convexMeasureDef_830 R k), coreArithmeticDef_2748, IsCoreArithmeticEqPred2]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.MatrixLinearNs2338 w j
      exacts [by omega, o m, u1 _ _ j (h.matrix_linear_eq_lem_8260 k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.matrix_linear_eq_lem_8260 k) fun s t => by rw [a k s t, ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.matrix_linear_eq_lem_8260 k w).1 (by rwa [matrix_linear_eq_zero_lem_1518])).1
  rwa [sum_congr rfl fun β _ => (CombinatoricsGraphNs1064 k β).2, sum_neg_distrib, neg_nonneg] at this
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
