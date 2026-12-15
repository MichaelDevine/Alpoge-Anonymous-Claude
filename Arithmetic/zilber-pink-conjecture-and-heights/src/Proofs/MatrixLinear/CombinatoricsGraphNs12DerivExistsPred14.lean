import Proofs.MatrixLinear.MatrixLinearNs1520CardLeMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix Finset MatrixLinearNs2200 MatrixLinearNs1520
open L (matrix_eq_lem_1910 matrix_linear_eq_lem_4996 matrix_linear_eq_zero_lem_1314 sum_eq_zero_lem_176 matrixDef_478)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) {e : CoreArithmeticNs1920 n K} {s y : IsPolynomialRingsEqPred490 n K} {i : ℤ}
  {k β : Fin R.m}

theorem IsDerivExistsPred14 (a b c : IsPolynomialRingsEqPred490 n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [matrix_linear_eq_lem_4996, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem polynomial_rings_lt_lem_158 (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := coeff_iff_lem_68.2 (by rw [(R.norm_le_of_matrix_abs_lem_2 s t).1 y m, Int.cast_zero, zero_smul])
theorem IsMvpolyPolyLtPred (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := coeff_iff_lem_68.2 (h ▸ ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).1)
theorem sum_prop_of_coeff_lem (t : s ∈ T) {c : ℕ} : MatrixLinearNs2588 L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.matrix_linear_iff_of_submodule_lem_24 k).1 ((R.matrix_linear_iff_of_submodule_lem_24 k).2.1.symm.trans (MatrixLinearNs1282.matrix_linear_eq_of_abs_lem_14 z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => matrix_linear_eq_zero_lem_728 R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => convex_measure_mem_lem_12 R _ (le_biSup (wt L s) (i := 0) (by simp) (polynomial_rings_lt_lem_158 R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (IsMvpolyPolyLtPred R t b)⟩
theorem matrix_linear_eq_lem_3254 (h : CoreArithmeticNs3798 L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ matrixDef_478 L K)) inf_le_left fun b y m => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem matrix_linear_le_of_matrix_lem_2 (h : CoreArithmeticNs3798 L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem convexMeasureDef_830 (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem coreArithmeticDef_2748 (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure PolynomialRingsNs2228 (e : CoreArithmeticNs1920 n K) : Prop where
  matrix_linear_le_lem_2338 : CoreArithmeticNs3798 L e
  sl : R.PolynomialRingsNs1906 e
  complexAnalyticDef_58 : MatrixLinearNs2828 R e
  matrix_linear_eq_lem_8260 : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.matrix_linear_eq_lem_8260 k) = R.z (R.matrix_linear_eq_lem_8260 k) ∧ MatrixLinearNs2588 L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.matrix_linear_eq_lem_8260 k → |R.A k j| ≤ 1
open Classical in
def H (e : CoreArithmeticNs1920 n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : CoreArithmeticNs1920 n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem coreArithmeticDef_2596 : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem card_le_lem_10 : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (MatrixLinearNs1520.card R))
theorem matrix_linear_le_lem_342 (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, coreArithmeticDef_2596.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ card_le_lem_10)⟩
variable [CharZero K] (h : PolynomialRingsNs2228 R e)
theorem CombinatoricsGraphNs1064 (k j : Fin R.m) : R.A (R.matrix_linear_eq_lem_8260 k) j = -R.A k j ∧ R.A j (R.matrix_linear_eq_lem_8260 k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← coreArithmeticDef_2748, ← coreArithmeticDef_2748, MatrixLinearNs932.c, matrix_linear_eq_zero_lem_1518, matrix_eq_lem_1910, map_neg, MatrixLinearNs932.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← coreArithmeticDef_2748, ← coreArithmeticDef_2748, ((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R j)).2 k).2])⟩
include h
theorem PolynomialRingsNs2228.IsMvpolyPolyCoeffNeZeroPred (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.complexAnalyticDef_58.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := submodule_matrix_mem_lem_16 R k y
  rw [← w, mulVec_mulVec, matrix_linear_eq_zero_of_det_lem R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, matrix_linear_eq_lem_562 R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem PolynomialRingsNs2228.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (sumDef_200 : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) sumDef_200 ((coeff_iff_lem_68.1 m).symm.trans
      ((R.norm_le_of_matrix_abs_lem_2 s t).1 y (convex_measure_mem_lem_12 R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.IsMvpolyPolyCoeffNeZeroPred w o, fun s t i j m q => by_contra fun z => o (matrix_linear_eq_zero_lem_728 R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem PolynomialRingsNs2228.polynomial_rings_exists_lem_12 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.matrix_linear_le_lem_2338.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [matrix_eq_lem_1910, ((R.norm_le_of_matrix_abs_lem_2 _ (h.complexAnalyticDef_58.1 s t)).2 k).1, matrix_eq_lem_1910 (R.z k), ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.matrix_linear_iff_of_submodule_lem_24 k).1 this
omit [CharZero K] in
theorem PolynomialRingsNs2228.coeff_eq_lem_2 (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := matrix_eq_lem_776 fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact artinGaloisDef_8 R h.complexAnalyticDef_58 (LinearMap.ker (ad L K s).mulVecLin) (R.norm_le_of_matrix_abs_lem_2 s t).1
    (fun k w => ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem PolynomialRingsNs2228.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.matrix_linear_eq_lem_8260 β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [IsDerivExistsPred14, ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).1, ((R.norm_le_of_matrix_abs_lem_2 s t).2 β).1, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.norm_le_of_matrix_abs_lem_2 s t).1 _
      (convex_measure_mem_lem_12 R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.norm_le_of_matrix_abs_lem_2 s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((core_arithmetic_eq_lem_60 R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.IsMvpolyPolyCoeffNeZeroPred (matrix_linear_le_of_matrix_lem_2 h.matrix_linear_le_lem_2338 w w') z⟩
theorem PolynomialRingsNs2228.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.matrix_linear_eq_lem_8260 β := fun q => by rw [q, (CombinatoricsGraphNs1064 β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.matrix_linear_iff_of_submodule_lem_24 k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R β)).2 k).1, coreArithmeticDef_2748, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.matrix_linear_eq_lem_8260 β)) *ᵥ R.z k = -R.z k := by rw [IsDerivExistsPred14, o, mulVec_zero, add_zero, ← c, MatrixLinearNs932.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.matrix_linear_eq_lem_8260 β w).1 d fun q => by rw [q, matrix_linear_eq_zero_lem_1518, (R.co β).2.1] at a; omega)
  rw [IsDerivExistsPred14, b, ← MatrixLinearNs932.c, IsDerivExistsPred14, c, ((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R β)).2 _).1, ((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R β)).2 _).2, IsCoreArithmeticEqPred2, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.matrix_linear_eq_lem_8260 β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem PolynomialRingsNs2228.norm_le_lem_972 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.matrix_linear_eq_lem_8260 k, fun s t => by rw [((R.norm_le_of_matrix_abs_lem_2 s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.matrix_linear_eq_lem_8260 k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.matrix_linear_eq_lem_8260 β)
  · exact ⟨β, fun s t => by rw [((R.norm_le_of_matrix_abs_lem_2 s t).2 β).2, (CombinatoricsGraphNs1064 β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.matrix_linear_eq_lem_8260 β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.matrix_linear_eq_lem_8260 β w).1 (by rw [(CombinatoricsGraphNs1064 β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.norm_le_of_matrix_abs_lem_2 s t).2 β).2]; push_cast; ring, q.2⟩
theorem PolynomialRingsNs2228.sum_eq_lem_20 (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.norm_le_lem_972 w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← coreArithmeticDef_2748, a j _ (convexMeasureDef_830 R β), coreArithmeticDef_2748, IsCoreArithmeticEqPred2]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => coreArithmeticDef_2596.2 (b j (coreArithmeticDef_2596.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem PolynomialRingsNs2228.derivSumDef (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, matrix_eq_lem_1910 y, neg_eq_zero]
  obtain v | v := h.matrix_linear_le_lem_2338.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, matrix_linear_le_of_matrix_lem_2 h.matrix_linear_le_lem_2338 (by rw [mulVec_mulVec, h.matrix_linear_le_lem_2338.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.matrix_linear_le_lem_2338.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [IsDerivExistsPred14, z β p, sum_eq_zero_lem_176, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [matrix_eq_lem_1910, matrix_eq_lem_1910 _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine artinGaloisDef_8 R h.complexAnalyticDef_58 (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [matrix_eq_lem_1910 _ s, ((R.norm_le_of_matrix_abs_lem_2 s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.matrix_linear_iff_of_submodule_lem_24 k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [matrix_eq_lem_1910, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, matrix_linear_le_of_matrix_lem_2 h.matrix_linear_le_lem_2338 w' (h.matrix_linear_eq_lem_8260 β w').1⟩).2 β ⟨w', o⟩
    rw [((R.norm_le_of_matrix_abs_lem_2 _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((IsCoreArithmeticEqPred2 R β).symm.trans z)) (R.matrix_linear_iff_of_submodule_lem_24 β).1
theorem PolynomialRingsNs2228.card_iff_lem_18 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.derivSumDef (β := β) (fun j => j = k ∨ j = R.matrix_linear_eq_lem_8260 k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← matrix_linear_eq_zero_lem_1518 R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, matrix_linear_eq_zero_lem_1518]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (matrix_linear_eq_lem_3254 h.matrix_linear_le_lem_2338
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.matrix_linear_le_lem_2338.1]) (h.coeff_eq_lem_2 t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.norm_le_of_matrix_abs_lem_2 x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem PolynomialRingsNs2228.top {μ a : IsPolynomialRingsEqPred490 n K} (t : μ ∈ T) (z : MatrixLinearNs2588 L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (sum_prop_of_coeff_lem R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (matrix_linear_eq_lem_3254 h.matrix_linear_le_lem_2338 (by rw [mulVec_mulVec, h.matrix_linear_le_lem_2338.1]) (h.coeff_eq_lem_2 (h.complexAnalyticDef_58.1 μ t) fun k p => by
        rw [h.polynomial_rings_exists_lem_12 p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (convexMeasureDef_830 R β)), by
    rw [mulVec_sub, mulVec_smul, MatrixLinearNs932.c, matrix_linear_le_of_matrix_lem_2 h.matrix_linear_le_lem_2338 w (h.matrix_linear_eq_lem_8260 β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.norm_le_lem_972 w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, coreArithmeticDef_2748, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.sum_eq_lem_20 w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (matrix_linear_le_lem_342 w).1)
  nlinarith
theorem PolynomialRingsNs2228.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    MatrixLinearNs2588 L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (matrix_linear_le_lem_342 (coreArithmeticDef_2596.1 m)).1 (matrix_linear_le_lem_342 (coreArithmeticDef_2596.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (convexMeasureDef_830 R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, coreArithmeticDef_2748, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, MatrixLinearNs932.c, matrix_linear_le_of_matrix_lem_2 h.matrix_linear_le_lem_2338 (coreArithmeticDef_2596.1 m) (h.matrix_linear_eq_lem_8260 β (coreArithmeticDef_2596.1 m)).1], (sum_prop_of_coeff_lem R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (matrix_linear_le_lem_342 p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact card_le_lem_10
  · rw [← h.sum_eq_lem_20 p g a, mul_assoc, ← h.sum_eq_lem_20 p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.sum_eq_lem_20 (coreArithmeticDef_2596.1 m) (convexMeasureDef_830 R k) (coreArithmeticDef_2748 R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : MatrixLinearNs1186 := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d matrix_linear_le_lem_2338 sl t z o ta a0 matrix_linear_eq_lem_13958 norm_abs_le_lem_50 => by
  have := (core_arithmetic_eq_lem_20068 n n L L K T R e e e d d ⟨matrix_linear_le_lem_2338, matrix_linear_le_lem_2338, matrix_linear_le_lem_2338.1, rfl, fun a => (matrix_linear_le_lem_2338.2.2.1 _ (by rw [mulVec_mulVec, matrix_linear_le_lem_2338.1])).symm⟩ sl).2.2
  have h : PolynomialRingsNs2228 R e := ⟨matrix_linear_le_lem_2338, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨matrix_linear_le_lem_2338.1, matrix_linear_le_lem_2338.2.1, fun a w => ⟨matrix_linear_le_lem_2338.2.2.1 a w, matrix_linear_eq_lem_3254 matrix_linear_le_lem_2338 w⟩⟩
  choose v _ q using (sum_prop_of_coeff_lem R ta).1 norm_abs_le_lem_50
  obtain ⟨x, core_arithmetic_eq_lem_9912, u, ex, artin_galois_le_lem_2710, ⟨k, w, h_exists_hyp_138⟩, matrixLinearDef_510⟩ := h.top t z o ta q
  have matrix_linear_eq_lem_8260 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.matrix_linear_eq_lem_8260 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := A
    have m := IsMvpolyPolyLtPred R ta (matrix_linear_eq_lem_4104 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨matrix_linear_eq_lem_13958, b, b, h.coeff_eq_lem_2 (sub_mem core_arithmetic_eq_lem_9912 (h.complexAnalyticDef_58.1 x core_arithmetic_eq_lem_9912)) fun k p => by rw [map_sub, h.polynomial_rings_exists_lem_12 p core_arithmetic_eq_lem_9912, sub_self], a0,
      (R.matrix_linear_iff_of_submodule_lem_24 β).1⟩, ⟨norm_abs_le_lem_50, (sum_prop_of_coeff_lem R core_arithmetic_eq_lem_9912).2 fun k => ⟨_, (artin_galois_le_lem_2710 k).1.trans (by norm_num), (artin_galois_le_lem_2710 k).2⟩, polynomial_rings_lt_lem_158 R ta core_arithmetic_eq_lem_9912, m, m⟩,
      fun y i j p p1 p2 sumDef_200 i0 => ?_, fun _ => IsMvpolyPolyLtPred R core_arithmetic_eq_lem_9912 (mvpoly_poly_eq_lem_1986 ▸ (artin_galois_le_lem_2710 β).2), False.elim⟩, ⟨ta, core_arithmetic_eq_lem_9912, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, matrix_linear_eq_lem_13958, a0, norm_abs_le_lem_50⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => submodule_le_lem_150 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 sumDef_200 i0
    rw [f a ta i _ p1 (q k), f x core_arithmetic_eq_lem_9912 j _ p2 (artin_galois_le_lem_2710 k).2]
    exact ⟨(artin_galois_le_lem_2710 k).1, fun _ => matrixLinearDef_510 k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b matrix_linear_eq_lem_4104 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, matrix_linear_eq_lem_4104, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.matrix_linear_eq_lem_8260 β b).1, by rw [matrix_linear_eq_lem_8260 a ta v q, matrix_linear_eq_lem_4104, neg_zero], (matrix_linear_eq_lem_8260 x core_arithmetic_eq_lem_9912 u (fun k => (artin_galois_le_lem_2710 k).2) β).trans z⟩
    have := abs_le.1 (artin_galois_le_lem_2710 β).1
    omega
  obtain ⟨β, b, matrix_linear_eq_lem_4104⟩ := h.card_iff_lem_18 w core_arithmetic_eq_lem_9912 artin_galois_le_lem_2710
  obtain ⟨g, tg, eg, convexMeasureDef_636, h_step_hyp_29786⟩ := h.mul core_arithmetic_eq_lem_9912 artin_galois_le_lem_2710
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have matrixLinearDef_936 : g ≠ 0 := fun z => mul_ne_zero N.ne' h_exists_hyp_138 (Int.cast_eq_zero.1 ((h_step_hyp_29786 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.matrix_linear_eq_lem_8260 β b
  have mvpoly_poly_eq_lem_1986 : u (R.matrix_linear_eq_lem_8260 β) = 0 := by rw [matrix_linear_eq_lem_8260 x core_arithmetic_eq_lem_9912 u fun k => (artin_galois_le_lem_2710 k).2, matrix_linear_eq_lem_4104, neg_zero]
  have mvpoly_poly_eq_lem_1066 : e *ᵥ R.c β = R.c β := matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => IsMvpolyPolyLtPred R tg (by rw [h_step_hyp_29786 k w, z, mul_zero])
  replace convexMeasureDef_636 := MatrixLinearNs1282.matrix_linear_eq_lem_10942 convexMeasureDef_636 hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [mvpoly_poly_eq_lem_1066, sub_self, sum_eq_zero_lem_176, zero_mul], matrixLinearDef_936, (R.matrix_linear_iff_of_submodule_lem_24 β).1⟩,
    ⟨convexMeasureDef_636, b'.2.1, polynomial_rings_lt_lem_158 R tg (convexMeasureDef_830 R β), z0 β b matrix_linear_eq_lem_4104, z0 _ b'.1 mvpoly_poly_eq_lem_1986⟩, fun y i j p p1 p2 sumDef_200 i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨mvpoly_poly_eq_lem_1066, IsMvpolyPolyLtPred R (convexMeasureDef_830 R β) ((R.co β).2.1 ▸ coreArithmeticDef_2748 R β β), IsMvpolyPolyLtPred R (convexMeasureDef_830 R β) (by
      rw [coreArithmeticDef_2748, (CombinatoricsGraphNs1064 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 sumDef_200 => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, convexMeasureDef_830 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr mvpoly_poly_eq_lem_1066⟩, tg, eg, matrixLinearDef_936, convexMeasureDef_636⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 sumDef_200 i0
    rw [f g tg i _ p1 (h_step_hyp_29786 k w)] at i0
    rw [f _ (convexMeasureDef_830 R β) j _ p2 (coreArithmeticDef_2748 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, matrix_linear_eq_lem_4104, mul_zero])) fun r => i0 (by rw [r, mvpoly_poly_eq_lem_1986, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 sumDef_200 i0
    rw [f g tg i _ p1 (h_step_hyp_29786 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (artin_galois_le_lem_2710 k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (matrix_linear_eq_zero_lem_728 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => convex_measure_mem_lem_12 R _ (polynomial_rings_lt_lem_158 R tg (R.dec y).1) fun k o => z0 k (h.IsMvpolyPolyCoeffNeZeroPred p o) (B k (h.IsMvpolyPolyCoeffNeZeroPred p o) ((f k o).trans z)),
      fun l => convex_measure_mem_lem_12 R _ (submodule_le_lem_150 le_rfl (polynomial_rings_lt_lem_158 R tg (R.dec y).1)) fun k o => submodule_le_lem_150 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.IsMvpolyPolyCoeffNeZeroPred p o) z).le)
          (nonpos_of_mul_nonneg_right (matrixLinearDef_510 k (h.IsMvpolyPolyCoeffNeZeroPred p o))))) (IsMvpolyPolyLtPred R tg (h_step_hyp_29786 k (h.IsMvpolyPolyCoeffNeZeroPred p o)))⟩⟩
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
