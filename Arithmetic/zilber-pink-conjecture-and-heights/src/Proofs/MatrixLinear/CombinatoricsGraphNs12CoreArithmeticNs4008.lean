import Proofs.MatrixLinear.CombinatoricsGraphNs12AbelianHeightsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix Finset MatrixLinearNs2200 MatrixLinearNs1520
open L (MatrixLinearNs2814 matrix_eq_lem_1910 matrix_linear_eq_zero_lem_1314 matrix_linear_eq_lem_2948)
open LinearMap (range)
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} (L' : MatrixMatrixSumStruct n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T)
  (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : IsPolynomialRingsEqPred490 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure CoreArithmeticNs4008 : Prop where
  hy : PolynomialRingsNs2228 R e
  mvpolyPolyIdealDef_138 : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  mvpolyPolySuppDef_90 : R.CoreArithmeticNs3620 v e ψ B ∧ R.CoreArithmeticNs3620 v e e B ∧ R.ArtinGaloisNs636 v ψ B ∧ ∀ k, MatrixLinearNs2280 v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * val_iff_lem_8 v (R.z k) < val_iff_lem_8 v (ψ *ᵥ R.z k) → S ^ 3 * val_iff_lem_8 v (R.z k) ≤ val_iff_lem_8 v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * val_iff_lem_8 v (R.z k) < val_iff_lem_8 v (ψ *ᵥ R.z k)
def matrix_linear_eq_lem_2192 : IsPolynomialRingsEqPred490 n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (IsPolynomialRingsEqPred490 n K) := range e.mulVecLin ⊓ lo L (matrix_linear_eq_lem_2192 v R ψ S) 0
variable {L' v R e ψ B S}
theorem convexMeasureDef_38 : k ∈ U v R ψ S ↔ S * val_iff_lem_8 v (R.z k) < val_iff_lem_8 v (ψ *ᵥ R.z k) := by simp [U]
theorem sum_mem_lem_1264 : matrix_linear_eq_lem_2192 v R ψ S ∈ T := sum_mem fun β _ => convexMeasureDef_830 R β
theorem IsIntegralExistsPred (k : Fin R.m) : R.α k (matrix_linear_eq_lem_2192 v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [matrix_linear_eq_lem_2192, map_sum, coreArithmeticDef_2748, Int.cast_sum]
theorem matrixLinearDef_44 : MatrixLinearNs2588 L (n * n) (matrix_linear_eq_lem_2192 v R ψ S) := (sum_prop_of_coeff_lem R sum_mem_lem_1264).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (MatrixLinearNs1520.card R)))), IsIntegralExistsPred k⟩
theorem matrix_linear_iff_lem_784 (h : CoreArithmeticNs3798 L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem matrix_linear_mem_lem_1124 (h : CoreArithmeticNs3798 L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (matrix_linear_iff_lem_784 h).2 (matrix_linear_le_of_matrix_lem_2 (y := w) h ((matrix_linear_iff_lem_784 h).1 a.1) ((matrix_linear_iff_lem_784 h).1 m))
  ⟨this, fun w m => ⟨this w m.1, matrix_linear_mem_lem_2660 a.2 m.2⟩⟩
variable [CharZero K]
theorem galois_mem_lem_4 (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ matrix_linear_eq_lem_2192 v R ψ S = matrix_linear_eq_lem_2192 v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [matrix_eq_lem_2548, matrix_sum_eq_lem_132]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.norm_le_of_matrix_abs_lem_2 s m).2 k).1, MatrixLinearNs1282.submodule_mem_lem_406]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.matrix_linear_iff_of_submodule_lem_24 k).1 (MatrixLinearNs1282.artin_galois_mem_lem_416 σ (z.trans (MatrixLinearNs1282.artin_galois_eq_zero_lem σ).symm))
  choose τ l w using fun k => (IsMvpolyPolyLtPred22 R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.matrix_linear_iff_of_submodule_lem_24 k).1 ((R.matrix_linear_iff_of_submodule_lem_24 k).2.1.symm.trans ((R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : IsPolynomialRingsEqPred490 n K), val_iff_lem_8 v (σ ∘ y) = val_iff_lem_8 v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ matrix_linear_eq_lem_2192 v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [matrix_linear_eq_lem_2192]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [convexMeasureDef_38, convexMeasureDef_38, ← m, ← m (ψ *ᵥ R.z k), matrix_eq_lem_2548, p, ← w, mulVec_smul, complex_analytic_iff_lem_42, complex_analytic_iff_lem_42, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.matrix_linear_eq_lem_8260 k) * l k) • R.c (τ k) := by
      rw [MatrixLinearNs932.c, b, ← w, ← w, R.inj (τ (R.matrix_linear_eq_lem_8260 k)) (R.matrix_linear_eq_lem_8260 (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.norm_le_of_matrix_abs_lem_2 _ m).2 _).2, c k s m', ((R.norm_le_of_matrix_abs_lem_2 s m').2 k).2, map_neg], mulVec_smul, matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_smul, MatrixLinearNs932.c]
    have := c k _ (convexMeasureDef_830 R k)
    rw [q, map_smul, IsCoreArithmeticEqPred2, IsCoreArithmeticEqPred2, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : CoreArithmeticNs4008 L' v R e ψ B S)
include h
theorem CoreArithmeticNs4008.TensorLiouvilleStruct26 : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨WittSubspaceNs1172, IsAbsExistsPred92, SchemesCurvesNs650⟩ := h.nu
  have S1 := WittSubspaceNs1172.trans_lt IsAbsExistsPred92
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.complexAnalyticDef_58.2 k).resolve_right fun z => (convexMeasureDef_38.1 m).not_ge (witt_subspace_le_of_fin_place_lem_78 (by
    rw [← h.mvpolyPolyIdealDef_138.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) complex_analytic_eq_lem_622)) (mul_nonneg (by positivity) complex_analytic_eq_lem_622))
  refine ⟨a, fun k => h.hy.TensorLiouvilleStruct26 (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (convexMeasureDef_38.1 m)) (convexMeasureDef_38.1 m').le (mul_nonneg (by positivity) complex_analytic_eq_lem_622) complex_analytic_eq_lem_622).trans
      (core_arithmetic_eq_lem_11824 (h.mvpolyPolySuppDef_90.1.1 k (a k m)) (by positivity))
    have q := SchemesCurvesNs650.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (IsCoreArithmeticEqPred2 R k)).ge.trans (core_arithmetic_eq_lem_17296 (convexMeasureDef_830 R k) k)).trans matrix_le_lem_142) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.sum_eq_of_mvpoly_poly_lem w q
    have a1 : v.ν l * val_iff_lem_8 v (ψ *ᵥ R.z δ) ≤ S * val_iff_lem_8 v (R.z β) * (S * val_iff_lem_8 v (R.z k)) := by
      rw [← complex_analytic_iff_lem_42, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.mvpolyPolyIdealDef_138.2, ← mulVec_mulVec, w]
      exact matrix_le_lem_142.trans (mul_le_mul (not_lt.1 (mt convexMeasureDef_38.2 b)) (not_lt.1 (mt convexMeasureDef_38.2 c)) complex_analytic_eq_lem_622 (mul_nonneg (by positivity) complex_analytic_eq_lem_622))
    have a2 : val_iff_lem_8 v (R.z k) ≤ v.ν l * (val_iff_lem_8 v (R.z (R.matrix_linear_eq_lem_8260 β)) * val_iff_lem_8 v (R.z δ)) := by
      rw [p', complex_analytic_iff_lem_42]; exact mul_le_mul_of_nonneg_left matrix_le_lem_142 (v.ν.nonneg l)
    have a3 := core_arithmetic_eq_lem_11824 (h.mvpolyPolySuppDef_90.2.1.1 β w) (by positivity)
    rw [w, (h.hy.matrix_linear_eq_lem_8260 β w).1] at a3
    have polynomial_rings_le_lem_1128 : 0 < S ^ 2 * (v.ν l * val_iff_lem_8 v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.matrix_linear_iff_of_submodule_lem_24 k).1 (by
      rw [p', z, zero_smul])) (fin_place_log_lt_lem (R.matrix_linear_iff_of_submodule_lem_24 δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (convexMeasureDef_38.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (complex_analytic_eq_lem_622 (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt IsAbsExistsPred92) polynomial_rings_le_lem_1128
    nlinarith
theorem CoreArithmeticNs4008.polynomial_rings_exists_lem_12 : e *ᵥ matrix_linear_eq_lem_2192 v R ψ S = matrix_linear_eq_lem_2192 v R ψ S := by
  rw [matrix_linear_eq_lem_2192, mulVec_sum]; exact sum_congr rfl fun β m => matrix_linear_le_of_matrix_lem_2 h.hy.matrix_linear_le_lem_2338 (h.TensorLiouvilleStruct26.1 β m) (h.hy.matrix_linear_eq_lem_8260 β (h.TensorLiouvilleStruct26.1 β m)).1
theorem CoreArithmeticNs4008.tensorLiouvilleDef_20 (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.TensorLiouvilleStruct26.2 k (h.TensorLiouvilleStruct26.1 k w)).1 w).not_ge (det_ne_zero_lem_164 sum_mem_lem_1264 IsIntegralExistsPred m.2 o)
theorem CoreArithmeticNs4008.idealSumDef : MatrixLinearNs342 (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => convex_measure_mem_lem_12 R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, submodule_le_lem_150 le_rfl (polynomial_rings_lt_lem_158 R sum_mem_lem_1264 (h.hy.complexAnalyticDef_58.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.1 j q, (R.matrix_linear_iff_of_submodule_lem_24 k).2.1, h.TensorLiouvilleStruct26.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.complexAnalyticDef_58.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, submodule_le_lem_150 (not_lt.1 (mt (h.TensorLiouvilleStruct26.2 k w).2 m)) (IsMvpolyPolyLtPred R sum_mem_lem_1264 (IsIntegralExistsPred k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.tensorLiouvilleDef_20 m), sub_zero, (matrix_linear_iff_lem_784 h.hy.matrix_linear_le_lem_2338).1 m.1]⟩
omit [CharZero K] in
theorem CoreArithmeticNs4008.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : ConvexMeasureSitesNs v s y) : ConvexMeasureSitesNs v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨WittSubspaceNs1172, IsAbsExistsPred92, -⟩ := h.nu
  have S1 := WittSubspaceNs1172.trans_lt IsAbsExistsPred92
  have := h.mvpolyPolySuppDef_90.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (core_arithmetic_eq_lem_17296 (R.dec y).1 k).trans
    (witt_subspace_le_of_fin_place_lem_78 (sum_mem_lem_2190 h.mvpolyPolySuppDef_90.2.2.2 WittSubspaceNs1172 p a) (by positivity))
  rw [mulVec_mulVec, h.mvpolyPolyIdealDef_138.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (matrix_le_lem_144 this (by gcongr)).add (sum_le_lem_1310 _ (by positivity) fun k _ => matrix_le_lem_144 matrix_linear_le_lem_1894 ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact witt_subspace_le_of_fin_place_lem_78 (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := witt_subspace_le_of_fin_place_lem_78 ((h.mvpolyPolySuppDef_90.2.2.2 k).suppCoeffDef a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := submodule_matrix_mem_lem_16 R k y
  rw [← q, complex_analytic_iff_lem_42] at this
  rw [← q, mulVec_smul, complex_analytic_iff_lem_42]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt convexMeasureDef_38.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem CoreArithmeticNs4008.sum_ne_zero_of_abs_lem (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s y → ConvexMeasureSitesNs v (S * (B * s)) (ψ *ᵥ y)) :
    MatrixLinearExpansionNs v ((B / S) ^ 2) Q (lo L (matrix_linear_eq_lem_2192 v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨WittSubspaceNs1172, IsAbsExistsPred92, -⟩ := h.nu
  have S1 := WittSubspaceNs1172.trans_lt IsAbsExistsPred92
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 IsAbsExistsPred92) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s y → ConvexMeasureSitesNs v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (matrix_linear_iff_lem_784 h.hy.matrix_linear_le_lem_2338).1 (l m), sub_sub_cancel, sum_mulVec]
    refine sum_le_lem_1310 _ (by positivity) fun k w => matrix_le_lem_144 matrix_linear_le_lem_1894 (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := witt_subspace_le_of_fin_place_lem_78 (h.mvpolyPolySuppDef_90.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := submodule_matrix_mem_lem_16 R k y
    rw [← t, mulVec_smul, complex_analytic_iff_lem_42] at this
    rw [← t, complex_analytic_iff_lem_42, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (convexMeasureDef_38.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.idealSumDef.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.idealSumDef.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using sum_le_lem_866 q (matrix_le_lem_144 (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ complex_analytic_eq_lem_622 matrix_linear_le_lem_1894
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (fin_place_log_lt_lem o) r).not_ge (witt_subspace_le_of_fin_place_lem_78 this (mul_nonneg (sq_nonneg _) complex_analytic_eq_lem_622))
theorem CoreArithmeticNs4008.matrix_linear_eq_of_ideal_lem (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, matrix_linear_eq_lem_2192 v R ψ S ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ CoreArithmeticNs2534 L (range e.mulVecLin), g ∈ CoreArithmeticNs2534 L (P v R e ψ S) → matrix_linear_eq_lem_2192 v R ψ S ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ g.1 *ᵥ x = matrix_linear_eq_lem_2192 v R ψ S ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ x := by
  have t : ∀ y, matrix_linear_eq_lem_2192 v R ψ S ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = IsCoreArithmeticLePred110 R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, matrix_linear_eq_lem_2192, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [matrix_linear_eq_lem_1854, h.hy.IsCoreArithmeticLePred110 (h.TensorLiouvilleStruct26.1 β w) (h.TensorLiouvilleStruct26.1 k m)]
  have j : MatrixLinearNs342 (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (matrix_linear_iff_lem_784 h.hy.matrix_linear_le_lem_2338).1⟩
  have b := matrix_linear_mem_lem_1124 h.hy.matrix_linear_le_lem_2338 a
  exact ⟨fun y w => by rw [t, j.matrix_linear_le_of_matrix_lem_2 b.1 (matrix_linear_mem_lem_1124 h.hy.matrix_linear_le_lem_2338 w).1, h.idealSumDef.matrix_linear_le_of_matrix_lem_2 b.2 (matrix_linear_mem_lem_1124 h.hy.matrix_linear_le_lem_2338 w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.val_lt_lem_128 p b.1, h.idealSumDef.val_lt_lem_128 q b.2]⟩
theorem CoreArithmeticNs4008.matrix_linear_prop_lem_1924 (d : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ x = 0) :
    y ∈ lo L (- -matrix_linear_eq_lem_2192 v R ψ S) (-1) := (neg_neg (matrix_linear_eq_lem_2192 v R ψ S)).symm ▸ core_arithmetic_eq_of_tendsto_lem d sum_mem_lem_1264 IsIntegralExistsPred fun x w => by
  rw [← (matrix_linear_iff_lem_784 h.hy.matrix_linear_le_lem_2338).1 m, mulVec_mulVec, ← h.hy.matrix_linear_le_lem_2338.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_2948]
  exact a _ ⟨⟨x, rfl⟩, matrix_linear_le_lem_996 (h.hy.matrix_linear_le_lem_2338.2.2.1 _ h.polynomial_rings_exists_lem_12).symm w⟩
theorem CoreArithmeticNs4008.submoduleDef_184 (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := submodule_matrix_mem_lem_16 R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.IsMvpolyPolyCoeffNeZeroPred ((matrix_linear_iff_lem_784 h.hy.matrix_linear_le_lem_2338).1 m) o⟩
  rw [← (Function.Involutive.bijective (matrix_linear_eq_zero_lem_1518 R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (core_arithmetic_ne_zero_lem_632 k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := submodule_matrix_mem_lem_16 R k x
  have b := h.hy.IsMvpolyPolyCoeffNeZeroPred ((matrix_linear_iff_lem_784 h.hy.matrix_linear_le_lem_2338).1 w.1) o
  have := a (R.c k) ⟨⟨_, matrix_linear_le_of_matrix_lem_2 h.hy.matrix_linear_le_lem_2338 b (h.hy.matrix_linear_eq_lem_8260 k b).1⟩, submodule_le_lem_150 le_rfl (polynomial_rings_lt_lem_158 R sum_mem_lem_1264 (convexMeasureDef_830 R k))⟩ _
    ⟨⟨_, b⟩, submodule_le_lem_150 (det_ne_zero_lem_164 sum_mem_lem_1264 IsIntegralExistsPred w.2 o) (IsMvpolyPolyLtPred R sum_mem_lem_1264 (IsIntegralExistsPred k))⟩
  rw [((R.norm_le_of_matrix_abs_lem_2 _ (convexMeasureDef_830 R k)).2 k).1, IsCoreArithmeticEqPred2, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem matrix_linear_eq_lem_468 {c : ℕ} {r r' : ℝ} (p : CoreArithmeticNs1252 L v c Q x r g) (l : r ≤ r') : CoreArithmeticNs1252 L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, matrix_le_lem_144 t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem matrix_linear_eq_lem_8402 (core_arithmetic_eq_lem_20068 : IsContExistsPred12) (mvpolyPolySuppDef_90 : MatrixLinearNs1840) (fa : CoreArithmeticNs1604) (un : IsArtinGaloisExistsPred586) (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) : IsArtinGaloisExistsPred400 := by
  intro n n'
  obtain ⟨c₀, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, core_arithmetic_exists_lem_338⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨matrix_linear_eq_lem_4104, d, ok⟩ := mvpoly_poly_eq_lem_1986 pd.ok.1
  replace ok := ok C₃
  have core_arithmetic_le_lem_3520 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ matrix_linear_eq_lem_4104 C₃.succ_ne_zero
  have coreArithmeticDef_2754 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ matrix_linear_eq_lem_4104 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have WittSubspaceNs1172 := matrix_linear_eq_lem_4104.trans core_arithmetic_le_lem_3520
  have tensorPower : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ WittSubspaceNs1172
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have ComplexAnalyticNs18 : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ WittSubspaceNs1172).trans_lt ComplexAnalyticNs18).le
  obtain ⟨k, kl, gp⟩ := abelian_heights_eq_lem_3072 (Sum.elim (fun k => val_iff_lem_8 v (ψ *ᵥ R.z k) / val_iff_lem_8 v (R.z k)) fun k => val_iff_lem_8 v (ψ *ᵥ R'.z k) / val_iff_lem_8 v (R'.z k)) s1
  have MatrixLinearNs2454 : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := MatrixLinearNs1520.card R; have := MatrixLinearNs1520.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have coreArithmeticDef_2286 : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace ComplexAnalyticNs18 := ComplexAnalyticNs18.trans_le coreArithmeticDef_2286
  have IsAbsExistsPred92 : B < S := (le_self_pow₀ WittSubspaceNs1172 (by omega)).trans_lt ComplexAnalyticNs18
  have S1 := WittSubspaceNs1172.trans_lt IsAbsExistsPred92
  have matrix_linear_le_lem_2338 := pd.mvpolyPolyIdealDef_138.1.1
  have G : ∀ T T' (R : MatrixLinearNs932 L T) (R' : MatrixLinearNs932 L T'), MatrixLinearNs1610 L' R v R' c b e e' ψ → (∀ k, S < val_iff_lem_8 v (ψ *ᵥ R.z k) / val_iff_lem_8 v (R.z k) →
      S ^ 3 ≤ val_iff_lem_8 v (ψ *ᵥ R.z k) / val_iff_lem_8 v (R.z k)) → CoreArithmeticNs4008 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (core_arithmetic_eq_lem_20068 n n' L L' K T R e e' ψ d (mvpoly_poly_eq_lem_1986 pd.ok.2).2.1 pd.mvpolyPolyIdealDef_138.1 pd.mvpolyPolyIdealDef_138.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.CoreArithmeticNs3620 v e φ (b ^ C₃) → R.CoreArithmeticNs3620 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans coreArithmeticDef_2754, fun s t r p q => matrix_le_lem_144 (a.2 s t r p q) (by gcongr)⟩
    have := mvpolyPolySuppDef_90 L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨matrix_linear_le_lem_2338, pd.mvpolyPolyIdealDef_138.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.mvpolyPolyIdealDef_138.1.2.2.1, pd.mvpolyPolyIdealDef_138.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => matrix_le_lem_144 (pd.IsMvpolyPolyCardExistsPred10.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => core_arithmetic_le_of_log_lem_8 (pd.IsMvpolyPolyCardExistsPred10.2.2.1 k) core_arithmetic_le_lem_3520⟩, ⟨WittSubspaceNs1172, IsAbsExistsPred92, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (fin_place_log_lt_lem (R.matrix_linear_iff_of_submodule_lem_24 k).1)).1 (gp k ((lt_div_iff₀ (fin_place_log_lt_lem (R.matrix_linear_iff_of_submodule_lem_24 k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (MatrixLinearNs1282.combinatorics_graph_le_of_fin_place_lem_2 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.mvpolyPolyIdealDef_138.1, pd.mvpolyPolyIdealDef_138.2.2, pd.mvpolyPolyIdealDef_138.2.1⟩, pd.IsMvpolyPolyCardExistsPred10.1, pd.IsMvpolyPolyCardExistsPred10.2.1, pd.IsMvpolyPolyCardExistsPred10.2.2.2.1, pd.IsMvpolyPolyCardExistsPred10.2.2.1, pd.IsMvpolyPolyCardExistsPred10.2.2.2.2.2,
    pd.IsMvpolyPolyCardExistsPred10.2.2.2.2.1⟩ fun k => gp (.inr k)
  have norm_abs_le_lem_50 : MatrixLinearNs2588 L c (matrix_linear_eq_lem_2192 v R ψ S) := MatrixLinearNs1282.matrix_linear_eq_lem_10942 matrixLinearDef_44 (by omega)
  have la := matrix_le_lem_144 ((mvpolyPolySuppDef_90 L L' K T T' R R' v b e e' ψ pd).2.2 _ sum_mem_lem_1264 norm_abs_le_lem_50) coreArithmeticDef_2754
  have la' := matrix_le_lem_144 la (le_self_pow₀ WittSubspaceNs1172 (Nat.succ_ne_zero 1))
  replace core_arithmetic_exists_lem_338 := (core_arithmetic_exists_lem_338 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).2 (matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 ((matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).1 p) ((matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).1 q))
  have sumZmodDef_22 := (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).2 h.polynomial_rings_exists_lem_12
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have IsCoreArithmeticEqPred2478 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (tensorPower (by omega)).trans ComplexAnalyticNs18.le
  have PolynomialRingsNs994 := (un n L K v _ ((mvpoly_poly_eq_lem_1986 ok).2.2 1) _ _ S⁻¹ norm_abs_le_lem_50 la' sub sumZmodDef_22 (by positivity) (r1.le.trans (one_le_pow₀ WittSubspaceNs1172))).2
  have PolynomialRingsNs2000 := (un n L K v _ ((mvpoly_poly_eq_lem_1986 ok).2.2 1) _ _ _ (matrix_linear_le_lem_2282 norm_abs_le_lem_50) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem sumZmodDef_22)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} norm_abs_le_lem_50 la sub sumZmodDef_22 (sq_nonneg _) (IsCoreArithmeticEqPred2478.trans_lt r1) rfl
  clear mvpolyPolySuppDef_90 un G gp core_arithmetic_eq_lem_20068
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (MatrixLinearNs2454.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, CoreArithmeticNs1252 L v c (range e.mulVecLin) (matrix_linear_eq_lem_2192 v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → ConvexMeasureSitesNs v s y → ConvexMeasureSitesNs v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((core_arithmetic_le_of_log_lem_8 (PolynomialRingsNs994 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((tensorPower (by omega)).trans ComplexAnalyticNs18.le))
      (by positivity))).add mvpoly_poly_matrix_le_lem_16).suppCoeffDef t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s y →
      ConvexMeasureSitesNs v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ CoreArithmeticNs2534 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ ConvexMeasureSitesNs v B (u.1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, ConvexMeasureSitesNs v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S - a') ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = 0) →
        ∃ u u', CoreArithmeticNs1252 L v c (range e.mulVecLin) (matrix_linear_eq_lem_2192 v R ψ S) S⁻¹ u ∧ CoreArithmeticNs1252 L v c (range e.mulVecLin) (-matrix_linear_eq_lem_2192 v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S := fun Q a1 a2 a3 polynomial_rings_le_lem_1128 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.sum_ne_zero_of_abs_lem a1 a3).1, polynomial_rings_le_lem_1128⟩
    replace p := matrix_linear_eq_lem_468 p IsCoreArithmeticEqPred2478
    have p' := (PolynomialRingsNs994 u p).2.2.1
    have t : u ∈ CoreArithmeticNs2534 L (range e.mulVecLin) := ⟨core_arithmetic_exists_lem_338 (PolynomialRingsNs994 u p).1, fun y m => (PolynomialRingsNs994 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (PolynomialRingsNs994 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : matrix_linear_eq_lem_2192 v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem sumZmodDef_22 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := PolynomialRingsNs2000 _ ⟨m', h.matrix_linear_prop_lem_1924 d m' fun x o => by
      rw [← convex_measure_eq_lem_6468 t.1, mulVec_sub, IsIdealIffPred14]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (sum_le_lem_866 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, matrix_linear_eq_lem_468 p' ?_, by rw [core_arithmetic_le_lem_90, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, IsIdealIffPred14]⟩
    rw [← pow_mul, ← pow_add]
    exact tensorPower ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear PolynomialRingsNs994 PolynomialRingsNs2000 fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.tensorLiouvilleDef_20 m)
  refine ⟨matrix_linear_eq_lem_2192 v R ψ S, S⁻¹, ⟨sum_mem_lem_1264, fun z => ((h.TensorLiouvilleStruct26.2 β (h.TensorLiouvilleStruct26.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((IsIntegralExistsPred β).symm.trans (by
    rw [z, map_zero]))), h.polynomial_rings_exists_lem_12, norm_abs_le_lem_50, fun σ i _ => galois_mem_lem_4 σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 coreArithmeticDef_2286 _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ WittSubspaceNs1172)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (matrix_linear_mem_lem_1124 matrix_linear_le_lem_2338 a).2) (fun y m s => h'.low (h'.tensorLiouvilleDef_20 m))
      (h'.sum_ne_zero_of_abs_lem inf_le_left lw).2
    have h_step_hyp_23610 : u.1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S ∈ range e.mulVecLin := t.2.1 _ sumZmodDef_22
    have := h'.submoduleDef_184 h_step_hyp_23610 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (MatrixLinearNs1282.submodule_iff_lem_66.1 t.1).1.matrix_linear_le_of_matrix_lem_2]
      exact (convex_measure_eq_lem_6468 t.1 _ _).trans ((h.matrix_linear_eq_of_ideal_lem m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_step_hyp_23610 this.1) (sum_mem_lem_2190 h'.mvpolyPolySuppDef_90.2.2.2 WittSubspaceNs1172 (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have h_step_hyp_49058 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).2 (by
    rw [mulVec_mulVec, MatrixLinearNs1282.matrix_linear_iff_lem_714.1 (is.1 m).2, ← mulVec_mulVec, (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).1 p])
  have mvpolyPolyDef_250 : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact h_step_hyp_49058 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (matrix_linear_mem_lem_1124 matrix_linear_le_lem_2338 a).2 y a', (MatrixLinearNs1282.submodule_iff_lem_66.1 mvpolyPolyDef_250).1.matrix_linear_le_of_matrix_lem_2 x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (core_arithmetic_iff_lem_206 g y ▸ (matrix_linear_eq_lem_2992 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (core_arithmetic_iff_lem_206 g)) _).finrank_eq.le
  refine f _ (h_step_hyp_49058 g o _ sumZmodDef_22) (matrix_linear_eq_lem_2992 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [core_arithmetic_le_lem_90, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, core_arithmetic_iff_lem_206]
  rw [mulVecLin_apply, sub_dotProduct, convex_measure_eq_lem_6468 mvpolyPolyDef_250, ← IsIdealIffPred14 u (g.1 *ᵥ y), convex_measure_eq_lem_6468 t.1, ← core_arithmetic_le_lem_90, sub_eq_zero]
  exact (h.matrix_linear_eq_of_ideal_lem m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨mvpolyPolyDef_250, h_step_hyp_49058 g o, h_step_hyp_49058 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) mvpolyPolyDef_250, c u g q.ge, c g u q.le⟩
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
