import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs1720MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.MatrixLinearNs1720 Module
open NormedSpace (exp)
open PolynomialRingsNs606 (ArtinGaloisNs2372 CoreArithmeticNs2466 matrix_linear_prop_lem_2132 matrixDef_514 MatrixLinearNs1324)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n}

theorem polynomial_rings_eq_lem_4744 {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast val_iff_lem_160 (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos abelianHeightsDef_526 m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem deriv_eq_lem_334 [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := abelianHeightsDef_526 (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (norm_eq_lem_224 h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le matrixDef_4.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_4744 (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem norm_le_of_tendsto_lem_2 {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := abelianHeightsDef_526 (l := l)
  have p1 := matrixDef_4 (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have mvpoly_poly_eq_lem_1986 : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans mvpoly_poly_eq_lem_1986
    obtain ⟨c, d, e⟩ := exp_le_lem_636 (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (convexMeasureDef_642 (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) mvpoly_poly_eq_lem_1986 (norm_nonneg _) (norm_nonneg _)
end

theorem norm_iff_lem_82 {g : CoreArithmeticNs1920 n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : ArtinGaloisNs2372 r g ↔ ‖g‖ ≤ r := (norm_le_lem_1184 h).symm
theorem norm_sum_le_lem_100 (A : CoreArithmeticNs1920 n ℚ_[l]) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((norm_le_lem_1184 (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem norm_le_lem_68 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (norm_sum_le_lem_100 A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem polynomial_rings_eq_lem_2428 (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem core_arithmetic_le_lem_4974 (x y : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (norm_sum_le_lem_100 _ _).trans (mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_2428 x) (norm_nonneg _))
theorem matrix_le_lem_102 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem norm_le_lem_690 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem witt_subspace_iff_of_norm_lem {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem abs_sum_iff_lem_2 {a x : IsPolynomialRingsEqPred490 n ℚ_[l]} : x ∈ tensorKronecker L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem submodule_iff_lem_76 {K : Type} [Field K] {V : CoreArithmeticNs2466 n K} {a : IsPolynomialRingsEqPred490 n K} : a ∈ matrix_linear_prop_lem_2132 L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [matrix_eq_lem_1910, neg_mem_iff]

theorem combinatoricsGraphDef_88 {K : Type} [Field K] (V : CoreArithmeticNs2466 n K) (f : CoreArithmeticNs1920 n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem finrank_eq_lem_206 {K : Type} [Field K] {V : CoreArithmeticNs2466 n K} {f : CoreArithmeticNs1920 n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← combinatoricsGraphDef_88 V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem matrix_linear_mem_of_ideal_submodule_lem_2 {S V : CoreArithmeticNs2466 n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (witt_subspace_iff_of_norm_lem (this.trans d) c1) ▸ ms

variable {V : CoreArithmeticNs2466 n ℚ_[l]} {v v' : CoreArithmeticNs1920 n ℚ_[l]}
theorem artin_galois_mem_lem_616 {W W' : CoreArithmeticNs2466 n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : CoreArithmeticNs1920 n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem norm_exists_lem_256 (h : IsPolynomialRingsExistsPred208 L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (norm_iff_lem_82 (by positivity)).1 h.2.1
theorem norm_exists_lem_28 (h : IsPolynomialRingsExistsPred208 L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  core_arithmetic_prop_lem_1014 ((norm_exists_lem_256 h).trans_lt (pow_lt_one₀ abelianHeightsDef_526.le matrixDef_4 two_ne_zero))
theorem norm_le_lem_528 (h : IsPolynomialRingsExistsPred208 L V v) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := norm_exists_lem_28 h
  have := norm_le_lem_68 b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem witt_subspace_eq_lem_2624 : IsPolynomialRingsExistsPred208 L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem witt_subspace_eq_lem_3102 (h : IsPolynomialRingsExistsPred208 L V v) (h' : IsPolynomialRingsExistsPred208 L V v') : IsPolynomialRingsExistsPred208 L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := norm_exists_lem_28 h
  refine ⟨h.1.mul h'.1, (norm_iff_lem_82 (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact norm_le_lem_690 ((matrixLinearDef_216 b _).trans (norm_exists_lem_256 h')) (norm_exists_lem_256 h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem finrank_submodule_eq_zero_lem_4 (h : IsPolynomialRingsExistsPred208 L V v) {W : CoreArithmeticNs2466 n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (artin_galois_mem_lem_616 le_rfl s h.2.2 w m) m)
    (finrank_eq_lem_206 fun x _ e => norm_le_zero_iff.1 ((norm_le_lem_528 h x).trans_eq (by rw [e, norm_zero])))
theorem witt_subspace_eq_zero_lem_206 (h : IsPolynomialRingsExistsPred208 L V v) {z : IsPolynomialRingsEqPred490 n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := artin_galois_mem_lem_616 (W := ⨅ x ∈ V, tensorKronecker L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem matrix_linear_subset_lem_32 : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (CoreArithmeticNs1920 n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem norm_exists_lem_184 {z : IsPolynomialRingsEqPred490 n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : IsPolynomialRingsExistsPred208 L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (polynomial_rings_eq_lem_2428 (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := deriv_eq_lem_334 h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (polynomial_rings_eq_lem_2428 z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact norm_le_lem_690 (polynomial_rings_eq_lem_2428 z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos abelianHeightsDef_526 2))
  refine ⟨⟨E.MatrixLinearNs1720.matrix_eq_lem_780 h', (norm_iff_lem_82 (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ matrix_linear_subset_lem_32 a)
theorem matrix_linear_prop_lem_1664 (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : Continuous fun v : CoreArithmeticNs1920 n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem cont_closed_abs_eq_lem_2 : IsClosed {v : CoreArithmeticNs1920 n ℚ_[l] | MatrixLinearNs2814 L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (matrixDef_478 L ℚ_[l]).continuous_on_pi
  simp only [MatrixLinearNs2814, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (matrix_linear_prop_lem_1664 x)).mul continuous_id)
theorem compact_norm_abs_eq_lem : IsCompact {v | IsPolynomialRingsExistsPred208 L V v} := by
  have e : {v | IsPolynomialRingsExistsPred208 L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | MatrixLinearNs2814 L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (CoreArithmeticNs1920 n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (norm_exists_lem_256 h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (norm_iff_lem_82 (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : CoreArithmeticNs1920 n ℚ_[l]) _).inter_right (cont_closed_abs_eq_lem_2.inter (matrix_linear_subset_lem_32.preimage (continuous_sub_right 1)))

theorem norm_exists_lem_10 {b : ℝ} {a a' : IsPolynomialRingsEqPred490 n ℚ_[l]} (matrix_eq_lem_2602 : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (mvpoly_poly_eq_lem_1986 : 1 ≤ b) (sum_le_lem_288 : ‖a‖ ≤ 1)
    (matrixLinearDef_184 : ∀ x ∈ V ⊓ tensorKronecker L a, V ⊓ tensorKronecker L a ≤ tensorKronecker L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ tensorKronecker L a)
    (matrix_linear_le_lem_2338 : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (IsPolynomialRingsExistsPred208 L V v ∧ (V ⊓ tensorKronecker L a).map v.mulVecLin = V ⊓ tensorKronecker L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := abelianHeightsDef_526 (l := l)
  have p1 := matrixDef_4 (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at matrix_linear_le_lem_2338 ⊢
  have core_arithmetic_exists_lem_182 : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (by norm_num)) δ0) matrix_linear_le_lem_2338
  have witt_subspace_eq_lem_336 : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) mvpoly_poly_eq_lem_1986).trans core_arithmetic_exists_lem_182
  have matrix_linear_le_lem_238 : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have matrix_le_lem_204 : ∀ k z x : IsPolynomialRingsEqPred490 n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (core_arithmetic_le_lem_4974 k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (core_arithmetic_exists_lem_182.trans matrix_linear_le_lem_238) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨core_arithmetic_eq_lem_15176, val_iff_lem_160⟩, matrix_eq_lem_630, mk⟩, mvpolyPolySumDef_62⟩ := (((compact_norm_abs_eq_lem (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : IsPolynomialRingsEqPred490 n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ tensorKronecker L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨witt_subspace_eq_lem_2624, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at matrix_eq_lem_630
  rw [mem_closedBall_iff_norm] at val_iff_lem_160
  obtain ⟨_, -, matrixDef_726, -⟩ := norm_exists_lem_28 core_arithmetic_eq_lem_15176
  have schemesCurvesDef_666 := finrank_submodule_eq_zero_lem_4 core_arithmetic_eq_lem_15176 s
  obtain ⟨y, my, mvpolyPolyMvpolyDef_202⟩ := schemesCurvesDef_666.ge ma'
  replace mvpolyPolyMvpolyDef_202 : v *ᵥ y = a' := mvpolyPolyMvpolyDef_202
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have IsMatrixLinearLePred76 : x ∈ V := hx ▸ sub_mem my (add_mem matrix_eq_lem_2602 mk.1)
  have linear_recurrence_eq_lem_96 : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← mvpolyPolyMvpolyDef_202, ← mulVec_sub, ← hx]; exact norm_le_lem_528 core_arithmetic_eq_lem_15176 x
  have IsCombinatoricsGraphLePred60 : ‖x‖ ≤ δ := linear_recurrence_eq_lem_96.trans ((mvpolyPolySumDef_62 (a := (1, 0)) ⟨⟨witt_subspace_eq_lem_2624, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, witt_subspace_eq_lem_2366, nz, card_le_lem_444⟩ := dec x IsMatrixLinearLePred76
  have h_exists_hyp_376 : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left IsCombinatoricsGraphLePred60 (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have h_norm_le_hyp_146 : ‖k'‖ ≤ b * δ := hk' ▸ norm_le_lem_690 matrix_eq_lem_630 (matrix_le_lem_102 (IsCombinatoricsGraphLePred60.trans (le_mul_of_one_le_left δ0 mvpoly_poly_eq_lem_1986)) ((norm_le_lem_68 ((polynomial_rings_eq_lem_2428 a).trans sum_le_lem_288) z).trans h_exists_hyp_376))
  obtain ⟨hE, IsConvexMeasureEqPred148, r, coreArithmeticDef_222, norm_sum_eq_lem_28⟩ := norm_exists_lem_184 (L := L) (neg_mem witt_subspace_eq_lem_2366) (by
    rw [norm_neg]; exact h_exists_hyp_376.trans (witt_subspace_eq_lem_336.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := witt_subspace_iff_of_norm_lem (linear_recurrence_eq_lem_96.trans ((mvpolyPolySumDef_62 (a := (_, k')) ⟨⟨witt_subspace_eq_lem_3102 core_arithmetic_eq_lem_15176 hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact norm_le_lem_690 ((matrixLinearDef_216 matrixDef_726 _).trans (IsConvexMeasureEqPred148.trans ((norm_neg z).trans_le h_exists_hyp_376))) val_iff_lem_160)⟩, mem_closedBall_zero_iff.2 h_norm_le_hyp_146,
      hk' ▸ add_mem mk ⟨sub_mem IsMatrixLinearLePred76 (s a matrix_eq_lem_2602 z witt_subspace_eq_lem_2366), card_le_lem_444⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, matrix_linear_eq_lem_11984, neg_mulVec, ← matrix_eq_lem_1910, matrix_linear_eq_lem_7480, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← mvpolyPolyMvpolyDef_202, ← mulVec_mulVec, ← mulVec_sub, coreArithmeticDef_222, e]
    refine (norm_le_lem_68 matrixDef_726 _).trans (matrix_le_lem_102 (by rw [norm_neg]; exact matrix_le_lem_204 _ _ _ h_norm_le_hyp_146 nz) ((norm_sum_le_lem_100 _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (norm_le_lem_690 sum_le_lem_288 (h_norm_le_hyp_146.trans (witt_subspace_eq_lem_336.trans (matrix_linear_le_lem_238.trans p1.le))))).trans (le_of_mul_le_mul_right (norm_sum_eq_lem_28.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul h_exists_hyp_376 nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right core_arithmetic_exists_lem_182 (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have sqrtDef_16 : y ∈ V ⊓ tensorKronecker L a := hx ▸ add_mem ⟨matrix_eq_lem_2602, matrix_linear_eq_zero_lem_986 a⟩ mk
  have e1 : V ⊓ tensorKronecker L a = V ⊓ tensorKronecker L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (matrixLinearDef_184 y sqrtDef_16)) ?_
    have h1 := Submodule.finrank_mono (matrix_linear_mem_of_ideal_submodule_lem_2 (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ tensorKronecker L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, witt_subspace_eq_lem_2366, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, witt_subspace_eq_lem_2366, rfl⟩ ⟨sub_mem m (s a matrix_eq_lem_2602 z witt_subspace_eq_lem_2366), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.matrix_linear_le_of_matrix_lem_2, hx, matrix_linear_eq_lem_7480, add_mulVec, show ∀ p q : IsPolynomialRingsEqPred490 n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact matrix_le_lem_204 _ _ _ matrix_eq_lem_630 nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ tensorKronecker L a)
    exact Nat.le_of_add_le_add_left ((combinatoricsGraphDef_88 V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨core_arithmetic_eq_lem_15176, le_antisymm ?_ fun w m => ?_⟩, val_iff_lem_160⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨schemesCurvesDef_666.le ⟨w, m.1, rfl⟩, abs_sum_iff_lem_2.2 (by rw [← mvpolyPolyMvpolyDef_202, mulVecLin_apply, ← core_arithmetic_eq_lem_15176.1.matrix_linear_le_of_matrix_lem_2, abs_sum_iff_lem_2.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := schemesCurvesDef_666.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((norm_le_lem_528 core_arithmetic_eq_lem_15176 _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, core_arithmetic_eq_lem_15176.1.matrix_linear_le_of_matrix_lem_2, mvpolyPolyMvpolyDef_202]
    exact norm_eq_zero.2 m.2

theorem poly_mem_lem_26 : IsNormExistsPred72 := fun _ _ _ _ _ _ _ _ matrix_eq_lem_2602 _ ma' s mvpoly_poly_eq_lem_1986 sum_le_lem_288 matrixLinearDef_184 dec matrix_linear_le_lem_2338 => (norm_exists_lem_10 matrix_eq_lem_2602 ma' s mvpoly_poly_eq_lem_1986 sum_le_lem_288 matrixLinearDef_184 dec matrix_linear_le_lem_2338).imp fun _ => And.left

theorem matrix_linear_mem_of_coeff_lem {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def core_arithmetic_mem_lem_4 : Subring (CoreArithmeticNs1920 n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (matrixLinearDef_216 a _).trans b
  one_mem' := polynomial_rings_le_lem_8
  add_mem' := norm_le_lem_690
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def artin_galois_exists_of_submodule_lem {K : Type} [Field K] (V : CoreArithmeticNs2466 n K) : Subalgebra K (CoreArithmeticNs1920 n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : IsPolynomialRingsEqPred490 n ℚ_[l]}
theorem witt_subspace_mem_of_norm_lem (h : IsCoreArithmeticEqPred1610 L a) : ∃ Q : CoreArithmeticNs1920 n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨sum_le_lem_288, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (matrix_linear_mem_of_coeff_lem S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact matrix_linear_mem_of_coeff_lem (core_arithmetic_mem_lem_4 n l) ((polynomial_rings_eq_lem_2428 a).trans sum_le_lem_288) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, sum_eq_zero_lem_176]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem witt_subspace_eq_zero_lem_230 {K : Type} [Field K] [CharZero K] {a b x : IsPolynomialRingsEqPred490 n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (matrix_linear_eq_zero_lem_986 b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, sum_eq_zero_lem_176, zero_mulVec]
theorem witt_subspace_eq_lem_922 {π : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs342 L π V) {x : IsPolynomialRingsEqPred490 n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem matrix_linear_mem_of_separable_lem {π : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs342 L π V) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem witt_subspace_mem_lem_256 {π : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs342 L π V) (x y : IsPolynomialRingsEqPred490 n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ_[l] *ᵥ y = x ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem witt_subspace_eq_lem_3014 {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {π : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs342 L π V) (sum_le_lem_288 : a ∈ matrix_linear_prop_lem_2132 L V) {x : IsPolynomialRingsEqPred490 n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (matrix_linear_mem_of_separable_lem h a) x m) (submodule_iff_lem_76.1 sum_le_lem_288 x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← matrix_linear_eq_lem_7996, matrix_eq_lem_1910, neg_mem_iff] at w
  rw [← sub_mulVec, ← matrix_linear_eq_lem_7996, matrix_eq_lem_1910, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 (R := ℚ_[l]) matrix_eq_zero_lem_168) (funext fun i => ?_)
  have e := witt_subspace_mem_lem_256 h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [witt_subspace_eq_lem_922 h w, ← neg_neg (_ ⬝ᵥ _), ← matrix_eq_lem_1636, ← witt_subspace_eq_lem_922 h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (matrix_linear_mem_of_separable_lem h _)), witt_subspace_mem_lem_256 h, mulVec_sub π,
    witt_subspace_eq_lem_922 h (matrix_linear_mem_of_separable_lem h a), sub_self] at e
  simpa using e.symm

theorem witt_subspace_eq_lem_654 : IsFinrankNormExistsPred := by
  rintro n L l _ ⟨J, matrix_eq_zero_lem_168⟩ a π V T' g g' c core_arithmetic_eq_lem_19620 pj sum_le_lem_288 matrix_linear_iff_lem_120 gg le hT matrixLinearDef_510
  have p0 := abelianHeightsDef_526 (l := l)
  have matrix_linear_le_lem_238 : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le matrixDef_4 (by norm_num)
  obtain ⟨Q, h_eq_hyp_8096, coreArithmeticDef_482, mQ⟩ := witt_subspace_mem_of_norm_lem core_arithmetic_eq_lem_19620
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (artin_galois_exists_of_submodule_lem V) (submodule_iff_lem_76.1 sum_le_lem_288)
  have IsZmodLePred10 : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have coreArithmeticDef_660 : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have matrix_linear_mem_lem_2048 : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ tensorKronecker L a := fun x m =>
    ⟨sub_mem m (submodule_iff_lem_76.1 sum_le_lem_288 _ (sQ x m)), abs_sum_iff_lem_2.2 (by rw [← coreArithmeticDef_660, mulVec_mulVec, coreArithmeticDef_482, zero_mulVec])⟩
  have norm_le_lem_740 : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := matrix_linear_iff_lem_120 x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, abs_sum_iff_lem_2.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, IsZmodLePred10]
    have d' := (norm_sum_le_lem_100 (g - g') x).trans (mul_le_mul_of_nonneg_right ((norm_iff_lem_82 (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (norm_le_lem_68 h_eq_hyp_8096 _).trans ((norm_le_lem_68 ((polynomial_rings_eq_lem_2428 a).trans core_arithmetic_eq_lem_19620.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have mvpolyPolyDef_862 : V ⊓ tensorKronecker L (π *ᵥ a) = V ⊓ tensorKronecker L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [witt_subspace_eq_lem_3014 matrix_eq_zero_lem_168 pj sum_le_lem_288 m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ tensorKronecker L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, coreArithmeticDef_660]; exact matrix_linear_mem_lem_2048 x (le m)) (matrixLinearDef_510.trans_eq (finrank_eq_lem_206 fun x m e => by
      rw [coreArithmeticDef_660, sub_eq_zero] at e
      exact witt_subspace_iff_of_norm_lem ((congrArg norm e).trans_le (norm_le_lem_740 x m)) matrix_linear_le_lem_238).symm)).ge (mvpolyPolyDef_862.le ⟨matrix_linear_mem_of_separable_lem pj a, matrix_linear_eq_zero_lem_986 _⟩)
  rw [mulVecLin_apply, coreArithmeticDef_660] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (norm_le_lem_68 ((norm_iff_lem_82 zero_le_one).1 pj.1) a).trans core_arithmetic_eq_lem_19620.1
  have polynomial_rings_not_lem_24 : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [witt_subspace_iff_of_norm_lem (h.trans (norm_le_lem_740 a' ma')) matrix_linear_le_lem_238, norm_zero]; exact zero_le_one
  obtain ⟨v, core_arithmetic_eq_lem_15176, ev⟩ := poly_mem_lem_26 n L l ⟨J, matrix_eq_zero_lem_168⟩ V 1 _ (matrix_linear_mem_of_separable_lem pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [mvpolyPolyDef_862]; exact fun x m y m' => witt_subspace_eq_zero_lem_230 (core_arithmetic_eq_lem_19620.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (norm_le_lem_68 h_eq_hyp_8096 x).trans_eq (one_mul _).symm, by rw [witt_subspace_eq_lem_3014 matrix_eq_zero_lem_168 pj sum_le_lem_288 (sQ x m)]; exact (mvpolyPolyDef_862.ge (matrix_linear_mem_lem_2048 x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (norm_le_lem_740 a' ma').trans (mul_le_of_le_one_right (by positivity) polynomial_rings_not_lem_24))
  rw [mvpolyPolyDef_862] at ev
  exact ⟨v, core_arithmetic_eq_lem_15176, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans matrixLinearDef_510)).symm⟩

theorem det_norm_iff_lem {g : CoreArithmeticNs1920 n ℚ_[l]} : matrixDef_514 L g ↔ MatrixLinearNs2814 L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (norm_iff_lem_82 zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (norm_iff_lem_82 zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (norm_iff_lem_82 zero_le_one).2 b, (norm_iff_lem_82 zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem artin_galois_exists_lem_670 : CoreArithmeticNs1770 := by
  rintro n L l _ ⟨J, matrix_eq_zero_lem_168⟩ G _ ϱ G₀ matrixLinearDef_800 artin_galois_mem_lem_526 x IsMatrixLinearLePred76 ε e
  have p0 := abelianHeightsDef_526 (l := l)
  have mkPlacedTensor : ad L ℚ_[l] x ∈ deriv_sum_eq_zero_lem l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (deriv_sum_eq_zero_lem l _).comap (matrixDef_478 L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, polynomial_rings_eq_lem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero artin_galois_mem_lem_526 g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (convexMeasureDef_642 (l := l)))] using ((core_arithmetic_ne_zero_lem_778 (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (MatrixLinearNs1736.matrix_linear_eq_of_tendsto_lem_18 (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem polynomial_rings_eq_lem _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ convexMeasureDef_642), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) IsMatrixLinearLePred76
  obtain ⟨C, C0, hC⟩ := (matrixDef_478 L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (matrix_inj_exists_lem matrix_eq_zero_lem_168))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, val_fld_3528, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((mkPlacedTensor η val_fld_3528).and ((matrixLinearDef_60 (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (matrixLinearDef_60 (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 val_fld_3528)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k convexMeasureDef_642
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g convex_measure_eq_lem_6468 d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h_le_hyp_2858 : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (norm_iff_lem_82 (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact norm_le_lem_690 (le_of_mul_le_mul_left this (by positivity)) dA.le
  have matrix_linear_le_lem_1332 : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := matrixLinearDef_900 (l := l) (matrix_linear_le_lem_1332.trans linear_recurrence_eq_lem_486.le)
  obtain ⟨y, rfl⟩ := E.MatrixLinearNs1604.deriv_sum_eq_of_coeff_lem matrix_eq_zero_lem_168 Y _ b (fun k => ⟨pow_ne_zero k convexMeasureDef_642, by rw [a1]; exact abs_eq_lem_54 convex_measure_eq_lem_6468.1.2 _⟩) core_arithmetic_ne_zero_lem_778 a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (norm_le_of_tendsto_lem_2 (matrix_linear_le_lem_1332.trans linear_recurrence_eq_lem_486.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) matrix_linear_le_lem_1332 2)
  rw [hB, matrix_linear_eq_zero_lem_1314, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ convexMeasureDef_642)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_le_lem_690 (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans linear_recurrence_eq_lem_500.le) p0) h_le_hyp_2858) C1.le)

end PureShimura.ArtinGaloisNs896.A
