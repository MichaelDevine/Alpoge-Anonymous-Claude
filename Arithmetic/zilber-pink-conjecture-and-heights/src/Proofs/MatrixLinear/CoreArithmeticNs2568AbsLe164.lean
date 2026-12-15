import Mathlib
import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearEqPart9

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix

section h_step_hyp_50080
variable {K : Type} [Field K] (v : Val K)

theorem abs_le_lem_164 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.sum_le_lem_288 _ _).trans (max_le ih (by simp))

theorem abs_le_lem_1764 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using abs_le_lem_164 v k
  · simpa using abs_le_lem_164 v k

theorem sum_le_lem_1104 {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : CoreArithmeticNs1920 M K} (h : MatrixLinearNs2280 v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact sum_le_lem_10 _ hr fun i _ => h i i

theorem matrix_linear_ne_zero_lem_808 {M : ℕ} (k : Fin M) : ConvexMeasureSitesNs v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem matrix_linear_le_lem_1898 {M : ℕ} {x : IsPolynomialRingsEqPred490 M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → ConvexMeasureSitesNs v σ x → ConvexMeasureSitesNs v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' coeff_ne_zero_of_val_lem fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem fun k => v.ν (x k)
  have hσ : ConvexMeasureSitesNs v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have h_le_hyp_3124 : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ h_le_hyp_3124.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this h_le_hyp_3124

end h_step_hyp_50080

section h_step_hyp_24294
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (v : Val K)

theorem matrix_eq_lem_872 {s : ℝ} (hs : 0 ≤ s) {x : IsPolynomialRingsEqPred490 n K} (hx : ConvexMeasureSitesNs v s x) : MatrixLinearNs2280 v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_le_lem_10 _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (abs_le_lem_1764 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem matrix_det_le_lem_8 : matrix_linear_mem_lem_2370 L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [matrix_linear_mem_lem_2370]

theorem det_le_lem_2 : v.ν (matrix_linear_mem_lem_2370 L K).det ≤ 1 := by
  rw [matrix_det_le_lem_8, ← RingHom.map_det]; exact abs_le_lem_1764 v _

theorem det_le_lem_24 (i j : Fin n) : v.ν ((matrix_linear_mem_lem_2370 L K).adjugate i j) ≤ 1 := by
  rw [matrix_det_le_lem_8, ← RingHom.map_adjugate]; exact abs_le_lem_1764 v _

variable {c : ℕ} {b : ℝ}

theorem matrix_linear_le_of_det_lem_2 (h : ConvexMeasureSitesNs2 L v c b) : 1 ≤ b ∧ 0 < v.ν (matrix_linear_mem_lem_2370 L K).det ∧ (v.ν (matrix_linear_mem_lem_2370 L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := abs_le_lem_164 v (2 * c).factorial
  have hD := det_le_lem_2 (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (matrix_linear_mem_lem_2370 L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (matrix_linear_mem_lem_2370 L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have h_step_hyp_15138 : 0 < v.ν (matrix_linear_mem_lem_2370 L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, h_step_hyp_15138, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ h_step_hyp_15138]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm matrix_eq_lem_588
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm matrix_eq_lem_588
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (matrix_linear_mem_lem_2370 L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have schemes_curves_mem_lem_272 := abs_le_lem_164 v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (matrix_linear_mem_lem_2370 L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left schemes_curves_mem_lem_272 (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem matrix_linear_eq_lem_5442 (h : ConvexMeasureSitesNs2 L v c b) {y : IsPolynomialRingsEqPred490 n K} {s : ℝ} (hs : 0 ≤ s) (hy : ConvexMeasureSitesNs v s (matrix_linear_mem_lem_2370 L K *ᵥ y)) : ConvexMeasureSitesNs v (b * s) y := by
  obtain ⟨hb, h_step_hyp_15138, h_step_hyp_52604, -⟩ := matrix_linear_le_of_det_lem_2 v h
  have h1 : (matrix_linear_mem_lem_2370 L K).det • y = (matrix_linear_mem_lem_2370 L K).adjugate *ᵥ (matrix_linear_mem_lem_2370 L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, matrix_linear_eq_lem_508, one_mulVec]
  have h2 : ConvexMeasureSitesNs v (1 * s) ((matrix_linear_mem_lem_2370 L K).adjugate *ᵥ (matrix_linear_mem_lem_2370 L K *ᵥ y)) :=
    MatrixLinearNs2280.suppCoeffDef (fun i j => det_le_lem_24 v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have artin_galois_eq_lem_3756 : v.ν (y l) ≤ s / v.ν (matrix_linear_mem_lem_2370 L K).det := by rw [le_div_iff₀ h_step_hyp_15138]; linarith
  calc v.ν (y l) ≤ s / v.ν (matrix_linear_mem_lem_2370 L K).det := artin_galois_eq_lem_3756
    _ = (v.ν (matrix_linear_mem_lem_2370 L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right h_step_hyp_52604 hs

end h_step_hyp_24294

section h_step_hyp_36204
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) (v : Val K)

theorem matrix_linear_mem_lem_614 {c : ℕ} {a : IsPolynomialRingsEqPred490 n K} (ha : a ∈ T) (hz : MatrixLinearNs2588 L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.norm_le_of_matrix_abs_lem_2 a ha).2 j).1]
  have core_arithmetic_prop_lem_2620 : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (IsPolynomialRingsEqPred490 n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ matrix_linear_eq_of_mvpoly_poly_lem_12 core_arithmetic_prop_lem_2620
  exact matrix_linear_ne_zero_lem_416 R j this

theorem matrix_sum_mem_lem_28 {s : IsPolynomialRingsEqPred490 n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine matrix_eq_lem_2236 fun y => ?_
  rw [sum_eq_lem_1520 R hs, Matrix.sum_mulVec]
  simp only [matrix_linear_eq_lem_508]

theorem matrix_linear_prop_lem_748 {c : ℕ} {b : ℝ} (ok : ConvexMeasureSitesNs2 L v c b) (hπ : ∀ i, MatrixLinearNs2280 v b (R.π i)) {a : IsPolynomialRingsEqPred490 n K} (ha : a ∈ T)
    (hz : MatrixLinearNs2588 L c a) : ConvexMeasureSitesNs v (b * b) a := by
  obtain ⟨hb, -⟩ := matrix_linear_le_of_det_lem_2 v ok
  refine matrix_linear_eq_lem_5442 v ok (by linarith) fun k => ?_
  have e1 : (matrix_linear_mem_lem_2370 L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, PureShimura.L.matrix_linear_eq_lem_12614, matrix_sum_mem_lem_28 R ha, Finset.mul_sum, Matrix.trace_sum]
  refine sum_le_lem_10 _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := matrix_linear_mem_lem_614 R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := sum_le_lem_1104 v (by linarith : (0 : ℝ) ≤ 1 * b)
    (MatrixLinearNs2280.mul (matrix_eq_lem_872 (L := L) v zero_le_one (matrix_linear_ne_zero_lem_808 v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (abs_le_lem_1764 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end h_step_hyp_36204

section h_step_hyp_5520
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K]

def matrixLinearDef_946 (L : MatrixMatrixSumStruct n) (e : CoreArithmeticNs1920 n K) (b : IsPolynomialRingsEqPred490 n K) : IsPolynomialRingsEqPred490 n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, PureShimura.L.matrix_linear_eq_lem_7480, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem matrix_linear_eq_lem_11280 (e : CoreArithmeticNs1920 n K) (a b : IsPolynomialRingsEqPred490 n K) :
    matrixLinearDef_946 L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem matrix_linear_eq_lem_13244 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : IsPolynomialRingsEqPred490 n K) :
    matrixLinearDef_946 L e b a = matrixLinearDef_946 L e a b := by
  have hA := h_step_hyp_57348 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [matrix_linear_eq_lem_11280, matrix_linear_eq_lem_11280, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem matrix_linear_eq_lem_3442 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (a b : IsPolynomialRingsEqPred490 n K) : matrixLinearDef_946 L e (e *ᵥ b) a = matrixLinearDef_946 L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [matrix_linear_eq_lem_11280, matrix_linear_eq_lem_11280, h2]

theorem matrix_linear_eq_lem_11102 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : IsPolynomialRingsEqPred490 n K) : matrixLinearDef_946 L e b (ad L K (e *ᵥ x) *ᵥ y) = -matrixLinearDef_946 L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := h_step_hyp_57348 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (matrix_linear_eq_zero_lem_1622 hX z).symm
  rw [matrix_linear_eq_lem_11280, matrix_linear_eq_lem_11280, h2, h2, PureShimura.L.matrix_linear_eq_lem_4996, PureShimura.L.matrix_linear_eq_lem_4996]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem matrix_linear_eq_zero_of_submodule_lem_12 {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) {e : CoreArithmeticNs1920 n K} (he : e * e = e)
    (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, matrixLinearDef_946 L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.matrix_linear_eq_lem_8260 i → matrixLinearDef_946 L e (R.z j) (R.z i) = 0 := by
  have artin_galois_eq_lem_7246 := matrix_linear_eq_lem_13142 R he h_step_hyp_57348 hT hi
  have norm_le_lem_26 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).1, matrix_linear_exists_lem_694]
  have hinv := matrix_linear_eq_lem_11102 (L := L) he h_step_hyp_57348
  have hs := matrix_linear_eq_lem_13244 (L := L) he h_step_hyp_57348
  have h0 : ∀ a, matrixLinearDef_946 L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [artin_galois_eq_lem_7246, norm_le_lem_26, (R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', coeff_ne_zero_of_val_lem⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.matrix_linear_eq_lem_8260 i) fun s hs => by rw [((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).2]; linear_combination hc s hs)
    have core_arithmetic_eq_lem_4516 := matrix_linear_mem_lem_950 R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.norm_le_of_matrix_abs_lem_2 _ core_arithmetic_eq_lem_4516).2 i).1, ((R.norm_le_of_matrix_abs_lem_2 _ core_arithmetic_eq_lem_4516).2 j).1, matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT hi hs', matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * matrixLinearDef_946 L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left coeff_ne_zero_of_val_lem

theorem matrix_linear_eq_of_submodule_lem_12 {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) (j : Fin R.m) (M : CoreArithmeticNs1920 n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact matrix_linear_ne_zero_lem_416 R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : IsPolynomialRingsEqPred490 n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine matrix_eq_lem_2236 fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem matrix_linear_eq_of_submodule_lem_74 {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) {e : CoreArithmeticNs1920 n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : IsPolynomialRingsEqPred490 n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases matrix_linear_eq_zero_lem_432 R he hT j with h | h
    · rw [h, matrix_linear_exists_lem_834]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, matrix_linear_eq_zero_lem_522 R i (matrix_linear_mem_lem_950 R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end h_step_hyp_5520

section coreArithmeticDef_2390
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)}
  (R : MatrixLinearNs932 L T) (v : Val K)

theorem matrix_linear_eq_lem_5552 {M : ℕ} {s s' : ℝ} {x : IsPolynomialRingsEqPred490 M K} (h : ConvexMeasureSitesNs v s x) (hs : s ≤ s') : ConvexMeasureSitesNs v s' x := fun i => (h i).trans hs

theorem matrix_linear_eq_lem_3626 {M : ℕ} {e' A : CoreArithmeticNs1920 M K} (h : e'ᵀ * A = A * e') (u x : IsPolynomialRingsEqPred490 M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem matrix_linear_prop_lem_1032 {c : ℕ} {b : ℝ} (h_eq_hyp_5822 : ConvexMeasureSitesNs2 L' v c b) {u : IsPolynomialRingsEqPred490 n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ Pi.single k 1) ≤ s) : ConvexMeasureSitesNs v (b * s) u :=
  matrix_linear_eq_lem_5442 v h_eq_hyp_5822 hs fun k => by
    have e1 : (matrix_linear_mem_lem_2370 L' K *ᵥ u) k = u ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ Pi.single k 1 := by
      rw [PureShimura.L.matrix_linear_eq_lem_2948, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem matrix_linear_prop_of_matrix_lem_78 {c : ℕ} {b : ℝ} (h_eq_hyp_5822 : ConvexMeasureSitesNs2 L' v c b) (hc : 2 * n ≤ c) {e : CoreArithmeticNs1920 n K} {e' : CoreArithmeticNs1920 n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : PolynomialRingsNs8 L L' e e' φ) (polynomial_rings_eq_lem_5442 : R.PolynomialRingsNs1906 e) (matrix_linear_eq_zero_lem_1192 : MatrixLinearNs2280 v b e') (hgd : R.ArtinGaloisNs636 v φ b) :
    R.CoreArithmeticNs3620 v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := matrix_linear_le_of_det_lem_2 v h_eq_hyp_5822
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by linarith
  have h_ne_zero_hyp_1932 : (0 : ℝ) ≤ b * b := mul_nonneg polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496
  have hinj := matrix_linear_eq_zero_of_matrix_lem_20 hp
  obtain ⟨q, q', polynomial_rings_eq_lem_1442, hq4, -, -, h_step_hyp_62604⟩ := matrix_linear_le_of_matrix_lem_92 R hp polynomial_rings_eq_lem_5442
  have hp' := hp
  obtain ⟨⟨he, -, h_step_hyp_57348, -, -⟩, ⟨h_step_hyp_49212, h_step_hyp_47656, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, h_eq_hyp_3444, -⟩ := polynomial_rings_eq_lem_5442
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q polynomial_rings_eq_lem_1442 (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := h_eq_hyp_5822.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (matrixLinearDef_946 L e w a) := by
    intro a w
    have h := h_step_hyp_62604 a w
    have h_step_hyp_23164 : (q : K) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_1442.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ (φ *ᵥ w) = (q' : K) * matrixLinearDef_946 L e w a / q := by
      rw [eq_div_iff h_step_hyp_23164, mul_comm, h, matrix_linear_eq_lem_11280]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (matrixLinearDef_946 L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (matrixLinearDef_946 L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (abs_le_lem_164 v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (matrixLinearDef_946 L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, ConvexMeasureSitesNs v b (φ *ᵥ w) ∧
      u ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ Pi.single k 1 = u ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact matrix_linear_eq_lem_5552 v (MatrixLinearNs2280.suppCoeffDef matrix_linear_eq_zero_lem_1192 (matrix_linear_ne_zero_lem_808 v k) polynomial_rings_eq_lem_496 zero_le_one) (by rw [mul_one])
    · rw [hw', ← matrix_linear_eq_lem_3626 h_step_hyp_47656, hu]
  have h_step_hyp_53530 : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, h_step_hyp_49212]
  have h_step_hyp_18534 : ∀ j y s, 0 ≤ s → ConvexMeasureSitesNs v s (φ *ᵥ y) → ConvexMeasureSitesNs v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg polynomial_rings_eq_lem_496 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have artin_galois_eq_lem_7246 := matrix_linear_eq_lem_13142 R he h_step_hyp_57348 hT hi
    have norm_le_lem_26 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).1, matrix_linear_exists_lem_694]
    obtain ⟨q0, h_step_hyp_26540, -, -⟩ := matrix_linear_exists_lem_440 (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (matrix_linear_le_lem_2038 _ (matrix_linear_prop_lem_766 R he h_step_hyp_57348 hT h_eq_hyp_3444 hi))
    have hcc : matrixLinearDef_946 L e (R.c i) (R.c i) = q0 := by rw [matrix_linear_eq_lem_11280, artin_galois_eq_lem_7246]; exact h_step_hyp_26540
    have h_step_hyp_18170 : (2 : K) * matrixLinearDef_946 L e (R.z (R.matrix_linear_eq_lem_8260 i)) (R.z i) = q0 := by
      have h := matrix_linear_eq_lem_11102 (L := L) he h_step_hyp_57348 (R.z i) (R.z (R.matrix_linear_eq_lem_8260 i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.matrix_linear_eq_lem_8260 i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [PureShimura.L.matrix_eq_lem_1910, norm_le_lem_26, neg_smul]
      rw [hi, e0, e1, matrix_linear_eq_lem_13244 he h_step_hyp_57348 (R.z (R.matrix_linear_eq_lem_8260 i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (matrixLinearDef_946 L e (R.z (R.matrix_linear_eq_lem_8260 i)) (R.z i)) ≤ b := by
      have h_ne_zero_hyp_740 : (2 : K) ≠ 0 := two_ne_zero
      have : matrixLinearDef_946 L e (R.z (R.matrix_linear_eq_lem_8260 i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff h_ne_zero_hyp_740, mul_comm, h_step_hyp_18170]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (abs_le_lem_164 v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k)) := by
      intro l
      obtain ⟨w, hw, core_arithmetic_exists_lem_718⟩ := hku _ (h_step_hyp_53530 _) l
      rw [core_arithmetic_exists_lem_718]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ polynomial_rings_eq_lem_496)
      obtain ⟨μ, hμ⟩ := matrix_linear_eq_lem_3856 R (R.matrix_linear_eq_lem_8260 i) (e *ᵥ w)
      have hsum : matrixLinearDef_946 L e w (R.z i) = μ * matrixLinearDef_946 L e (R.z (R.matrix_linear_eq_lem_8260 i)) (R.z i) := by
        rw [← matrix_linear_eq_lem_3442 he, matrix_linear_eq_lem_13244 he h_step_hyp_57348 (R.z i) (e *ᵥ w)]
        have h_step_hyp_37684 : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [h_step_hyp_37684, map_add, map_sum, matrix_linear_eq_lem_13244 he h_step_hyp_57348 _ (R.z i), (matrix_linear_eq_zero_of_submodule_lem_12 R he h_step_hyp_57348 hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.matrix_linear_eq_lem_8260 i)]
        · rw [hμ, map_smul, smul_eq_mul, matrix_linear_eq_lem_13244 he h_step_hyp_57348 (R.z (R.matrix_linear_eq_lem_8260 i)) (R.z i)]
        · intro j _ hj
          obtain ⟨h_step_hyp_11628, h_log_height_le_hyp_6⟩ := matrix_linear_eq_lem_3856 R j (e *ᵥ w)
          rw [h_log_height_le_hyp_6, map_smul, smul_eq_mul, matrix_linear_eq_lem_13244 he h_step_hyp_57348 (R.z j) (R.z i)]
          rcases matrix_linear_eq_zero_lem_432 R he hT j with hj' | hj'
          · rw [(matrix_linear_eq_zero_of_submodule_lem_12 R he h_step_hyp_57348 hT hi).2 j hj' hj, mul_zero]
          · rw [matrix_linear_eq_lem_11280, hj', PureShimura.L.sum_eq_zero_lem_176]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have h_step_hyp_38966 : v.ν μ * v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) ≤ b * b := by
        have hy2 : ConvexMeasureSitesNs v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := h_step_hyp_18534 (R.matrix_linear_eq_lem_8260 i) (e *ᵥ w) b polynomial_rings_eq_lem_496 hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) := by rw [le_div_iff₀ hxp]; exact h_step_hyp_38966
      calc v.ν μ * v.ν (matrixLinearDef_946 L e (R.z (R.matrix_linear_eq_lem_8260 i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg h_ne_zero_hyp_1932 hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) := by ring
    have hu := matrix_linear_prop_lem_1032 v h_eq_hyp_5822 (mul_nonneg polynomial_rings_eq_lem_496 (div_nonneg (mul_nonneg polynomial_rings_eq_lem_496 h_ne_zero_hyp_1932) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k))) * v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 h_step_hyp_29964
    have core_arithmetic_eq_lem_4516 := matrix_linear_mem_lem_950 R hT hs
    have h_step_hyp_8692 : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have core_arithmetic_eq_lem_22782 : 0 ≤ r * (b * b) := mul_nonneg hr0 h_ne_zero_hyp_1932
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, core_arithmetic_exists_lem_718⟩ := hku _ (h_step_hyp_53530 _) k
      rw [core_arithmetic_exists_lem_718]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ polynomial_rings_eq_lem_496)
      rw [matrix_linear_eq_lem_11280, h_step_hyp_8692, matrix_sum_mem_lem_28 R core_arithmetic_eq_lem_4516, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine sum_le_lem_10 _ core_arithmetic_eq_lem_22782 fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, h_le_hyp_2972, h_le_hyp_1730⟩ := matrix_linear_eq_of_submodule_lem_12 R j (ad L K (e *ᵥ w) * e)
      rw [h_le_hyp_1730]
      rcases matrix_linear_eq_zero_lem_432 R he hT j with hj | hj
      · rw [matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT hj hs]
        refine mul_le_mul (h_step_hyp_29964 j hj) ?_ (v.ν.nonneg _) hr0
        refine matrix_linear_le_lem_1898 v (fun h0 => matrix_linear_ne_zero_lem_416 R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at h_le_hyp_2972
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [h_le_hyp_2972, mulVec_smul]
        rw [e2]
        have h3 : ConvexMeasureSitesNs v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact MatrixLinearNs2280.suppCoeffDef (matrix_eq_lem_872 v polynomial_rings_eq_lem_496 hw) hx polynomial_rings_eq_lem_496 hσ
        exact matrix_linear_eq_lem_5552 v (h_step_hyp_18534 j _ _ (mul_nonneg polynomial_rings_eq_lem_496 hσ) h3) (le_of_eq (by ring))
      · have h_ne_zero_hyp_1696 : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at h_le_hyp_2972
          exact (smul_eq_zero.1 h_le_hyp_2972.symm).resolve_right (matrix_linear_ne_zero_lem_416 R j)
        rw [h_ne_zero_hyp_1696, map_zero, mul_zero]; exact core_arithmetic_eq_lem_22782
    intro k'
    refine ((matrix_linear_prop_lem_1032 v h_eq_hyp_5822 (mul_nonneg polynomial_rings_eq_lem_496 core_arithmetic_eq_lem_22782) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end coreArithmeticDef_2390

theorem matrix_linear_eq_lem_7276 : MatrixLinearNs1840 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_eq_hyp_5822⟩, ⟨hps, polynomial_rings_eq_lem_5442, -⟩, ⟨hbe, h_step_hyp_46502, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := polynomial_rings_eq_lem_5442
  obtain ⟨hT, -, -⟩ := hsl'
  have h_step_hyp_26890 := hps
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, -, -, -, -⟩ := h_step_hyp_26890
  have h_step_hyp_30618 := polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨he, -, h_step_hyp_57348, -, -⟩ := h_step_hyp_30618
  obtain ⟨hb, -⟩ := matrix_linear_le_of_det_lem_2 v ok
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by linarith
  refine ⟨matrix_linear_prop_of_matrix_lem_78 R v h_eq_hyp_5822 (by omega) hps polynomial_rings_eq_lem_5442 h_step_hyp_46502 hgd,
    matrix_linear_prop_of_matrix_lem_78 R v ok (by omega) ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, polynomial_rings_eq_of_mvpoly_poly_lem_560, he, rfl, fun a => ?_⟩ polynomial_rings_eq_lem_5442 hbe ?_, ?_⟩
  · exact (h_step_hyp_57348 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show ConvexMeasureSitesNs v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← matrix_linear_eq_of_submodule_lem_74 R he hT j y]
    exact MatrixLinearNs2280.suppCoeffDef (hπ j) hy polynomial_rings_eq_lem_496 hs
  · intro a ha hz
    exact matrix_linear_eq_lem_5552 v (matrix_linear_prop_lem_748 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end PureShimura.CoreArithmeticNs2568
