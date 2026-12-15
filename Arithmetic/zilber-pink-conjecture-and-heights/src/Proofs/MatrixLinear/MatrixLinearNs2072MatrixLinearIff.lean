import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct
import Proofs.CoreArithmetic.ACoreArithmeticMemPart2
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem matrix_linear_iff_lem_1012 : IsMatrixMatrixExistsPred24 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem matrix_linear_eq_lem_4126 (h : IsMatrixMatrixExistsPred24 N α) (l : N ≤ M) : IsMatrixMatrixExistsPred24 M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem combinatorics_graph_eq_lem_24 (h : IsMatrixMatrixExistsPred24 N α) (k : IsMatrixMatrixExistsPred24 M β) : IsMatrixMatrixExistsPred24 (N * M) (α * β) := by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, h⟩ := matrix_linear_iff_lem_1012.1 h
  obtain ⟨p, p0, p1, k⟩ := matrix_linear_iff_lem_1012.1 k
  refine matrix_linear_iff_lem_1012.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul witt_subspace_eq_lem_336 p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem abelian_heights_dvd_of_prime_lem_4 (h : IsMatrixMatrixExistsPred24 N α) (k : IsMatrixMatrixExistsPred24 M α') : IsMatrixMatrixExistsPred24 (N * M) (α + α') := by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, h⟩ := matrix_linear_iff_lem_1012.1 h
  obtain ⟨p, p0, p1, k⟩ := matrix_linear_iff_lem_1012.1 k
  refine matrix_linear_iff_lem_1012.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul witt_subspace_eq_lem_336 p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem mvpoly_poly_mem_lem_126 (A : Matrix (Fin a) (Fin b) ℤ) : IsMatrixMatrixExistsPred24 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem matrix_linear_exists_lem_54 (h : IsMatrixMatrixExistsPred24 N α) : IsMatrixMatrixExistsPred24 N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem matrix_linear_exists_lem_808 (h : IsMatrixMatrixExistsPred24 N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, submoduleDef_248 y = (q : ℚ) • α *ᵥ submoduleDef_248 x := by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, h⟩ := matrix_linear_iff_lem_1012.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, witt_subspace_eq_lem_336, fun x => ⟨of A *ᵥ x, funext fun i => by simp [submoduleDef_248, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem matrix_linear_exists_lem_1464 (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : PolynomialRingsNs280} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem combinatoricsGraphDef_12 {ω : CoreArithmeticNs1920 D.n ℚ} (h : ω ∈ IsMvpolyPolyExistsPred54 D) : LinearRecurrenceNs142 D ω := fun z => (h z).symm
theorem matrix_linear_eq_lem_6312 (D : PolynomialRingsNs280) : matrix_linear_mem_lem_2370 D.L ℚ = (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) {P : MatrixLinearNs1520 D.n} (h : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : IsPolynomialRingsEqPred490 D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) {s t : CoreArithmeticNs1920 D.n ℚ} (hs : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * s = s * ω) (ht : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : IsPolynomialRingsNeZeroPred D₀) {s : CoreArithmeticNs1920 D₀.n ℚ} (h : ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, IsMatrixPrimeNormExistsPred4 D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) ∧ IsMatrixMatrixExistsPred24 ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (IsPolynomialRingsEqPred490 D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (IsPolynomialRingsEqPred490 D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, witt_subspace_eq_lem_336, k⟩ := matrix_linear_iff_lem_1012.1 (combinatorics_graph_eq_lem_24 b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine matrix_linear_iff_lem_1012.2 ⟨q, q0, witt_subspace_eq_lem_336.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (matrix_linear_exists_lem_1464 _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, matrix_linear_exists_lem_1464 _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, core_arithmetic_ne_zero_lem_70⟩, t', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, witt_subspace_eq_lem_336], fun ω w => by rw [mul_add, add_mul, p2 ω w, core_arithmetic_exists_lem_182 ω w],
      pow_add (N + 2) c d ▸ abelian_heights_dvd_of_prime_lem_4 core_arithmetic_ne_zero_lem_70 matrix_linear_ne_zero_lem_334⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, core_arithmetic_ne_zero_lem_70⟩, t', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, witt_subspace_eq_lem_336, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, core_arithmetic_exists_lem_182 ω w, mul_assoc], pow_add (N + 2) c d ▸ combinatorics_graph_eq_lem_24 core_arithmetic_ne_zero_lem_70 matrix_linear_ne_zero_lem_334⟩
theorem matrix_linear_exists_lem_460 : IsMatrixLinearExistsPred526 := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem matrix_linear_exists_lem_1260 (s₀ : IsPolynomialRingsNeZeroPred D₀) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) {h_step_hyp_41136 : CoreArithmeticNs1920 D₀.n ℚ} (h : h_step_hyp_41136 ∈ IsMvpolyPolyExistsPred54 D₀) : ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ι * h_step_hyp_41136 = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (combinatoricsGraphDef_12 w).matrix_linear_mem_lem_14 (combinatoricsGraphDef_12 h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ matrixDef_478 D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ matrixDef_478 D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(combinatoricsGraphDef_12 w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (matrix_linear_eq_of_mvpoly_poly_lem_8 b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem tensor_liouville_prop_lem_2 {α : CoreArithmeticNs1920 D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem det_eq_lem_328 {α β : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) (b : D.MatrixLinearNs62 D β) : D.MatrixLinearNs62 D (α * β) :=
  ⟨tensor_liouville_prop_lem_2.2 ((tensor_liouville_prop_lem_2.1 a.1).mul (tensor_liouville_prop_lem_2.1 b.1)), rfl, MatrixLinearNs2814.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem artinGaloisDef_752 {α : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (tensor_liouville_prop_lem_2.1 a.1))
theorem prod_exists_lem {α : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) : Is D.L D.L (submoduleMatrixMatrixDef_2 α) (submoduleMatrixMatrixDef_2 α⁻¹) := ⟨by rw [← matrix_eq_lem_2850, artinGaloisDef_752 a, matrix_eq_lem_870], submodule_abs_mem_lem_16 a.2.2⟩
theorem det_eq_lem_346 {α : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) : D.MatrixLinearNs62 D α⁻¹ := ⟨tensor_liouville_prop_lem_2.2 (isUnit_nonsing_inv_iff.2 (tensor_liouville_prop_lem_2.1 a.1)), rfl,
  MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.2.2.1 (artinGaloisDef_752 a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (bij_subset_lem a).2 h
    exact ((prod_exists_lem a).core_arithmetic_mem_lem_6 x).symm ▸ m⟩
theorem matrix_linear_eq_of_det_abs_lem {α : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) (k : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X) (h : IsMatrixMatrixExistsPred24 N α) : IsMatrixMatrixExistsPred24 (X * N) α⁻¹ := by
  have u := det_ne_zero_lem_14 (R := ℚ) D.mem
  have e : (matrix_linear_mem_lem_2370 D.L ℚ).det = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : IsMatrixMatrixExistsPred24 X (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ := matrix_linear_iff_lem_1012.2 ⟨(matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have mvpolyPolyDef_950 : adjugate (matrix_linear_mem_lem_2370 D.L ℚ) i j = ((adjugate (matrix_linear_mem_lem_2370 D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (matrix_linear_mem_lem_2370 D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mvpolyPolyDef_950, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (matrix_linear_mem_lem_2370 D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * αᵀ * matrix_linear_mem_lem_2370 D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.2.2.1 (artinGaloisDef_752 a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ combinatorics_graph_eq_lem_24 (combinatorics_graph_eq_lem_24 this (matrix_linear_exists_lem_54 h)) (mvpoly_poly_mem_lem_126 (matrix_linear_mem_lem_2370 D.L ℤ))
theorem matrix_linear_exists_of_matrix_lem_18 {n : ℕ} (c : ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 (c • x) = (c : ℝ) • matrix_linear_prop_of_prime_lem_26 x := funext fun _ => Rat.cast_mul _ _
theorem matrix_linear_le_lem_2120 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D y v := (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem matrix_linear_le_lem_1340 {T T' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearReductionNs D T y) (l : T ≤ T') : MatrixLinearReductionNs D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (matrix_linear_le_lem_2120 h.1 _))⟩
theorem abelian_heights_le_lem_1046 {T T' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : IsMultiplicativeSpectrumPoint D T y) (l : T ≤ T') : IsMultiplicativeSpectrumPoint D T' y :=
  ⟨matrix_linear_le_lem_1340 h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem matrix_linear_prop_lem_1406 {α : CoreArithmeticNs1920 D.n ℚ} {T : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (a : D.MatrixLinearNs62 D α) (k : IsMatrixMatrixExistsPred24 N α⁻¹) (h : MatrixLinearReductionNs D T y) :
    MatrixLinearReductionNs D (T * N ^ 2) (coreArithmeticDef_224 α y) := by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, k⟩ := matrix_linear_exists_lem_808 k
  refine matrix_linear_le_lem_1340 ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left witt_subspace_eq_lem_336 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ submoduleDef_248 z = (q : ℚ) • submoduleDef_248 x := by rw [e, mulVec_smul, mulVec_mulVec, artinGaloisDef_752 a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, submoduleDef_248, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * euclid_norm_eq_lem_8 D y _ at this
  rw [← (prod_exists_lem a).euclid_norm_eq_lem_8 (m' := D.mem), matrix_eq_lem_1592, e', matrix_linear_exists_of_matrix_lem_18] at this
  refine this.trans_eq ?_
  simp only [euclid_norm_eq_lem_8, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem matrix_linear_prop_lem_1582 {α : CoreArithmeticNs1920 D.n ℚ} {T M : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (a : D.MatrixLinearNs62 D α) (k' : IsMatrixMatrixExistsPred24 M α) (k : IsMatrixMatrixExistsPred24 N α⁻¹) (h : IsMultiplicativeSpectrumPoint D T y) :
    IsMultiplicativeSpectrumPoint D (T * N ^ 2 * M) (coreArithmeticDef_224 α y) := by
  obtain ⟨h1, h2, T', l, U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := matrix_linear_exists_lem_808 k'
  obtain ⟨-, -, m1, log_sum_prod_exists_lem, -⟩ := matrix_linear_eq_lem_10740 D D α _ y a (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h1.1))
  have n := (matrix_linear_eq_lem_10740 D D α U y a (abelian_heights_eq_lem_404 u1)).1
  refine ⟨matrix_linear_le_lem_1340 (matrix_linear_prop_lem_1406 a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.finrankDef_12 · _) log_sum_prod_exists_lem).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, witt_subspace_eq_lem_336, k⟩ := matrix_linear_exists_lem_808 k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (witt_subspace_eq_lem_336.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, submodule_mem_lem_98 α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact log_sum_prod_exists_lem.ge ⟨_, core_arithmetic_eq_lem_20322 x m x' m', MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, abelianHeightsDef_260, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • submoduleDef_248 x - submoduleDef_248 v = (p : ℚ) • α *ᵥ ((T' : ℚ) • submoduleDef_248 z - submoduleDef_248 w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, artinGaloisDef_752 a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.2.2.1 (artinGaloisDef_752 a), complexAnalyticDef_38 u m, smul_zero]
theorem matrix_linear_exists_of_surj_lem : IsMatrixLinearEqPred678 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := matrix_linear_eq_of_det_abs_lem a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have constantZero : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (prod_exists_lem a).e), (prod_exists_lem a).h⟩, a.2.2.2⟩, det_eq_lem_346 a, matrix_linear_eq_lem_4126 i ?_,
    fun t => matrix_linear_le_lem_1340 (matrix_linear_prop_lem_1406 a i t) ((Nat.le_mul_of_pos_right _ constantZero).trans l), fun t => abelian_heights_le_lem_1046 (matrix_linear_prop_lem_1582 a h i t) l,
    fun e j => ⟨fun t => by simpa using matrix_linear_prop_lem_1406 a j t, fun t => by simpa [e] using matrix_linear_prop_lem_1582 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
