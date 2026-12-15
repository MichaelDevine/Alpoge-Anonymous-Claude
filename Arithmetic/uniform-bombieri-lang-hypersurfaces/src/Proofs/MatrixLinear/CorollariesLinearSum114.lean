module
public import Proofs.MatrixLinear.CorollariesSumMem344
public import Proofs.PolynomialRings.CorollariesZmodEqZeroPart2
import Proofs.CoreArithmetic.CorollariesMatrixCoeffSumMem

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [InvolutiveNeg ι] {H H' : ι → ι → ℂ} {v w : ι → ℂ}

private def sumDef_114 (Z X : ι) : ℂ := (if X = Z then 1 else 0) - if X = -Z then 1 else 0

private theorem matrix_sum_iff_lem_2 (Z : ι) (w : ι → ℂ) : ∑ X, sumDef_114 Z X * w X = w Z - w (-Z) := by
  simp [sumDef_114, sub_mul, Finset.sum_sub_distrib]

private theorem matrix_sum_iff_lem_10 (hH : ∀ Z, H (-Z) = H Z) (core_arithmetic_eq_lem_15176 : ∀ Z, v (-Z) = v Z) :
    (Matrix.of fun Z X => H Z X + sumDef_114 Z X) *ᵥ w = v ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have key : ∀ Z, ((Matrix.of fun Z X => H Z X + sumDef_114 Z X) *ᵥ w) Z =
      ∑ X, H Z X * w X + (w Z - w (-Z)) := fun Z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      matrix_sum_iff_lem_2]
  refine ⟨fun h => ?_, fun h => funext fun Z => by rw [key, h.2, h.1, sub_self, add_zero]⟩
  have h1 : ∀ Z, ∑ X, H Z X * w X + (w Z - w (-Z)) = v Z := fun Z =>
    (key Z).symm.trans (congrFun h Z)
  have h2 : ∀ X, w (-X) = w X := fun X => by
    have ha := h1 X
    have hb := h1 (-X)
    rw [hH, core_arithmetic_eq_lem_15176, neg_neg] at hb
    linear_combination (hb - ha) / 2
  exact ⟨h2, fun Z => by simpa [h2] using h1 Z⟩

private theorem sum_eq_zero_of_matrix_det_lem_4 (hH : ∀ Z, H (-Z) = H Z) :
    (Matrix.of fun Z X => H Z X + sumDef_114 Z X).det ≠ 0 ↔
      ∀ w : ι → ℂ, (∀ X, w (-X) = w X) → (∀ Z, ∑ X, H Z X * w X = 0) → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [matrix_sum_iff_lem_10 (v := 0) hH fun _ => rfl, Pi.zero_apply]
  push Not
  exact ⟨fun h w h1 h2 => by_contra fun h0 => (h w h0 h1).elim fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82 (h2 Z),
    fun h w h0 h1 => by_contra fun hn => h0 (h w h1 (by simpa using hn))⟩

private theorem matrix_sum_iff_of_det_lem (hH : ∀ Z, H (-Z) = H Z) (core_arithmetic_eq_lem_15176 : ∀ Z, v (-Z) = v Z)
    (hD : (Matrix.of fun Z X => H Z X + sumDef_114 Z X).det ≠ 0) :
    (Matrix.of fun Z X => H Z X + sumDef_114 Z X)⁻¹ *ᵥ v = w ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have hu := isUnit_iff_ne_zero.mpr hD
  rw [← matrix_sum_iff_lem_10 hH core_arithmetic_eq_lem_15176]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem matrix_det_ne_zero_lem_66 (hH : ∀ Z, H (-Z) = H Z) (h_lt_hyp_1960 : ∀ Z, H' (-Z) = H' Z)
    (L : (ι → ℂ) → ι → ℂ) (hL : ∀ w Z, ∑ X, H' Z X * w X = ∑ X, H Z X * L w X)
    (heven : ∀ w, (∀ X, w (-X) = w X) → ∀ X, L w (-X) = L w X) (hinj : ∀ w, L w = 0 → w = 0)
    (hD : (Matrix.of fun Z X => H Z X + sumDef_114 Z X).det ≠ 0) :
    (Matrix.of fun Z X => H' Z X + sumDef_114 Z X).det ≠ 0 :=
  (sum_eq_zero_of_matrix_det_lem_4 h_lt_hyp_1960).mpr fun w hw h0 =>
    hinj w ((sum_eq_zero_of_matrix_det_lem_4 hH).mp hD _ (heven w hw) fun Z => (hL w Z).symm.trans (h0 Z))

end Linear

section ConvexMeasureNs1662

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℍ → ℂ} {V : ι → ℍ → ℂ}

private theorem matrix_det_eq_lem_274 (hM : ∀ i k, MDiff (M i k)) :
    MDiff fun τ : ℍ => (Matrix.of fun i k => M i k τ).det := by
  have : (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, M (σ i) i := by
    funext τ
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact MDifferentiable.sum fun σ _ =>
    mdifferentiable_const.mul (MDifferentiable.prod fun i _ => hM _ _)

private theorem diff_matrix_eq_of_det_lem (hM : ∀ i k, MDiff (M i k)) (hV : ∀ i, MDiff (V i))
    (k : ι) {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) τ := by
  have : (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) =
      (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det)⁻¹ *
        fun τ : ℍ => (Matrix.of fun i l => (if l = k then V i else M i l) τ).det := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul,
      Pi.mul_apply, Pi.inv_apply]
    congr 2
    ext i l
    by_cases h : l = k <;> simp [h]
  rw [this]
  refine ((matrix_det_eq_lem_274 hM τ).inv hτ).mul (matrix_det_eq_lem_274 (fun i l => ?_) τ)
  split_ifs
  exacts [hV i, hM i l]

end ConvexMeasureNs1662

section Series

open Function.Periodic

private theorem has_sum_eq_lem_10 {c : ℤ → ℂ} {A K : ℕ} (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0)
    (hAK : A ≤ K) {q s : ℂ} (h : HasSum (fun n : ℕ => c ((n : ℤ) - A) * q ^ n) (q ^ A * s)) :
    HasSum (fun n : ℕ => c ((n : ℤ) - K) * q ^ n) (q ^ K * s) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAK
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  refine (hasSum_nat_add_iff' B).mp ?_
  rw [hz, sub_zero]
  convert h.mul_left (q ^ B) using 1
  · funext n
    rw [show ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A by push_cast; ring, pow_add]
    ring
  · ring

private theorem has_sum_dvd_lem {N : ℕ} (hN : 0 < N) {u : ℕ → ℂ} {q s : ℂ}
    (h : HasSum (fun k => u k * (q ^ N) ^ k) s) :
    HasSum (fun n => (if N ∣ n then u (n / N) else 0) * q ^ n) s := by
  refine ((mul_right_injective₀ hN.ne').hasSum_iff fun n hn => ?_).mp ?_
  · rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩
    exact hn ⟨k, rfl⟩
  · convert h using 1
    funext k
    simp [Nat.mul_div_cancel_left k hN, pow_mul]

variable {ι : Type*} [Fintype ι] {N E : ℕ} {g : ℕ → ι → ℂ}

private def MatrixLinearLinearNs6 (N E : ℕ) (g : ℕ → ι → ℂ) (f : ι → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop :=
  ∃ (φ : ι → ℕ → ℂ) (ψ : ℕ → ℂ),
    (∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E * f k τ)) ∧
    (∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E * Ψ τ)) ∧
    ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n

private theorem MatrixLinearLinearNs6.core_arithmetic_prop_lem_8 {κ : Type*} [Fintype κ] {f : κ → ι → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, MatrixLinearLinearNs6 N E g (f i) (Ψ i)) (a : κ → ℂ) :
    MatrixLinearLinearNs6 N E g (fun k τ => ∑ i, a i * f i k τ) fun τ => ∑ i, a i * Ψ i τ := by
  choose φ ψ hφ hψ hg using h
  refine ⟨fun k n => ∑ i, a i * φ i k n, fun n => ∑ i, a i * ψ i n, fun k τ => ?_, fun τ => ?_,
    fun n => ?_⟩
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hφ i k τ).mul_left (a i)
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hψ i τ).mul_left (a i)
  · simp only [← hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem MatrixLinearLinearNs6.matrix_linear_eq_lem_8504 [DecidableEq ι] [InvolutiveNeg ι] {f : ι → ℍ → ℂ}
    {Ψ : ℍ → ℂ} (h : MatrixLinearLinearNs6 N E g f Ψ) (hg : ∀ m X, g m (-X) = g m X) (Z : ι) :
    MatrixLinearLinearNs6 N E g (fun X τ => f X τ + sumDef_114 Z X) Ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hfg⟩ := h
  refine ⟨fun X n => φ X n + (if n = E then 1 else 0) * sumDef_114 Z X, ψ, fun X τ => ?_, hψ,
    fun n => ?_⟩
  · have h1 : HasSum (fun n => (if n = E then 1 else 0) * sumDef_114 Z X * qParam N τ ^ n)
        (qParam N τ ^ E * sumDef_114 Z X) := by
      convert hasSum_single (f := fun n => (if n = E then 1 else 0) * sumDef_114 Z X * qParam N τ ^ n)
        E (fun n hn => by simp [hn]) using 1
      simp [mul_comm]
    simpa only [add_mul, mul_add] using (hφ X τ).add h1
  · simp only [add_mul, Finset.sum_add_distrib, hfg, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, matrix_sum_iff_lem_2, hg, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]

end Series

variable {p : ℕ} [Fact p.Prime]

section Fourier

private theorem matrix_linear_eq_of_matrix_zmod_lem_56 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 X Y = matrixZmodMatrixDef_16 Y X := by
  simp [matrixZmodMatrixDef_16, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem matrix_linear_eq_of_matrix_zmod_lem_10 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 (-X) Y = -matrixZmodMatrixDef_16 X Y := by
  simp [matrixZmodMatrixDef_16]

private theorem sum_eq_of_matrix_zmod_lem_6 (f w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ X, matrixZmodDef_8 f X * w X = ∑ X, f X * matrixZmodDef_8 w X := by
  simp only [matrixZmodDef_8, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [matrix_linear_eq_of_matrix_zmod_lem_56]
  ring

private theorem matrix_linear_eq_of_matrix_zmod_lem_50 {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ X, w (-X) = w X)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZmodDef_8 w (-X) = matrixZmodDef_8 w X := by
  unfold matrixZmodDef_8
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => ?_
  rw [Equiv.neg_apply, hw, matrix_linear_eq_of_matrix_zmod_lem_10, matrix_linear_eq_of_matrix_zmod_lem_56 X (-Y), matrix_linear_eq_of_matrix_zmod_lem_10, matrix_linear_eq_of_matrix_zmod_lem_56 Y]

private theorem matrix_linear_eq_of_matrix_zmod_lem_20 (hL : IsMatrixPrimeSumExistsPred)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_8 (matrixZmodDef_8 w) X = w (-X) := by
  rw [← (hL p).1 w X]
  simp only [matrixZmodDef_8, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

private theorem matrix_det_eq_of_zmod_lem_6 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem zmod_eq_lem_906 (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [modular_S_smul, modular_S_smul]
  ext
  simp

private theorem zmod_eq_lem_730 (a : ZMod p) : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem CoreArithmeticNs320.det_zmod_eq_of_matrix_lem_8 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : CoreArithmeticNs320 F A c)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    F X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * F X τ := by
  obtain ⟨⟨-, hs⟩, -, hcong⟩ := h X
  have hζ : ∀ n : ℕ, zmodDef_408 p ^ n = ZMod.stdAddChar (n : ZMod p) := fun n => by
    rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 := hs (ModularGroup.T • τ)
  rw [matrix_linear_eq_lem_11522] at h1
  have h2 := (hs τ).mul_left (ZMod.stdAddChar ((A : ZMod p) - X.det))
  have h3 : (zmodDef_408 p * Function.Periodic.qParam p τ) ^ A * F X (ModularGroup.T • τ) =
      ZMod.stdAddChar ((A : ZMod p) - X.det) * (Function.Periodic.qParam p τ ^ A * F X τ) := by
    refine h1.unique ?_
    convert h2 using 1
    funext n
    by_cases hn : (((n : ℤ) - A : ℤ) : ZMod p) = -X.det
    · rw [mul_pow, hζ, show (A : ZMod p) - X.det = n by push_cast at hn; linear_combination -hn]
      ring
    · simp [hcong _ hn]
  have h4 : ZMod.stdAddChar (A : ZMod p) * Function.Periodic.qParam p τ ^ A ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (zmod_eq_lem_730 _))
      (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  refine mul_left_cancel₀ h4 ?_
  rw [mul_pow, hζ, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  linear_combination h3

end Fourier

section ConvexMeasureNs564

open Function.Periodic Filter
open scoped Manifold

variable {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}

private theorem combinatorics_graph_eq_lem_5192 (z : ℂ) : qParam (1 : ℕ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private theorem matrix_linear_prop_of_poly_matrix_lem {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A d K : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : CoreArithmeticNs320 F A c)
    (hg : ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) {P : Polynomial ℂ} {b : ℕ → ℂ}
    (hb : CoreArithmeticNs3652 1 d (fun τ => P.eval (discrMatrixDef τ)) b)
    (h_step_hyp_18170 : ∀ n : ℤ, matrixZmodDef A c g n = if 0 ≤ n + d then n * b (n + d).toNat else 0)
    (hK : A + d ≤ K) : MatrixLinearLinearNs6 p (p * K) g F (derivPolyDef P) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAK : A ≤ p * K := (le_of_add_le_left hK).trans (Nat.le_mul_of_pos_left K hp)
  refine ⟨fun X n => c ((n : ℤ) - (p * K : ℕ)) X,
    fun n => if p ∣ n then matrixZmodDef A c g (((n / p : ℕ) : ℤ) - K) else 0,
    fun X τ => has_sum_eq_lem_10 (c := fun m => c m X) (hc X).2.1 hAK ((hc X).1.2 τ), fun τ => ?_,
    fun n => ?_⟩
  · refine has_sum_dvd_lem hp (u := fun k => matrixZmodDef A c g ((k : ℤ) - K)) ?_
    rw [pow_mul, ← combinatorics_graph_eq_lem_5192]
    refine has_sum_eq_lem_10 (A := d) (fun m hm => ?_) (le_of_add_le_right hK) ?_
    · rw [h_step_hyp_18170, ite_eq_right (by omega)]
    · simpa [h_step_hyp_18170] using has_sum_eq_lem_44 hb τ
  · beta_reduce
    split_ifs with hn
    · obtain ⟨s, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left s hp, matrixZmodDef]
      refine Finset.sum_congr rfl fun X _ => ?_
      have h_step_hyp_7354 : (A : ℤ) ≤ p * K := by exact_mod_cast hAK
      have hs : (0 : ℤ) ≤ p * s := by positivity
      have e : ((s : ℤ) - K) * p = p * s - p * K := by ring
      rw [e]
      symm
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by
        have : ((p * s : ℕ) : ℤ) = p * s := Nat.cast_mul p s
        omega)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
      · rw [(hc X).2.1 _ (by simp only [Finset.mem_range] at hm; omega), zero_mul]
      · rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        push_cast
        ring_nf
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m hm => ?_
      by_cases hm' : (m : ZMod p) = X.det
      · rw [(hc X).2.2 _ fun h => hn ?_, zero_mul]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
        push_cast at h
        rw [← ZMod.natCast_eq_zero_iff]
        rw [ZMod.natCast_self] at h
        linear_combination h + hm'
      · rw [hg m X hm', mul_zero]

private structure MatrixLinearNs396 (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where
  prop_fld_416 : ∀ X, MDiff (f X)
  val_fld_98 : MDiff Ψ
  prop_fld_1256 : ∀ X τ, f X (ModularGroup.S • τ) = matrixZmodDef_8 (fun Y => f Y τ) X
  prop_fld_176 : ∀ X τ, f X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * f X τ
  prop_fld_1582 : ∀ τ, Ψ (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * Ψ τ
  prop_fld_1076 : ∀ τ, Ψ (ModularGroup.T • τ) = Ψ τ
  val_fld_3016 : ∀ᶠ K in atTop, MatrixLinearLinearNs6 p (p * K) g f Ψ

private theorem MatrixLinearNs396.core_arithmetic_prop_lem_8 {κ : Type*} [Fintype κ]
    {f : κ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, MatrixLinearNs396 g (f i) (Ψ i)) (a : κ → ℂ) :
    MatrixLinearNs396 g (fun X τ => ∑ i, a i * f i X τ) fun τ => ∑ i, a i * Ψ i τ where
  prop_fld_416 X := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul ((h i).prop_fld_416 X) using 1
    funext τ
    simp
  val_fld_98 := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul (h i).val_fld_98 using 1
    funext τ
    simp
  prop_fld_1256 X τ := by
    simp only [(h _).prop_fld_1256, matrixZmodDef_8, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => by ring
  prop_fld_176 X τ := by simp only [(h _).prop_fld_176, Finset.mul_sum, mul_left_comm (a _)]
  prop_fld_1582 τ := by simp only [(h _).prop_fld_1582, Finset.mul_sum, mul_left_comm (a _)]
  prop_fld_1076 τ := by simp only [(h _).prop_fld_1076]
  val_fld_3016 := (eventually_all.mpr fun i => (h i).val_fld_3016).mono fun _ hK => MatrixLinearLinearNs6.core_arithmetic_prop_lem_8 hK a

variable {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}

private theorem det_zmod_eq_zero_lem (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) :
    (∀ m X, matrixZmodDef_30 lam m (-X) = matrixZmodDef_30 lam m X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → matrixZmodDef_30 lam m X = 0 := by
  refine ⟨fun m X => ?_, fun m X hm => ?_⟩
  · have := val_fld_4140 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨m, X, rfl⟩)))
    rw [map_sub, sub_eq_zero] at this
    rw [matrixZmodDef_30, matrixZmodDef_30, this]
  · rw [matrixZmodDef_30, val_fld_4140 _ (Submodule.mem_sup_right
      (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))), Rat.cast_zero]

private theorem CoreArithmeticNs3774.finrank_eq_lem_82 (hL : IsMatrixPrimeSumExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) {a : ℕ → ℤ}
    (ha : CoreArithmeticNs3652 1 1 discrMatrixDef fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : CoreArithmeticNs3774 F) :
    ∃ P : Polynomial ℂ, MatrixLinearNs396 (matrixZmodDef_30 lam) F (derivPolyDef P) := by
  obtain ⟨A, c, hc⟩ := hF.1.1
  obtain ⟨P, b, hb, h_step_hyp_18170⟩ := nat_deg_le_of_poly_matrix_lem h_mem_hyp_3164 ha ha0 lam val_fld_4140 hF hc
  exact ⟨P, fun X => (hc X).1.1, core_arithmetic_prop_lem_3478 hb.1, hF.1.2, hc.det_zmod_eq_of_matrix_lem_8,
    core_arithmetic_eq_lem_14734 h_mem_hyp_3164 hb.1, core_arithmetic_eq_lem_14438 h_mem_hyp_3164, (eventually_ge_atTop _).mono fun K hK =>
      matrix_linear_prop_of_poly_matrix_lem hc (det_zmod_eq_zero_lem val_fld_4140).2 hb h_step_hyp_18170 hK⟩

private theorem matrix_zmod_exists_lem_8 (hL : IsMatrixPrimeSumExistsPred) (hW : IsPrimeZmodEqPred4)
    (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) {a : ℕ → ℤ} (ha : CoreArithmeticNs3652 1 1 discrMatrixDef fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
      (V : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), (∀ Z, MatrixLinearNs396 (matrixZmodDef_30 lam) (H Z) (V Z)) ∧
      (∀ Z, H (-Z) = H Z) ∧ (∀ Z, V (-Z) = V Z) ∧
      ∃ τ, (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X).det ≠ 0 := by
  obtain ⟨τ₁, hτ₁⟩ := h_mem_hyp_3164.1 1
  have key : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ,
      ∃ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ),
        (∀ X, v (-X) = v X) → MatrixLinearNs396 (matrixZmodDef_30 lam) f Ψ ∧ ∀ X, f X τ₁ = v X := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : ∀ X, v (-X) = v X
    · obtain ⟨n, F, s, hF, hs⟩ := matrix_sum_zmod_exists_lem hW hE hG hS matrix_eq_zero_lem_168
        (τ₁ := τ₁) (by rw [hτ₁]; norm_num) (by rw [hτ₁]; norm_num) v core_arithmetic_eq_lem_15176
      choose P hP using fun i => (hF i).finrank_eq_lem_82 hL h_mem_hyp_3164 ha ha0 val_fld_4140
      exact ⟨_, _, fun _ => ⟨MatrixLinearNs396.core_arithmetic_prop_lem_8 hP s, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h core_arithmetic_eq_lem_15176⟩
  choose f Ψ hf using key
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Z X =>
    (if X = Z then 1 else 0) + if X = -Z then 1 else 0
  have core_arithmetic_eq_lem_15176 : ∀ Z X, v Z (-X) = v Z X := fun Z X => by
    simp only [v, neg_eq_iff_eq_neg (a := X), neg_neg, add_comm]
  have hv' : ∀ Z, v (-Z) = v Z := fun Z => funext fun X => by simp only [v, neg_neg, add_comm]
  refine ⟨fun Z => f (v Z), fun Z => Ψ (v Z), fun Z => (hf _ (core_arithmetic_eq_lem_15176 Z)).1,
    fun Z => congrArg f (hv' Z), fun Z => congrArg Ψ (hv' Z), τ₁, ?_⟩
  have : (Matrix.of fun Z X => f (v Z) X τ₁ + sumDef_114 Z X) = Matrix.diagonal fun _ => 2 := by
    ext Z X
    rw [Matrix.of_apply, (hf _ (core_arithmetic_eq_lem_15176 Z)).2, Matrix.diagonal_apply]
    simp only [v, sumDef_114, eq_comm (a := Z)]
    split_ifs <;> norm_num
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => two_ne_zero

end ConvexMeasureNs564

open scoped Manifold in
theorem diff_matrix_zmod_iff_lem (hL : IsMatrixPrimeSumExistsPred) (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) {a : ℕ → ℤ} (ha : CoreArithmeticNs3652 1 1 discrMatrixDef (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) :
    ∃ (D : ℍ → ℂ) (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), MDiff D ∧ (∃ τ, D τ ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ) ∧
      (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0) ∧ (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
        (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) * G Y τ)) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ) ∧
      (∀ F, CoreArithmeticNs3774 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
        ∑ X, F X τ * G X τ = derivPolyDef P τ) ∧
      ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → D τ ≠ 0 ∧
        ∀ X, HasSum (fun m => matrixZmodDef_30 lam m X * Function.Periodic.qParam p τ ^ m) (G X τ) := by
  obtain ⟨H, V, val_fld_5230, hH, hV, τ₀, h_step_hyp_15398⟩ :=
    matrix_zmod_exists_lem_8 hL hW hE hG hS matrix_eq_zero_lem_168 h_mem_hyp_3164 ha ha0 val_fld_4140
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_lt_hyp_1960 : ∀ τ Z, (fun X => H (-Z) X τ) = fun X => H Z X τ := fun τ Z => by rw [hH]
  have h_exists_hyp_20 : ∀ τ w, (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X).det ≠ 0 →
      ((Matrix.of fun Z X => H Z X τ + sumDef_114 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w ↔
        (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X τ * w X = V Z τ) :=
    fun τ w => matrix_sum_iff_of_det_lem (h_lt_hyp_1960 τ) fun Z => congrFun (hV Z) τ
  have hM : ∀ Z X, MDiff fun τ => H Z X τ + sumDef_114 Z X := fun Z X =>
    ((val_fld_5230 Z).prop_fld_416 X).add mdifferentiable_const
  obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr fun Z => (val_fld_5230 Z).val_fld_3016).exists
  choose μ ν hμ hν hg using fun Z => (hK Z).matrix_linear_eq_lem_8504 (det_zmod_eq_zero_lem val_fld_4140).1 Z
  have h_sum_hyp_156 : ∀ τ w Z, ∑ X, H Z X (ModularGroup.S • τ) * w X = ∑ X, H Z X τ * matrixZmodDef_8 w X :=
    fun τ w Z => by simp only [(val_fld_5230 Z).prop_fld_1256, sum_eq_of_matrix_zmod_lem_6]
  have h_step_hyp_4712 : ∀ (τ : ℍ) (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Z,
      ∑ X, H Z X (ModularGroup.T • τ) * (ZMod.stdAddChar X.det * w X) = ∑ X, H Z X τ * w X :=
    fun τ w Z => Finset.sum_congr rfl fun X _ => by
      rw [(val_fld_5230 Z).prop_fld_176]
      linear_combination H Z X τ * w X * zmod_eq_lem_730 X.det
  have coeff_ne_zero_of_val_lem : ∀ b : ZMod p, ZMod.stdAddChar b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (zmod_eq_lem_730 b)
  have h_mem_hyp_3828 : ∀ τ, (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X).det ≠ 0 →
      (Matrix.of fun Z X => H Z X (ModularGroup.S • τ) + sumDef_114 Z X).det ≠ 0 := fun τ =>
    matrix_det_ne_zero_lem_66 (h_lt_hyp_1960 τ) (h_lt_hyp_1960 _) matrixZmodDef_8 (h_sum_hyp_156 τ) (fun _ => matrix_linear_eq_of_matrix_zmod_lem_50)
      fun w hw => funext fun X => by
        have := matrix_linear_eq_of_matrix_zmod_lem_20 hL w (-X)
        rw [hw, neg_neg] at this
        simpa [matrixZmodDef_8] using this.symm
  have h_step_hyp_27566 : ∀ τ, (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X).det ≠ 0 ↔
      (Matrix.of fun Z X => H Z X (ModularGroup.T • τ) + sumDef_114 Z X).det ≠ 0 := fun τ =>
    ⟨matrix_det_ne_zero_lem_66 (h_lt_hyp_1960 τ) (h_lt_hyp_1960 _) (fun w X => ZMod.stdAddChar (-X.det) * w X)
      (fun w Z => Finset.sum_congr rfl fun X _ => by rw [(val_fld_5230 Z).prop_fld_176]; ring)
      (fun w hw X => by rw [hw, matrix_det_eq_of_zmod_lem_6])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (coeff_ne_zero_of_val_lem _),
    matrix_det_ne_zero_lem_66 (h_lt_hyp_1960 _) (h_lt_hyp_1960 τ) (fun w X => ZMod.stdAddChar X.det * w X)
      (fun w Z => (h_step_hyp_4712 τ w Z).symm) (fun w hw X => by rw [hw, matrix_det_eq_of_zmod_lem_6])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (coeff_ne_zero_of_val_lem _)⟩
  refine ⟨fun τ => (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X).det,
    fun X τ => ((Matrix.of fun Z X => H Z X τ + sumDef_114 Z X)⁻¹ *ᵥ fun Z => V Z τ) X,
    matrix_det_eq_lem_274 hM, ⟨τ₀, h_step_hyp_15398⟩,
    fun X τ hτ => diff_matrix_eq_of_det_lem hM (fun Z => (val_fld_5230 Z).val_fld_98) X hτ,
    fun τ => ⟨h_mem_hyp_3828 τ, fun h => by simpa only [zmod_eq_lem_906] using h_mem_hyp_3828 _ h⟩, h_step_hyp_27566,
    fun X τ hτ => ?_, fun X τ hτ => ?_, fun F hF => ?_, matrix_det_ne_zero_lem_52 hp hμ hν hg h_step_hyp_15398⟩
  · obtain ⟨heven, h_step_hyp_18170⟩ := (h_exists_hyp_20 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    have := (h_exists_hyp_20 _ (fun X => (τ : ℂ) ^ 2 * matrixZmodDef_8 w X) (h_mem_hyp_3828 τ hτ)).mpr
      ⟨fun X => by rw [matrix_linear_eq_of_matrix_zmod_lem_50 heven], fun Z => by
        simp only [mul_left_comm _ ((τ : ℂ) ^ 2), ← Finset.mul_sum]
        rw [h_sum_hyp_156, (val_fld_5230 Z).prop_fld_1582, ← h_step_hyp_18170]
        simp only [matrix_linear_eq_of_matrix_zmod_lem_20 hL, heven]⟩
    rw [this]
    beta_reduce
    rw [← matrix_linear_eq_of_matrix_zmod_lem_50 heven, matrixZmodDef_8]
    simp only [matrix_linear_eq_of_matrix_zmod_lem_10]
  · obtain ⟨heven, h_step_hyp_18170⟩ := (h_exists_hyp_20 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + sumDef_114 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    exact congrFun ((h_exists_hyp_20 _ (fun X => ZMod.stdAddChar X.det * w X) ((h_step_hyp_27566 τ).mp hτ)).mpr
      ⟨fun X => by rw [heven, matrix_det_eq_of_zmod_lem_6], fun Z => by rw [h_step_hyp_4712, h_step_hyp_18170, (val_fld_5230 Z).prop_fld_1076]⟩) X
  · obtain ⟨P, hP⟩ := hF.finrank_eq_lem_82 hL h_mem_hyp_3164 ha ha0 val_fld_4140
    obtain ⟨K', φ, ψ, hφ, hψ, hfg⟩ := hP.val_fld_3016.exists
    exact ⟨P, fun τ hτ => core_arithmetic_prop_of_has_sum_sum_lem hp hμ hν hg hφ hψ hfg hτ⟩

end Corollaries
