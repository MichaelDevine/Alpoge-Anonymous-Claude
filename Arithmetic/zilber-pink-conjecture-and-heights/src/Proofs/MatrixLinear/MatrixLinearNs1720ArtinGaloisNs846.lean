import Proofs.WittSubspace.MatrixLinearNs1720Iff160
import Proofs.CoreArithmetic.RArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.MatrixLinearNs1720
open Matrix Filter Topology IsUltrametricDist PureShimura.L
open PureShimura.R (MatrixLinearNs540 matrix_iff_lem_24)
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
open scoped Kronecker
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def ArtinGaloisNs846 (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem ArtinGaloisNs846.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : ArtinGaloisNs846 S A) (h' : ArtinGaloisNs846 S B) : ArtinGaloisNs846 S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem ArtinGaloisNs846.mvpoly_poly_eq_lem_4 {A : Matrix ι κ R} (h : ArtinGaloisNs846 S A) : ArtinGaloisNs846 S Aᵀ := fun i j => h j i
theorem ArtinGaloisNs846.smul {A : Matrix ι κ R} (h : ArtinGaloisNs846 S A) {c : R} (m : c ∈ S) : ArtinGaloisNs846 S (c • A) := fun i j => S.mul_mem m (h i j)
theorem ArtinGaloisNs846.int (A : Matrix ι κ ℤ) : ArtinGaloisNs846 S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev IsAbsPropPred2 : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n R := (Int.castRingHom R).mapMatrix
theorem matrix_eq_lem_2082 (d : ℤ) (A : CoreArithmeticNs1920 n ℤ) : IsAbsPropPred2 R (d • A) = (d : R) • IsAbsPropPred2 R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def matrix_linear_eq_lem_14106 (T : IsPolynomialRingsEqPred490 n ℤ) (e e' : CoreArithmeticNs1920 n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * MatrixLinearNs540 L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : IsPolynomialRingsEqPred490 n ℤ} {e e' g g' : CoreArithmeticNs1920 n R}
theorem abs_mem_lem_362 (h : ArtinGaloisNs846 S e) (h' : ArtinGaloisNs846 S e') (p) : matrix_linear_eq_lem_14106 L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := MatrixLinearNs540 L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem matrix_abs_lt_lem_20 (f : R →+* R') (p) : f (matrix_linear_eq_lem_14106 L T e e' p) = matrix_linear_eq_lem_14106 L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [matrix_linear_eq_lem_14106, mul_apply, MatrixLinearNs540, mulVec, dotProduct]
theorem matrix_linear_eq_lem_7294 (a : MatrixLinearNs2814 L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    matrix_linear_eq_lem_14106 L T (g * e) (e' * g') = matrix_linear_eq_lem_14106 L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [matrix_linear_eq_lem_14106, matrix_linear_eq_lem_14106, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← matrix_iff_lem_24.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem matrix_linear_eq_lem_8752 (i : e * e' = 1) (i' : g * g' = 1) (h : matrix_linear_eq_lem_14106 L T e e' = matrix_linear_eq_lem_14106 L T g g') :
    MatrixLinearNs2814 L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * MatrixLinearNs540 L R * (e ⊗ₖ e) = g' * MatrixLinearNs540 L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨matrix_iff_lem_24.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem matrix_eq_lem_1494 (f : R →+* R') (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (f.mapMatrix g) := matrix_iff_lem_24.2 (by
  ext k p; simpa [mul_apply, MatrixLinearNs540] using congrArg f (congrFun (congrFun (matrix_iff_lem_24.1 h) k) p))
theorem abs_eq_lem_54 (h : MatrixLinearNs2814 L g) (k : ℕ) : MatrixLinearNs2814 L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem ideal_abs_le_lem_4 {x : IsPolynomialRingsEqPred490 n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : CoreArithmeticNs1920 n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem submodule_le_lem_172 (X : CoreArithmeticNs1920 n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : CoreArithmeticNs1920 n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (IsPolynomialRingsEqPred490 n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : IsPolynomialRingsEqPred490 n ℤ →ₗ[ℤ] IsPolynomialRingsEqPred490 n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : CoreArithmeticNs1920 n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def PolynomialRingsNs1146 : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def ComplexAnalyticNs18 : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev coeff_deg_sum_mem_lem (K : Type) [Field K] [CharZero K] : CoreArithmeticNs1920 n ℚ →+* CoreArithmeticNs1920 n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem matrix_linear_eq_lem_10664 (A : CoreArithmeticNs1920 n ℤ) : coeff_deg_sum_mem_lem K (IsAbsPropPred2 ℚ A) = IsAbsPropPred2 K A := by ext i j; simp
theorem matrix_eq_lem_1030 (c : ℚ) (A : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem K (c • A) = (c : K) • coeff_deg_sum_mem_lem K A := by ext i j; simp
theorem abs_ne_zero_lem_234 (A : CoreArithmeticNs1920 n ℚ) : coeff_deg_sum_mem_lem K Aᵀ = (coeff_deg_sum_mem_lem K A)ᵀ := rfl
end

theorem core_arithmetic_lt_lem_330 {G H : CoreArithmeticNs1920 n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : ConvexMeasureNs1494 c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (abelianHeightsDef_260 j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (complexAnalyticDef_128 m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (abelianHeightsDef_260 i)).trans_le a1).ne'
  have a3 := complexAnalyticDef_38 i i
  have mvpoly_poly_eq_lem_1986 : (G *ᵥ fun j => H j i) = fun j => (d • (1 : CoreArithmeticNs1920 n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have polynomial_rings_eq_lem_4406 : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [mvpoly_poly_eq_lem_1986] at this
    simpa [dotProduct, one_apply] using this
  have polynomial_rings_eq_lem_3516 : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := polynomial_rings_eq_lem_4406 j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (abelianHeightsDef_260 j))) (sq_nonneg _))
    rw [this, mulVec_zero] at mvpoly_poly_eq_lem_1986
    simpa using (congrFun mvpoly_poly_eq_lem_1986 i).symm)
  have polynomial_rings_exists_lem_690 := h2 i polynomial_rings_eq_lem_3516
  have core_arithmetic_le_lem_4402 : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (polynomial_rings_eq_lem_4406 i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have val_fld_2500 := le_of_mul_le_mul_right core_arithmetic_le_lem_4402 (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) val_fld_2500⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem matrix_linear_eq_of_norm_lem_16 {x : ℚ} (h : x ∈ PolynomialRingsNs1146 l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := val_iff_lem_160 (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem norm_iff_lem_80 {A : CoreArithmeticNs1920 n ℚ_[l]} : ‖A‖ ≤ 1 ↔ ArtinGaloisNs846 (PadicInt.subring l) A := norm_le_lem_1184 zero_le_one
theorem nz (A : CoreArithmeticNs1920 n ℤ) : ‖IsAbsPropPred2 ℚ_[l] A‖ ≤ 1 := norm_iff_lem_80.2 (ArtinGaloisNs846.int A)
theorem matrix_linear_le_lem_14 {A : CoreArithmeticNs1920 n ℚ} (h : ArtinGaloisNs846 (PolynomialRingsNs1146 l) A) (d : ‖coeff_deg_sum_mem_lem ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : coeff_deg_sum_mem_lem ℝ A i i ≠ 0) : 1 ≤ |coeff_deg_sum_mem_lem ℝ A i i| := by
  obtain ⟨w, e⟩ := matrix_linear_eq_of_norm_lem_16 (h i i) (norm_iff_lem_80.1 d i i)
  have : coeff_deg_sum_mem_lem ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure MatrixLinearNs718 (g g' : CoreArithmeticNs1920 n ℚ_[l]) (e e' : CoreArithmeticNs1920 n ℚ) : Prop where
  inv : e * e' = 1
  s : ArtinGaloisNs846 (PolynomialRingsNs1146 l) e
  s' : ArtinGaloisNs846 (PolynomialRingsNs1146 l) e'
  b : ‖g' * coeff_deg_sum_mem_lem ℚ_[l] e‖ ≤ 1
  b' : ‖coeff_deg_sum_mem_lem ℚ_[l] e' * g‖ ≤ 1

theorem polynomial_rings_ne_zero_of_matrix_abs_lem {g g' : CoreArithmeticNs1920 n ℚ_[l]} (i : g' * g = 1) : ∃ e e', MatrixLinearNs718 g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((matrixLinearDef_60 (l := l) ‖g‖ one_pos).and (matrixLinearDef_60 (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m convexMeasureDef_642
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have submoduleDef_184 : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, norm_iff_lem_80.1 h1.le i j⟩ : ℤ_[l]) submoduleDef_184
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, matrix_linear_eq_lem_9940⟩ := submodule_le_lem_172 (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ : ∃ Y : CoreArithmeticNs1920 n ℚ_[l], ‖Y‖ ≤ 1 ∧ IsAbsPropPred2 ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (IsAbsPropPred2 ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ submoduleDef_184, mul_one]
      exact (norm_le_lem_1184 submoduleDef_184.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have core_arithmetic_iff_lem_206 : (((l : ℚ) ^ m)⁻¹ • IsAbsPropPred2 ℚ E) * (((l : ℚ) ^ m)⁻¹ • IsAbsPropPred2 ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← matrix_linear_eq_lem_9940, matrix_eq_lem_2082, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : CoreArithmeticNs1920 n ℤ, coeff_deg_sum_mem_lem ℚ_[l] (((l : ℚ) ^ m)⁻¹ • IsAbsPropPred2 ℚ A) = t⁻¹ • IsAbsPropPred2 ℚ_[l] A := fun A => by
    rw [matrix_eq_lem_1030, matrix_linear_eq_lem_10664, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ PolynomialRingsNs1146 l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have convexMeasureDef_82 := congrArg (coeff_deg_sum_mem_lem ℚ_[l]) (mul_eq_one_comm.1 core_arithmetic_iff_lem_206)
  rw [map_mul, c, c, map_one] at convexMeasureDef_82
  have f1 := congrArg (IsAbsPropPred2 ℚ_[l]) e1
  have f2 := congrArg (IsAbsPropPred2 ℚ_[l]) e2
  rw [map_add, map_mul, matrix_eq_lem_2082, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, core_arithmetic_iff_lem_206, (ArtinGaloisNs846.int E).smul mm, (ArtinGaloisNs846.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • IsAbsPropPred2 ℚ_[l] E) = IsAbsPropPred2 ℚ_[l] P + (t • g') * (Y * IsAbsPropPred2 ℚ_[l] P + IsAbsPropPred2 ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((matrixLinearDef_216 h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((matrixLinearDef_216 core_arithmetic_le_lem_1694 _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • IsAbsPropPred2 ℚ_[l] S) * g = IsAbsPropPred2 ℚ_[l] R + -(IsAbsPropPred2 ℚ_[l] S * Y) := by
      have linear_recurrence_eq_lem_228 := congrArg (fun A => (t⁻¹ • IsAbsPropPred2 ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (IsAbsPropPred2 ℚ_[l] E), ← mul_assoc, convexMeasureDef_82, one_mul] at linear_recurrence_eq_lem_228
      rw [← linear_recurrence_eq_lem_228]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((matrixLinearDef_216 (nz _) _).trans core_arithmetic_le_lem_1694)))

def PolynomialRingsNs526 (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), ConvexMeasureNs1494 c ((matrixMatrixDef_80 P.1)ᵀ * Q * matrixMatrixDef_80 P.1) χ

theorem zmodZmodDef (mk : PolynomialRingsNs526 n) {Q : CoreArithmeticNs1920 n ℤ} (hQ : (IsAbsPropPred2 ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : CoreArithmeticNs1920 n ℚ_[l], g' * g = 1 →
    gᵀ * IsAbsPropPred2 ℚ_[l] Q * g = IsAbsPropPred2 ℚ_[l] Q → ∃ e e', MatrixLinearNs718 g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have derivMvpolyPolyDef_2 : ∀ (K : Type) [Field K], IsAbsPropPred2 K Q * IsAbsPropPred2 K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, matrix_eq_lem_2082, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |IsAbsPropPred2 ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', MatrixLinearNs718 g g' e e' ∧ ∃ χ, ConvexMeasureNs1494 c ((coeff_deg_sum_mem_lem ℝ e)ᵀ * IsAbsPropPred2 ℝ Q * coeff_deg_sum_mem_lem ℝ e) χ := by
    obtain ⟨e, e', F⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem i
    have core_arithmetic_iff_lem_206 : coeff_deg_sum_mem_lem ℝ e' * coeff_deg_sum_mem_lem ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((coeff_deg_sum_mem_lem ℝ e)ᵀ * IsAbsPropPred2 ℝ Q * coeff_deg_sum_mem_lem ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := coeff_deg_sum_mem_lem ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, core_arithmetic_iff_lem_206, one_mulVec] using congrArg (coeff_deg_sum_mem_lem ℝ e' *ᵥ ·) h)
    refine ⟨e * IsAbsPropPred2 ℚ P.1, IsAbsPropPred2 ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (ArtinGaloisNs846.int _), (ArtinGaloisNs846.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (IsAbsPropPred2 ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, matrix_linear_eq_lem_10664]; exact (norm_sum_eq_lem_28 (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, matrix_linear_eq_lem_10664]; exact (matrixLinearDef_216 (nz _) _).trans F.b'
    · rw [map_mul, matrix_linear_eq_lem_10664, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have core_arithmetic_iff_lem_206 : ∀ (K : Type) [Field K] [CharZero K], coeff_deg_sum_mem_lem K e * coeff_deg_sum_mem_lem K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have polyDef_88 : ∀ (K : Type) [Field K] (u u' : CoreArithmeticNs1920 n K), u * u' = 1 →
      uᵀ * IsAbsPropPred2 K Q * u * (u' * IsAbsPropPred2 K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (IsAbsPropPred2 K Q), derivMvpolyPolyDef_2, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (coeff_deg_sum_mem_lem ℚ_[l] e)ᵀ * IsAbsPropPred2 ℚ_[l] Q * coeff_deg_sum_mem_lem ℚ_[l] e = (g' * coeff_deg_sum_mem_lem ℚ_[l] e)ᵀ * IsAbsPropPred2 ℚ_[l] Q * (g' * coeff_deg_sum_mem_lem ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have core_arithmetic_eq_lem_20322 : coeff_deg_sum_mem_lem ℚ_[l] e' * IsAbsPropPred2 ℚ_[l] Q.adjugate * (coeff_deg_sum_mem_lem ℚ_[l] e')ᵀ =
      (coeff_deg_sum_mem_lem ℚ_[l] e' * g) * IsAbsPropPred2 ℚ_[l] Q.adjugate * (coeff_deg_sum_mem_lem ℚ_[l] e' * g)ᵀ := by
    have matrix_linear_mem_lem_1776 := polyDef_88 _ _ _ (core_arithmetic_iff_lem_206 ℚ_[l])
    have matrix_linear_ne_zero_lem_38 := polyDef_88 _ (g' * coeff_deg_sum_mem_lem ℚ_[l] e) (coeff_deg_sum_mem_lem ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (coeff_deg_sum_mem_lem _ e), core_arithmetic_iff_lem_206, one_mul, i])
    rw [← u1, ← matrix_linear_mem_lem_1776] at matrix_linear_ne_zero_lem_38
    have matrix_linear_mem_lem_616 := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) matrix_linear_mem_lem_1776
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at matrix_linear_mem_lem_616
    exact ((IsUnit.of_mul_eq_one _ matrix_linear_mem_lem_616).mul_left_cancel matrix_linear_ne_zero_lem_38).symm
  have B := core_arithmetic_lt_lem_330 hc w (Int.cast_ne_zero.2 d0) (polyDef_88 ℝ _ _ (core_arithmetic_iff_lem_206 ℝ))
    (by simpa only [map_mul, abs_ne_zero_lem_234, matrix_linear_eq_lem_10664] using matrix_linear_le_lem_14 ((F.s.mvpoly_poly_eq_lem_4.mul (B := IsAbsPropPred2 ℚ Q) (ArtinGaloisNs846.int Q)).mul F.s) (by
      rw [map_mul, map_mul, abs_ne_zero_lem_234, matrix_linear_eq_lem_10664, u1]; exact norm_iff_lem_80.2 (((norm_iff_lem_80.1 F.b).mvpoly_poly_eq_lem_4.mul (norm_iff_lem_80.1 (nz Q))).mul (norm_iff_lem_80.1 F.b))))
    (by simpa only [map_mul, abs_ne_zero_lem_234, matrix_linear_eq_lem_10664] using matrix_linear_le_lem_14 ((F.s'.mul (B := IsAbsPropPred2 ℚ Q.adjugate) (ArtinGaloisNs846.int _)).mul F.s'.mvpoly_poly_eq_lem_4) (by
      rw [map_mul, map_mul, abs_ne_zero_lem_234, matrix_linear_eq_lem_10664, core_arithmetic_eq_lem_20322]; exact norm_iff_lem_80.2 (((norm_iff_lem_80.1 F.b').mul (norm_iff_lem_80.1 (nz _))).mul (norm_iff_lem_80.1 F.b').mvpoly_poly_eq_lem_4)))
  have dg : ∀ (u G : CoreArithmeticNs1920 n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |IsAbsPropPred2 ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => coeff_deg_sum_mem_lem ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, coeff_deg_sum_mem_lem ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => coeff_deg_sum_mem_lem ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => coeff_deg_sum_mem_lem ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, core_arithmetic_iff_lem_206, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * coeff_deg_sum_mem_lem ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * coeff_deg_sum_mem_lem ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |IsAbsPropPred2 ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |IsAbsPropPred2 ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem matrix_linear_prop_of_matrix_lem (mk : PolynomialRingsNs526 n) {Q : CoreArithmeticNs1920 n ℤ} (hQ : (IsAbsPropPred2 ℝ Q).PosDef) (T : IsPolynomialRingsEqPred490 n ℤ) {s s' : CoreArithmeticNs1920 n ℚ_[l]} (i : s' * s = 1) (a : MatrixLinearNs2814 L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * IsAbsPropPred2 ℚ_[l] Q * s = IsAbsPropPred2 ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : CoreArithmeticNs1920 n ℚ) (k j : ℕ) (w : CoreArithmeticNs1920 n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) τ' ∧ MatrixLinearNs2814 L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * coeff_deg_sum_mem_lem ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := zmodZmodDef (l := l) mk hQ
  have integrable_deriv_eq_of_cont_lem : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (integrable_deriv_eq_of_cont_lem k) (inv_pow' q k)
  obtain ⟨X, -, φ, mvpolyPolyDef_182, tt⟩ := (isCompact_closedBall (0 : CoreArithmeticNs1920 n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * coeff_deg_sum_mem_lem ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using abs_mem_lem_362 (L := L) (T := T) (S := ComplexAnalyticNs18) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, matrix_linear_eq_lem_14106 L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := matrix_linear_eq_of_norm_lem_16 (abs_mem_lem_362 (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := abs_mem_lem_362 (L := L) (T := T) (norm_iff_lem_80.1 (F k).b) (norm_iff_lem_80.1 (F k).b') p
      rw [← matrix_linear_eq_lem_7294 (abs_eq_lem_54 a k) (integrable_deriv_eq_of_cont_lem k) (ideal_abs_le_lem_4 t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (integrable_deriv_eq_of_cont_lem k), one_mul,
        mul_one, ← matrix_abs_lt_lem_20] at m
      exact m)
    have v := hB p k
    rw [show matrix_linear_eq_lem_14106 L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = matrix_linear_eq_lem_14106 L T (e k) (e' k) p from
      matrix_abs_lt_lem_20 (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => matrix_linear_eq_lem_14106 L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (mvpolyPolyDef_182 (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := matrix_linear_eq_lem_8752 (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((norm_sum_eq_lem_28 (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (coeff_deg_sum_mem_lem _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, integrable_deriv_eq_of_cont_lem, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end PureShimura.E.MatrixLinearNs1720
