import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.MatrixLinearNs2894MatrixLinearLt
import Proofs.MatrixLinear.MatrixLinearNs2296Cone2
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix MatrixLinearNs642.B
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68 coefficientNorm ArtinGaloisNs94 ConvexMeasureNs386)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem norm_exists_lem_136 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  mvpoly_poly_coeff_eq_lem_76 fun _ v => congrArg _ (h v)
def artinGaloisDef_26 : (artinGaloisDef_1040 g → R) →ₗ[R] (artinGaloisDef_1040 g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem matrix_sum_eq_lem_172 (u v : artinGaloisDef_1040 g → R) : artinGaloisDef_26 u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem matrix_linear_eq_lem_6306 (u v : artinGaloisDef_1040 g → R) : artinGaloisDef_26 u v = -artinGaloisDef_26 v u := by
  rw [matrix_sum_eq_lem_172, matrix_sum_eq_lem_172, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem matrix_linear_eq_lem_11714 (u v : artinGaloisDef_1040 g → R) : artinGaloisDef_26 u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [matrix_sum_eq_lem_172, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem prime_iff_lem_32 {A : AbelianHeightsNs14 g R} : PolynomialRingsNs660 A ↔ ∀ u v, artinGaloisDef_26 (A *ᵥ u) v = -artinGaloisDef_26 u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = artinGaloisDef_26 (A *ᵥ u) v + artinGaloisDef_26 u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, matrix_sum_eq_lem_172, matrix_sum_eq_lem_172]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => mvpoly_poly_coeff_eq_lem_76 fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def submoduleDef_240 : Submodule R (AbelianHeightsNs14 g R) where
  carrier := {A | PolynomialRingsNs660 A}
  add_mem' := fun {A B} (a : PolynomialRingsNs660 A) (b : PolynomialRingsNs660 B) => show PolynomialRingsNs660 (A + B) by
    unfold PolynomialRingsNs660 at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show PolynomialRingsNs660 0 by simp [PolynomialRingsNs660]
  smul_mem' := fun c A (a : PolynomialRingsNs660 A) => show PolynomialRingsNs660 (c • A) by
    unfold PolynomialRingsNs660 at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem matrix_linear_eq_lem_2094 {A B : AbelianHeightsNs14 g R} (a : PolynomialRingsNs660 A) (b : PolynomialRingsNs660 B) : PolynomialRingsNs660 (A * B - B * A) := by
  unfold PolynomialRingsNs660 at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem matrix_linear_eq_lem_13044 : PolynomialRingsNs660 (J (Fin g) R) := by rw [PolynomialRingsNs660, J_transpose, neg_mul, neg_add_cancel]
theorem mvpoly_poly_coeff_lt_lem_20 {S : Type} [CommRing S] (f : R →+* S) {A : AbelianHeightsNs14 g R} (a : PolynomialRingsNs660 A) : PolynomialRingsNs660 (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem matrix_linear_eq_lem_6226 (u v w : artinGaloisDef_1040 g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def cont_measurable_norm_eq_lem (u v : artinGaloisDef_1040 g → R) : AbelianHeightsNs14 g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem matrix_linear_eq_lem_11086 (u v z : artinGaloisDef_1040 g → R) : cont_measurable_norm_eq_lem u v *ᵥ z = artinGaloisDef_26 v z • u + artinGaloisDef_26 u z • v := by
  rw [cont_measurable_norm_eq_lem, ← mulVec_mulVec, add_mulVec, matrix_linear_eq_lem_6226, matrix_linear_eq_lem_6226, matrix_sum_eq_lem_172, matrix_sum_eq_lem_172]
theorem det_ne_zero_of_matrix_lem_30 (u v : artinGaloisDef_1040 g → R) : cont_measurable_norm_eq_lem u v = cont_measurable_norm_eq_lem v u := by rw [cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, add_comm]
theorem matrix_linear_eq_lem_13444 (u v : artinGaloisDef_1040 g → R) : PolynomialRingsNs660 (cont_measurable_norm_eq_lem u v) := prime_iff_lem_32.2 fun a b => by
  simp only [matrix_linear_eq_lem_11086, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [matrix_linear_eq_lem_6306 a u, matrix_linear_eq_lem_6306 a v]; ring
theorem matrix_linear_eq_lem_11418 {A : AbelianHeightsNs14 g R} (a : PolynomialRingsNs660 A) (u v : artinGaloisDef_1040 g → R) : A * cont_measurable_norm_eq_lem u v - cont_measurable_norm_eq_lem u v * A = cont_measurable_norm_eq_lem (A *ᵥ u) v + cont_measurable_norm_eq_lem u (A *ᵥ v) :=
  norm_exists_lem_136 fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_11086, mulVec_add, mulVec_smul, prime_iff_lem_32.1 a]
    module
theorem matrix_linear_eq_lem_4116 (u : artinGaloisDef_1040 g → R) (A : AbelianHeightsNs14 g R) : cont_measurable_norm_eq_lem u u * A * cont_measurable_norm_eq_lem u u = (2 * artinGaloisDef_26 u (A *ᵥ u)) • cont_measurable_norm_eq_lem u u := norm_exists_lem_136 fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_11086, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem artin_galois_exists_lem_1032 (u u' v : artinGaloisDef_1040 g → R) : cont_measurable_norm_eq_lem (u - u') v = cont_measurable_norm_eq_lem u v - cont_measurable_norm_eq_lem u' v := norm_exists_lem_136 fun z => by
  simp only [sub_mulVec, matrix_linear_eq_lem_11086, map_sub, LinearMap.sub_apply]; module
theorem matrix_linear_eq_lem_13956 (c : R) (u v : artinGaloisDef_1040 g → R) : cont_measurable_norm_eq_lem (c • u) v = c • cont_measurable_norm_eq_lem u v := norm_exists_lem_136 fun z => by
  simp only [smul_mulVec, matrix_linear_eq_lem_11086, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def core_arithmetic_le_lem_14 (b : Fin n → AbelianHeightsNs14 g ℤ) : IsPolynomialRingsEqPred490 n R →ₗ[R] AbelianHeightsNs14 g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → AbelianHeightsNs14 g ℤ}
theorem witt_subspace_eq_lem_3044 (x : IsPolynomialRingsEqPred490 n R) : core_arithmetic_le_lem_14 R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem matrix_eq_lem_768 {S : Type} [CommRing S] (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (core_arithmetic_le_lem_14 R b x).map f = core_arithmetic_le_lem_14 S b (f ∘ x) := by
  ext p q; simp [witt_subspace_eq_lem_3044, Matrix.sum_apply]
end
structure ArtinGaloisFramesNs (L : MatrixMatrixSumStruct n) (b : Fin n → AbelianHeightsNs14 g ℤ) : Prop where
  inj : Function.Injective (core_arithmetic_le_lem_14 ℤ b)
  sp : ∀ i, PolynomialRingsNs660 (b i)
  artin_galois_eq_of_matrix_lem : ∀ A, PolynomialRingsNs660 A → ∃ a, core_arithmetic_le_lem_14 ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem polynomial_rings_ne_zero_of_matrix_abs_lem (g : ℕ) : ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (b : Fin n → AbelianHeightsNs14 g ℤ), ArtinGaloisFramesNs L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (AbelianHeightsNs14 g ℤ)) (submoduleDef_240 g ℤ)
  let b : Fin n → AbelianHeightsNs14 g ℤ := fun i => (B i).1
  have e : ∀ a, core_arithmetic_le_lem_14 ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (core_arithmetic_le_lem_14 ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have artin_galois_eq_of_matrix_lem : ∀ A, PolynomialRingsNs660 A → ∃ a, core_arithmetic_le_lem_14 ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => artin_galois_eq_of_matrix_lem (b i * b j - b j * b i) (matrix_linear_eq_lem_2094 (B i).2 (B j).2)
  have z : ∀ x, core_arithmetic_le_lem_14 ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, core_arithmetic_le_lem_14 ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * core_arithmetic_le_lem_14 ℤ b x - core_arithmetic_le_lem_14 ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => norm_exists_lem_136 fun x => inj ?_⟩, b, inj, fun i => (B i).2, artin_galois_eq_of_matrix_lem, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : MatrixMatrixSumStruct n} {b : Fin n → AbelianHeightsNs14 g ℤ} (h : ArtinGaloisFramesNs L b)
include h
section
variable {R : Type} [CommRing R]
theorem ArtinGaloisFramesNs.matrix_linear_le_of_matrix_lem_2 (x y : IsPolynomialRingsEqPred490 n R) : core_arithmetic_le_lem_14 R b (ad L R x *ᵥ y) = core_arithmetic_le_lem_14 R b x * core_arithmetic_le_lem_14 R b y - core_arithmetic_le_lem_14 R b y * core_arithmetic_le_lem_14 R b x :=
  MatrixLinearNs642.B.matrix_linear_le_of_matrix_lem_2 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem ArtinGaloisFramesNs.complexAnalyticDef_30 (x : IsPolynomialRingsEqPred490 n R) : PolynomialRingsNs660 (core_arithmetic_le_lem_14 R b x) :=
  witt_subspace_eq_lem_3044 (b := b) x ▸ (submoduleDef_240 g R).sum_mem fun i _ => (submoduleDef_240 g R).smul_mem (x i) (mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom R) (h.sp i))
end
theorem ArtinGaloisFramesNs.inj_zmod_exists_lem {N : ℕ} (p : 0 < N) : Function.Injective (core_arithmetic_le_lem_14 (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, core_arithmetic_le_lem_14 ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((matrix_eq_lem_768 (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : core_arithmetic_le_lem_14 ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.artin_galois_eq_of_matrix_lem (of B) (by
    have := h.complexAnalyticDef_30 a
    rw [e', PolynomialRingsNs660, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem ArtinGaloisFramesNs.lin_indep_inj_eq_lem_2 : Function.Injective (core_arithmetic_le_lem_14 R b) := by
  have a : LinearIndependent ℤ fun i (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [witt_subspace_eq_lem_3044, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [witt_subspace_eq_lem_3044, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem ArtinGaloisFramesNs.matrix_linear_exists_lem_398 {A : AbelianHeightsNs14 g R} (a : PolynomialRingsNs660 A) : ∃ x, core_arithmetic_le_lem_14 R b x = A := by
  have e : ∀ S : AbelianHeightsNs14 g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (core_arithmetic_le_lem_14 R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.artin_galois_eq_of_matrix_lem (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [PolynomialRingsNs660, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : AbelianHeightsNs14 g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have ideal_zmod_eventually_lem : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : AbelianHeightsNs14 g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← matrix_eq_lem_768, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, ideal_zmod_eventually_lem, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold PolynomialRingsNs660 at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem matrix_linear_eq_zero_of_matrix_lem_38 (u : artinGaloisDef_1040 g → R) : artinGaloisDef_26 u u = 0 := CharZero.eq_neg_self_iff.1 (matrix_linear_eq_lem_6306 u u)
omit [CharZero R] in
theorem matrix_linear_exists_lem_702 {w : artinGaloisDef_1040 g → R} (h : w ≠ 0) : ∃ z, artinGaloisDef_26 w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [matrix_linear_eq_lem_11714, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem matrix_linear_eq_zero_lem_1366 {r w : artinGaloisDef_1040 g → R} (h : w ≠ 0) (e : cont_measurable_norm_eq_lem r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := matrix_linear_exists_lem_702 h
  have a := matrix_linear_eq_lem_11086 r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (artinGaloisDef_26 · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem matrix_linear_eq_zero_lem_170 {A : AbelianHeightsNs14 g R} (a : PolynomialRingsNs660 A) (h : ∀ u, u ≠ 0 → A * cont_measurable_norm_eq_lem u u - cont_measurable_norm_eq_lem u u * A = 0) : A = 0 := norm_exists_lem_136 fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [matrix_linear_eq_lem_11418 a, det_ne_zero_of_matrix_lem_30 u, ← two_smul R] at this
  rw [matrix_linear_eq_zero_lem_1366 z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem matrix_linear_eq_lem_8846 {b : Fin n → AbelianHeightsNs14 g ℤ} (a : IsPolynomialRingsEqPred490 n ℤ) : combinatoricsGraphDef_32 (core_arithmetic_le_lem_14 ℤ b a) = core_arithmetic_le_lem_14 ℚ b (submoduleDef_248 a) := matrix_eq_lem_768 (Int.castRingHom ℚ) a
theorem inj_eq_lem_406 {b : Fin n → AbelianHeightsNs14 g ℤ} (a : IsPolynomialRingsEqPred490 n ℚ) : toR (core_arithmetic_le_lem_14 ℚ b a) = core_arithmetic_le_lem_14 ℝ b (matrix_linear_prop_of_prime_lem_26 a) := matrix_eq_lem_768 (Rat.castHom ℝ) a
theorem core_arithmetic_exists_lem_626 : Function.Injective (combinatoricsGraphDef_32 : AbelianHeightsNs14 g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem matrix_inj_eq_lem_2 : Function.Injective (toR : AbelianHeightsNs14 g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem coprime_exists_of_ideal_lem {B : AbelianHeightsNs14 g ℤ} (h : PolynomialRingsNs660 (combinatoricsGraphDef_32 B)) : PolynomialRingsNs660 B := core_arithmetic_exists_lem_626 (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem matrix_linear_eq_lem_12418 {b : Fin n → AbelianHeightsNs14 g ℤ} (i : Fin n) : core_arithmetic_le_lem_14 ℚ b (Pi.single i 1) = combinatoricsGraphDef_32 (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem matrix_eq_lem_2968 {R : Type} [Field R] [CharZero R] (B : AbelianHeightsNs14 g ℤ) : (combinatoricsGraphDef_32 B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure MatrixLinearNs1644 (D : PolynomialRingsNs280) (b : Fin D.n → AbelianHeightsNs14 g ℤ) (π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ) : Prop extends ArtinGaloisFramesNs D.L b where
  bij : Set.BijOn π (absDef_314 g) D.X
  artinGaloisDef_132 : ∀ τ ∈ absDef_314 g, artinGaloisDef_132 τ = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b (π τ)
theorem matrix_linear_exists_lem_520 {D : PolynomialRingsNs280} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {π} (h : IsInjSumIffPred D ρ π) : ∃ b, ρ = core_arithmetic_le_lem_14 ℚ b ∧ MatrixLinearNs1644 D b π := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [submoduleDef_248, e]⟩
  obtain rfl : ρ = core_arithmetic_le_lem_14 ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, matrix_linear_eq_lem_12418]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := submoduleDef_248 x) (a₂ := submoduleDef_248 y) (by
    rw [← matrix_linear_eq_lem_8846, ← matrix_linear_eq_lem_8846, e])) i), fun i => coprime_exists_of_ideal_lem ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => core_arithmetic_exists_lem_626 ?_⟩, h5,
    fun τ t => (core_arithmetic_eq_lem_23628 τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, matrix_eq_lem_2968]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, core_arithmetic_exists_lem_626 ((matrix_linear_eq_lem_8846 c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772, ← MatrixLinearNs2372.PolynomialRingsNs244.matrix_eq_lem_772] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (matrix_linear_eq_lem_8846 (b := b) fun k => D.L.c i k j).symm
    rw [matrix_linear_eq_lem_13338, matrixDef_478, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem abs_prod_exists_lem_2 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) : IsMatrixLinearExistsPred538 := fun g => by
  obtain ⟨n, L, b, h⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem g
  have p0 : ∀ τ, ∃ x, τ ∈ absDef_314 g → artinGaloisDef_132 τ = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b x := fun τ => by
    by_cases t : τ ∈ absDef_314 g
    · obtain ⟨x, hx⟩ := h.matrix_linear_exists_lem_398 ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : MatrixLinearNs642.CombinatoricsGraphNs30 L (π τ₀) g 0 := ⟨fun i => combinatoricsGraphDef_32 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.lin_indep_inj_eq_lem_2 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, witt_subspace_eq_lem_3044]; simp only [matrix_eq_lem_2968])⟩
  have io : ∀ x, c.matrixLinearDef_28 x = (2 : ℝ) • core_arithmetic_le_lem_14 ℝ b x := fun x => by
    rw [abs_exists_lem_170, sum_eq_lem_630, Fin.sum_univ_zero, add_zero, complex_analytic_eq_lem_734, witt_subspace_eq_lem_3044]; simp only [c, matrix_eq_lem_2968]
  have matrix_linear_eventually_lem_124 : ∀ τ ∈ absDef_314 g, c.ArtinGaloisNs2824 τ (π τ) := fun τ t => matrix_linear_eq_lem_10624 c l1 t ((hπ τ t).trans (io _).symm)
  have o := matrix_linear_eventually_lem_124 _ t₀
  have m : π τ₀ ∈ matrix_linear_nonempty_lem_12 L := open MatrixLinearNs642.MatrixLinearNs2894 in
    ⟨convexMeasureDef_696 c (matrix_linear_eq_lem_7038 l1 o), .of_dotProduct_mulVec_pos (core_arithmetic_eq_lem_19180 matrix_eq_zero_lem_248 (matrix_eq_zero_lem_202 _)) fun y sumDef_200 => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, matrix_linear_eq_lem_12614, ← trace_neg, ← mul_neg]
      refine matrix_linear_lt_of_matrix_lem_10 (matrix_linear_mem_lem_498 l1 core_arithmetic_le_lem_2090 o) ?_ fun e => sumDef_200 (h.lin_indep_inj_eq_lem_2 ((matrix_linear_eq_zero_lem_170 (h.complexAnalyticDef_30 y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := matrix_linear_eq_zero_lem_984 c y
        have b := matrix_linear_eq_lem_4870 c (matrix_linear_eq_lem_7038 l1 o) y
        change _ = _ * -ad L ℝ (mvpolyPolyDef_720 L _ *ᵥ y)
        generalize ad L ℝ (mvpolyPolyDef_720 L _ *ᵥ y) = E at *
        generalize mvpolyPolyDef_720 L _ = θ at *
        linear_combination (norm := noncomm_ring) matrix_linear_eq_zero_of_norm_lem_2 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.matrix_linear_exists_lem_398 (matrix_linear_eq_lem_13444 u u)
        rw [← hx, ← h.matrix_linear_le_of_matrix_lem_2, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, core_arithmetic_le_lem_14 ℚ b, π, h.lin_indep_inj_eq_lem_2, fun A => ⟨h.matrix_linear_exists_lem_398, fun ⟨x, e⟩ => e ▸ h.complexAnalyticDef_30 x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (matrix_linear_eq_lem_8846 c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.matrix_linear_le_of_matrix_lem_2,
    ⟨fun τ t => MatrixLinearNs642.MatrixLinearNs2894.matrix_linear_mem_lem_904 pt m (matrix_linear_eventually_lem_124 τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [matrix_linear_eq_lem_12418, toR, matrix_eq_lem_2968]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.artin_galois_eq_of_matrix_lem B (coprime_exists_of_ideal_lem (e ▸ h.complexAnalyticDef_30 a))
    exact ⟨c, h.lin_indep_inj_eq_lem_2 (e.trans (matrix_linear_eq_lem_8846 c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, inj_eq_lem_454 c ((matrix_linear_eventually_lem_124 τ o.1.1).2.symm.trans o.2)⟩

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
