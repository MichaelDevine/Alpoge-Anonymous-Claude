import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs
open OptimalSubvarieties.MatrixLinearNs748 (IsMvpolyPolyCardExistsPred10)
variable {g r : ℕ}

def matrixLinearDef_486 {R : Type} (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (j k : Fin r) : AbelianHeightsNs14 g R := of fun i i' => P (i, j) (i', k)
lemma core_arithmetic_eq_of_matrix_lem_392 {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R) (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (p q : artinGaloisDef_1040 g × Fin r) :
    (IsMvpolyPolyCardExistsPred10 (Fin r) A * P) p q = (A * matrixLinearDef_486 P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, matrixLinearDef_486, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma core_arithmetic_eq_of_matrix_lem_770 {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R) (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (p q : artinGaloisDef_1040 g × Fin r) :
    (P * IsMvpolyPolyCardExistsPred10 (Fin r) A) p q = (matrixLinearDef_486 P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, matrixLinearDef_486, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma core_arithmetic_eq_of_matrix_zmod_lem_24 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem core_arithmetic_eq_lem_12858 (galois_mem_lem_4 : IsArtinGaloisExistsPred34) : MatrixLinearNs1698.IsMatrixExistsPred172 := by
  intro g r σ τ τ' u D P mk ⟨CoreArithmeticNs646, p1, p2, core_arithmetic_ne_zero_lem_70⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := galois_mem_lem_4 g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N MatrixLinearNs996 =>
    mul_eq_one_comm.1 (by rw [← map_mul, matrix_zmod_iff_lem_24.1 (hu N MatrixLinearNs996), map_one])
  have : ∀ j k, ∃ B : AbelianHeightsNs14 g ℤ, artinGaloisDef_132 τ' * toR (combinatoricsGraphDef_32 B) = toR (combinatoricsGraphDef_32 B) * artinGaloisDef_132 τ' ∧
      ∀ N : ℕ, 0 < N → TensorLiouvilleNs68 N (u N * matrixLinearDef_486 P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (combinatoricsGraphDef_32 (matrixLinearDef_486 P j k)) (by
      ext i i'
      have := congrFun (congrFun core_arithmetic_ne_zero_lem_70 (i, j)) (i', k)
      rw [core_arithmetic_eq_of_matrix_lem_392, core_arithmetic_eq_of_matrix_lem_770] at this
      exact this)
    have coreArithmeticDef_482 : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • matrixLinearDef_486 P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (matrix_eq_lem_1510 (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (matrix_eq_lem_1104 (N := e) (A := B) (B := 0)).1 (by
      have z : TensorLiouvilleNs68 e ((e : ℤ) • matrixLinearDef_486 P j k) 0 := matrix_eq_lem_1104.2 ⟨_, (zero_add _).symm⟩
      rw [matrix_zmod_iff_lem_24, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← matrix_zmod_iff_lem_24.1 (hc e e0), map_mul, matrix_zmod_iff_lem_24.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [matrix_eq_lem_1510, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ coreArithmeticDef_482 hB], fun N MatrixLinearNs996 => ?_⟩
    have h1 : TensorLiouvilleNs68 N (u (e * N) * matrixLinearDef_486 P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 MatrixLinearNs996) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [matrix_zmod_iff_lem_24, map_mul, map_mul] at h1 ⊢
    rwa [matrix_zmod_iff_lem_24.1 (mk.core_arithmetic_ne_zero_lem_468 N _ (Nat.mul_pos e0 MatrixLinearNs996) (Dvd.intro_left e rfl))]
  choose B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, ∀ j k, matrixLinearDef_486 P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have val_iff_lem_160 : ∀ N : ℕ, 0 < N → ComplexAnalyticNs108.CoreArithmeticNs1746 N (IsMvpolyPolyCardExistsPred10 (Fin r) (u N) * P - P' * IsMvpolyPolyCardExistsPred10 (Fin r) (u N)) := fun N MatrixLinearNs996 p q => by
    rw [Matrix.sub_apply, core_arithmetic_eq_of_matrix_lem_392, core_arithmetic_eq_of_matrix_lem_770, hP]; exact polynomial_rings_eq_lem_4406 _ _ N MatrixLinearNs996 _ _
  have mvpoly_poly_le_lem_86 : ∀ (N : ℕ) (A : AbelianHeightsNs14 g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (IsMvpolyPolyCardExistsPred10 (Fin r) A) =
      IsMvpolyPolyCardExistsPred10 (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) := fun N MatrixLinearNs996 => by
    obtain ⟨k, -, hk⟩ := mk.mul N MatrixLinearNs996
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (IsMvpolyPolyCardExistsPred10 (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (IsMvpolyPolyCardExistsPred10 (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [mvpoly_poly_le_lem_86, IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, ← blockDiagonal_mul]
      simp only [inv N MatrixLinearNs996]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (val_iff_lem_160 N MatrixLinearNs996 p q)
    · rw [matrix_zmod_iff_lem_24, map_mul, map_mul, map_zsmul] at hk
      rw [mvpoly_poly_le_lem_86, mvpoly_poly_le_lem_86, IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨CoreArithmeticNs646, core_arithmetic_eq_of_matrix_zmod_lem_24 fun N MatrixLinearNs996 => ?_, core_arithmetic_eq_of_matrix_zmod_lem_24 fun N MatrixLinearNs996 => ?_, ?_⟩, val_iff_lem_160⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N MatrixLinearNs996
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N MatrixLinearNs996
    have t : ∀ X : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (mvpoly_poly_eq_lem_1986 p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [core_arithmetic_eq_of_matrix_lem_392, core_arithmetic_eq_of_matrix_lem_770]; exact this

theorem core_arithmetic_eq_lem_5288 : MatrixLinearNs1698.IsMatrixLinearEqPred1758 := fun E => core_arithmetic_eq_lem_12858 E.fr.val_fld_5600

end OptimalSubvarieties.CoreArithmeticInjNs
